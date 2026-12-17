/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import Mathlib.Data.Finmap
import ACL2LogicalSemantics.Logic.Syntax
import ACL2LogicalSemantics.Logic.Substitutions
import ACL2LogicalSemantics.Logic.Abbreviations

--------------------------------------------------------------------------------

/-!
# Arity Tables in the ACL2 Logic

An arity table [PDL:2] says how many arguments each function has.

We formalize arity tables,
and we define the conditions under which terms, formulas, and substitutions
are valid with respect to an arity table.
We also define the arity table for the built-in functions
mentioned in the axioms and inference rules.

As explained in `Syntax.lean`,
we define terms and formulas independently of histories.
Arity tables are derived from histories, as formalized in `Histories.lean`;
the notion of arity validity captures
the conformance of terms and formulas to arity tables,
which [PDL] makes part of the definition of terms and formulas.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Arity Tables
-/

/--
Arity tables [PDL:2].

We use finite maps from symbols to natural numbers,
where the natural numbers are the arities.
-/
abbrev ArityTable := Finmap (fun _ : Symbol => Nat)

--------------------------------------------------------------------------------

/-!
## Validity of Arities in Terms, Formulas, and Substitutions
-/

----------------------------------------

/--
Validity of the arities in a term.

Variables and constants are always valid.

A function call is valid iff
the function is in the arity table,
the number of arguments matches the arity,
and the arguments are recursively valid.
-/
def Term.HasValidArities (t : Term) (arities : ArityTable) : Prop :=
  match t with
  | var _ => True
  | const _ => True
  | call f args =>
    arities.lookup f = some args.length ∧
    ∀ arg ∈ args, arg.HasValidArities arities

/--
Validity of the arities in a formula.

Every term must have valid arities.
-/
def Formula.HasValidArities (φ : Formula) (arities : ArityTable) : Prop :=
  match φ with
  | eq lhs rhs => lhs.HasValidArities arities ∧ rhs.HasValidArities arities
  | not arg => arg.HasValidArities arities
  | or arg1 arg2 => arg1.HasValidArities arities ∧ arg2.HasValidArities arities

/--
Validity of the arities in a substitution.

Every term associated with a variable in the domain must have valid arities.
-/
def Substitution.HasValidArities
    (σ : Substitution) (arities : ArityTable) : Prop :=
  ∀ v t, σ.lookup v = some t → t.HasValidArities arities

----------------------------------------

/-- A variable always has valid arities. -/
@[simp]
theorem Term.validArities_var (var : Symbol) (arities : ArityTable) :
    (Term.var var).HasValidArities arities := by simp [Term.HasValidArities]

/-- A constant always has valid arities. -/
@[simp]
theorem Term.validArities_const (const : Constant) (arities : ArityTable) :
    (Term.const const).HasValidArities arities := by simp [Term.HasValidArities]

/-- Validity of the arities in an equality. -/
@[simp]
theorem Formula.validArities_eq (lhs rhs : Term) (arities : ArityTable) :
    (Formula.eq lhs rhs).HasValidArities arities ↔
    lhs.HasValidArities arities ∧ rhs.HasValidArities arities :=
  Iff.rfl

/-- Validity of the arities in a negation. -/
@[simp]
theorem Formula.validArities_not (arg : Formula) (arities : ArityTable) :
    (Formula.not arg).HasValidArities arities ↔ arg.HasValidArities arities :=
  Iff.rfl

/-- Validity of the arities in a disjunction. -/
@[simp]
theorem Formula.validArities_or (arg1 arg2 : Formula) (arities : ArityTable) :
    (Formula.or arg1 arg2).HasValidArities arities ↔
    arg1.HasValidArities arities ∧ arg2.HasValidArities arities :=
  Iff.rfl

/--
Substitution preserves the validity of the arities in terms,
if the substitution has valid arities.
-/
theorem Term.validArities_subst
    {t : Term} {arities : ArityTable} {σ : Substitution}
    (ht : t.HasValidArities arities)
    (hσ : σ.HasValidArities arities) :
    (t.subst σ).HasValidArities arities := by
  induction t using Term.HasValidArities.induct with
  | case1 v =>
    simp only [Term.subst]
    split
    · next t' h => exact hσ v t' h
    · simp
  | case2 c => simp [Term.subst]
  | case3 f args ih =>
    simp only [Term.HasValidArities] at ht
    simp only [Term.subst, Term.HasValidArities, List.length_map, List.mem_map,
               forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨ht.1, fun arg harg => ih arg harg (ht.2 arg harg)⟩

/--
Substitution preserves the validity of the arities in formulas,
if the substitution has valid arities.
-/
theorem Formula.validArities_subst
    {φ : Formula} {arities : ArityTable} {σ : Substitution}
    (hφ : φ.HasValidArities arities)
    (hσ : σ.HasValidArities arities) :
    (φ.subst σ).HasValidArities arities := by
  induction φ with
  | eq lhs rhs =>
    exact ⟨Term.validArities_subst hφ.1 hσ, Term.validArities_subst hφ.2 hσ⟩
  | not arg ih => exact ih hφ
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩

/--
Monotonicity of the validity of the arities in terms
with respect to arity tables.

A term with valid arities remains valid when the arity table is extended:
if the entries of `arities1` are also entries of `arities2`,
every term that is valid in `arities1` is also valid in `arities2`.
-/
theorem Term.validArities_mono {t : Term} {arities1 arities2 : ArityTable}
    (hsub : arities1.entries ⊆ arities2.entries)
    (h : t.HasValidArities arities1) :
    t.HasValidArities arities2 := by
  induction t using Term.HasValidArities.induct with
  | case1 v => simp
  | case2 c => simp
  | case3 f args ih =>
    simp only [Term.HasValidArities, Finmap.lookup_eq_some_iff] at h ⊢
    exact ⟨hsub h.1, fun arg harg => ih arg harg (h.2 arg harg)⟩

/--
Monotonicity of the validity of the arities in formulas
with respect to arity tables.

A formula with valid arities remains valid when the arity table is extended,
in the same sense as for terms.
-/
theorem Formula.validArities_mono {φ : Formula} {arities1 arities2 : ArityTable}
    (hsub : arities1.entries ⊆ arities2.entries)
    (h : φ.HasValidArities arities1) :
    φ.HasValidArities arities2 := by
  induction φ with
  | eq lhs rhs => exact ⟨Term.validArities_mono hsub h.1,
                         Term.validArities_mono hsub h.2⟩
  | not arg ih => exact ih h
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

--------------------------------------------------------------------------------

/-!
## Initial Arity Table

The built-in axioms and the inference rules of the ACL2 logic
reference certain built-in functions,
whose arities are specified in the initial arity table.
This is 'initial' because it is the one derived from the empty history,
as formalized in `Histories.lean`.
-/

/--
Initial arity table.

This consists of the functions that
the provability predicate `IsTheorem` depends on,
in the sense that its inference rules reference them:
mostly via the built-in axioms,
but also via the formulas for the induction rule.

These functions correspond to
the ones in the initial arity table in [PDL:2],
which consists of the primitive functions in [PDL:T3]
and of the functions defined by axioms [PDL:4].
However, they are not quite the same,
because our axioms and inference rules
are not quite the same as the ones in [PDL];
they do include all the functions in [PDL:T3], with the same arities.

This must be kept in sync with
the built-in axioms and the inference rules.
The functions are listed in the same order as
the abbreviations for their calls in `Abbreviations.lean`.
-/
def initialArityTable : ArityTable :=
  List.toFinmap
    [⟨acl2Sym "ACL2-COUNT", 1⟩,
     ⟨acl2Sym "ACL2-NUMBERP", 1⟩,
     ⟨lispSym "ATOM", 1⟩,
     ⟨acl2Sym "BAD-ATOM", 1⟩,
     ⟨acl2Sym "BAD-ATOM<=", 2⟩,
     ⟨acl2Sym "BINARY-+", 2⟩,
     ⟨acl2Sym "BINARY-*", 2⟩,
     ⟨acl2Sym "BOOLEANP", 1⟩,
     ⟨lispSym "CAR", 1⟩,
     ⟨lispSym "CDR", 1⟩,
     ⟨acl2Sym "CHARACTER-LISTP", 1⟩,
     ⟨lispSym "CHARACTERP", 1⟩,
     ⟨lispSym "CHAR-CODE", 1⟩,
     ⟨acl2Sym "CODE-CHAR", 1⟩,
     ⟨acl2Sym "COERCE", 2⟩,
     ⟨lispSym "COMPLEX", 2⟩,
     ⟨acl2Sym "COMPLEX-RATIONALP", 1⟩,
     ⟨lispSym "CONS", 2⟩,
     ⟨lispSym "CONSP", 1⟩,
     ⟨lispSym "DENOMINATOR", 1⟩,
     ⟨lispSym "EQUAL", 2⟩,
     ⟨acl2Sym "FIX", 1⟩,
     ⟨lispSym "IF", 3⟩,
     ⟨acl2Sym "IFF", 2⟩,
     ⟨lispSym "IMAGPART", 1⟩,
     ⟨acl2Sym "IMPLIES", 2⟩,
     ⟨acl2Sym "INTEGER-ABS", 1⟩,
     ⟨lispSym "INTEGERP", 1⟩,
     ⟨acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL", 2⟩,
     ⟨acl2Sym "LEN", 1⟩,
     ⟨lispSym "LENGTH", 1⟩,
     ⟨lispSym "<", 2⟩,
     ⟨acl2Sym "MAKE-CHARACTER-LIST", 1⟩,
     ⟨acl2Sym "MEMBER-EQUAL", 2⟩,
     ⟨acl2Sym "MEMBER-SYMBOL-NAME", 2⟩,
     ⟨acl2Sym "NATP", 1⟩,
     ⟨acl2Sym "NO-DUPLICATESP-EQUAL", 1⟩,
     ⟨lispSym "NOT", 1⟩,
     ⟨lispSym "NUMERATOR", 1⟩,
     ⟨acl2Sym "O-FINP", 1⟩,
     ⟨acl2Sym "O-FIRST-COEFF", 1⟩,
     ⟨acl2Sym "O-FIRST-EXPT", 1⟩,
     ⟨acl2Sym "O<", 2⟩,
     ⟨acl2Sym "O-P", 1⟩,
     ⟨acl2Sym "O-RST", 1⟩,
     ⟨acl2Sym "PKG-IMPORTS", 1⟩,
     ⟨acl2Sym "PKG-WITNESS", 1⟩,
     ⟨acl2Sym "POSP", 1⟩,
     ⟨lispSym "RATIONALP", 1⟩,
     ⟨lispSym "REALPART", 1⟩,
     ⟨lispSym "STRINGP", 1⟩,
     ⟨acl2Sym "SYMBOL-LISTP", 1⟩,
     ⟨lispSym "SYMBOL-NAME", 1⟩,
     ⟨lispSym "SYMBOLP", 1⟩,
     ⟨acl2Sym "SYMBOL-PACKAGE-NAME", 1⟩,
     ⟨acl2Sym "UNARY--", 1⟩,
     ⟨acl2Sym "UNARY-/", 1⟩]

-- The decidability instance for the conjunction below
-- exceeds the default size limit for instances.
set_option synthInstance.maxSize 1024 in
/--
Arities of the built-in functions in the initial arity table.

Each conjunct corresponds to an entry in the definition of `initialArityTable`.
The theorem is proved by evaluation in Lean's kernel,
after turning the lookups in the finite map
into lookups in the list from which the finite map is built.
The lookups are in a single theorem, instead of one theorem each,
so that they are evaluated together, which is faster.
-/
@[simp]
theorem lookup_initialArityTable :
    initialArityTable.lookup (acl2Sym "ACL2-COUNT") = some 1 ∧
    initialArityTable.lookup (acl2Sym "ACL2-NUMBERP") = some 1 ∧
    initialArityTable.lookup (lispSym "ATOM") = some 1 ∧
    initialArityTable.lookup (acl2Sym "BAD-ATOM") = some 1 ∧
    initialArityTable.lookup (acl2Sym "BAD-ATOM<=") = some 2 ∧
    initialArityTable.lookup (acl2Sym "BINARY-+") = some 2 ∧
    initialArityTable.lookup (acl2Sym "BINARY-*") = some 2 ∧
    initialArityTable.lookup (acl2Sym "BOOLEANP") = some 1 ∧
    initialArityTable.lookup (lispSym "CAR") = some 1 ∧
    initialArityTable.lookup (lispSym "CDR") = some 1 ∧
    initialArityTable.lookup (acl2Sym "CHARACTER-LISTP") = some 1 ∧
    initialArityTable.lookup (lispSym "CHARACTERP") = some 1 ∧
    initialArityTable.lookup (lispSym "CHAR-CODE") = some 1 ∧
    initialArityTable.lookup (acl2Sym "CODE-CHAR") = some 1 ∧
    initialArityTable.lookup (acl2Sym "COERCE") = some 2 ∧
    initialArityTable.lookup (lispSym "COMPLEX") = some 2 ∧
    initialArityTable.lookup (acl2Sym "COMPLEX-RATIONALP") = some 1 ∧
    initialArityTable.lookup (lispSym "CONS") = some 2 ∧
    initialArityTable.lookup (lispSym "CONSP") = some 1 ∧
    initialArityTable.lookup (lispSym "DENOMINATOR") = some 1 ∧
    initialArityTable.lookup (lispSym "EQUAL") = some 2 ∧
    initialArityTable.lookup (acl2Sym "FIX") = some 1 ∧
    initialArityTable.lookup (lispSym "IF") = some 3 ∧
    initialArityTable.lookup (acl2Sym "IFF") = some 2 ∧
    initialArityTable.lookup (lispSym "IMAGPART") = some 1 ∧
    initialArityTable.lookup (acl2Sym "IMPLIES") = some 2 ∧
    initialArityTable.lookup (acl2Sym "INTEGER-ABS") = some 1 ∧
    initialArityTable.lookup (lispSym "INTEGERP") = some 1 ∧
    initialArityTable.lookup (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") = some 2 ∧
    initialArityTable.lookup (acl2Sym "LEN") = some 1 ∧
    initialArityTable.lookup (lispSym "LENGTH") = some 1 ∧
    initialArityTable.lookup (lispSym "<") = some 2 ∧
    initialArityTable.lookup (acl2Sym "MAKE-CHARACTER-LIST") = some 1 ∧
    initialArityTable.lookup (acl2Sym "MEMBER-EQUAL") = some 2 ∧
    initialArityTable.lookup (acl2Sym "MEMBER-SYMBOL-NAME") = some 2 ∧
    initialArityTable.lookup (acl2Sym "NATP") = some 1 ∧
    initialArityTable.lookup (acl2Sym "NO-DUPLICATESP-EQUAL") = some 1 ∧
    initialArityTable.lookup (lispSym "NOT") = some 1 ∧
    initialArityTable.lookup (lispSym "NUMERATOR") = some 1 ∧
    initialArityTable.lookup (acl2Sym "O-FINP") = some 1 ∧
    initialArityTable.lookup (acl2Sym "O-FIRST-COEFF") = some 1 ∧
    initialArityTable.lookup (acl2Sym "O-FIRST-EXPT") = some 1 ∧
    initialArityTable.lookup (acl2Sym "O<") = some 2 ∧
    initialArityTable.lookup (acl2Sym "O-P") = some 1 ∧
    initialArityTable.lookup (acl2Sym "O-RST") = some 1 ∧
    initialArityTable.lookup (acl2Sym "PKG-IMPORTS") = some 1 ∧
    initialArityTable.lookup (acl2Sym "PKG-WITNESS") = some 1 ∧
    initialArityTable.lookup (acl2Sym "POSP") = some 1 ∧
    initialArityTable.lookup (lispSym "RATIONALP") = some 1 ∧
    initialArityTable.lookup (lispSym "REALPART") = some 1 ∧
    initialArityTable.lookup (lispSym "STRINGP") = some 1 ∧
    initialArityTable.lookup (acl2Sym "SYMBOL-LISTP") = some 1 ∧
    initialArityTable.lookup (lispSym "SYMBOL-NAME") = some 1 ∧
    initialArityTable.lookup (lispSym "SYMBOLP") = some 1 ∧
    initialArityTable.lookup (acl2Sym "SYMBOL-PACKAGE-NAME") = some 1 ∧
    initialArityTable.lookup (acl2Sym "UNARY--") = some 1 ∧
    initialArityTable.lookup (acl2Sym "UNARY-/") = some 1 := by
  simp only [initialArityTable, Finmap.dlookup_list_toFinmap]
  decide +kernel
