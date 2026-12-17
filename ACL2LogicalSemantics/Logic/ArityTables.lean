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
# Signatures in the ACL2 Logic

The notion of signature corresponds to that of arity table in [PDL:2]:
it says how many arguments each function has.

We formalize signatures,
and we define the conditions under which terms and formulas
are well-formed with respect to a signature.
We also define the signature for the built-in functions
mentioned in the axioms and inference rules.

As explained in `Syntax.lean`,
we define terms and formulas independently of histories.
Signatures are derived from histories, as formalized in `Histories.lean`;
the notion of well-formedness captures
the conformance of terms and formulas to signatures,
which [PDL] makes part of the definition of terms and formulas.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Signatures
-/

/--
Signatures (i.e. arity tables [PDL:2]).

We use finite maps from symbols to natural numbers,
where the natural numbers are the arities.
-/
abbrev Sig := Finmap (fun _ : Symbol => Nat)

--------------------------------------------------------------------------------

/-!
## Well-Formedness of Terms and Formulas
-/

----------------------------------------

/--
Well-formedness of a term with respect to a signature.

Variables and constants are always well-formed.

A function call is well-formed iff
the function is in the signature,
the number of arguments matches the arity,
and the arguments are recursively well-formed.
-/
def Term.WellFormed (t : Term) (sig : Sig) : Prop :=
  match t with
  | var _ => True
  | const _ => True
  | call f args =>
    sig.lookup f = some args.length ∧
    ∀ arg ∈ args, arg.WellFormed sig

/--
Well-formedness of a formula with respect to a signature.

A formula is well-formed iff all its terms are well-formed.
-/
def Formula.WellFormed (φ : Formula) (sig : Sig) : Prop :=
  match φ with
  | eq lhs rhs => lhs.WellFormed sig ∧ rhs.WellFormed sig
  | not arg => arg.WellFormed sig
  | or arg1 arg2 => arg1.WellFormed sig ∧ arg2.WellFormed sig

----------------------------------------

/-- A variable is well-formed. -/
@[simp]
theorem Term.wellFormed_var (var : Symbol) (sig : Sig) :
    (Term.var var).WellFormed sig := by simp [Term.WellFormed]

/-- A constant is well-formed. -/
@[simp]
theorem Term.wellFormed_const (const : Constant) (sig : Sig) :
    (Term.const const).WellFormed sig := by simp [Term.WellFormed]

/-- Well-formedness of an equality. -/
@[simp]
theorem Formula.wellFormed_eq (lhs rhs : Term) (sig : Sig) :
    (Formula.eq lhs rhs).WellFormed sig ↔
    lhs.WellFormed sig ∧ rhs.WellFormed sig :=
  Iff.rfl

/-- Well-formedness of a negation. -/
@[simp]
theorem Formula.wellFormed_not (arg : Formula) (sig : Sig) :
    (Formula.not arg).WellFormed sig ↔ arg.WellFormed sig :=
  Iff.rfl

/-- Well-formedness of a disjunction. -/
@[simp]
theorem Formula.wellFormed_or (arg1 arg2 : Formula) (sig : Sig) :
    (Formula.or arg1 arg2).WellFormed sig ↔
    arg1.WellFormed sig ∧ arg2.WellFormed sig :=
  Iff.rfl

/--
Substitution preserves the well-formedness of terms,
if the substitution maps variables to well-formed terms.
-/
theorem Term.WellFormed.subst {t : Term} {sig : Sig} {σ : Substitution}
    (ht : t.WellFormed sig)
    (hσ : ∀ v t', σ.lookup v = some t' → t'.WellFormed sig) :
    (t.subst σ).WellFormed sig := by
  induction t using Term.WellFormed.induct with
  | case1 v =>
    simp only [Term.subst]
    split
    · next t' h => exact hσ v t' h
    · simp
  | case2 c => simp [Term.subst]
  | case3 f args ih =>
    simp only [Term.WellFormed] at ht
    simp only [Term.subst, Term.WellFormed, List.length_map, List.mem_map,
               forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨ht.1, fun arg harg => ih arg harg (ht.2 arg harg)⟩

/--
Substitution preserves the well-formedness of formulas,
if the substitution maps variables to well-formed terms.
-/
theorem Formula.WellFormed.subst {φ : Formula} {sig : Sig} {σ : Substitution}
    (hφ : φ.WellFormed sig)
    (hσ : ∀ v t, σ.lookup v = some t → t.WellFormed sig) :
    (φ.subst σ).WellFormed sig := by
  induction φ with
  | eq lhs rhs => exact ⟨hφ.1.subst hσ, hφ.2.subst hσ⟩
  | not arg ih => exact ih hφ
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩

/--
Monotonicity of the well-formedness of terms with respect to signatures.

A well-formed term remains well-formed when the signature is extended:
if the entries of `sig1` are also entries of `sig2`,
every term that is well-formed in `sig1` is also well-formed in `sig2`.
-/
theorem Term.WellFormed.mono {t : Term} {sig1 sig2 : Sig}
    (hsub : sig1.entries ⊆ sig2.entries) (h : t.WellFormed sig1) :
    t.WellFormed sig2 := by
  induction t using Term.WellFormed.induct with
  | case1 v => simp
  | case2 c => simp
  | case3 f args ih =>
    simp only [Term.WellFormed, Finmap.lookup_eq_some_iff] at h ⊢
    exact ⟨hsub h.1, fun arg harg => ih arg harg (h.2 arg harg)⟩

/--
Monotonicity of the well-formedness of formulas with respect to signatures.

A well-formed formula remains well-formed when the signature is extended,
in the same sense as for terms.
-/
theorem Formula.WellFormed.mono {φ : Formula} {sig1 sig2 : Sig}
    (hsub : sig1.entries ⊆ sig2.entries) (h : φ.WellFormed sig1) :
    φ.WellFormed sig2 := by
  induction φ with
  | eq lhs rhs => exact ⟨h.1.mono hsub, h.2.mono hsub⟩
  | not arg ih => exact ih h
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

--------------------------------------------------------------------------------

/-!
## Initial Signature

The built-in axioms and the inference rules of the ACL2 logic
reference certain built-in functions,
whose arities are specified in the initial signature.
This is 'initial' because it is the one derived from the empty history,
as formalized in `Histories.lean`.
-/

/--
Initial signature.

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
def initSig : Sig :=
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
Arities of the built-in functions in the initial signature.

Each conjunct corresponds to an entry in the definition of `initSig`.
The theorem is proved by evaluation in Lean's kernel,
after turning the lookups in the finite map
into lookups in the list from which the finite map is built.
The lookups are in a single theorem, instead of one theorem each,
so that they are evaluated together, which is faster.
-/
@[simp]
theorem lookup_initSig :
    initSig.lookup (acl2Sym "ACL2-COUNT") = some 1 ∧
    initSig.lookup (acl2Sym "ACL2-NUMBERP") = some 1 ∧
    initSig.lookup (lispSym "ATOM") = some 1 ∧
    initSig.lookup (acl2Sym "BAD-ATOM") = some 1 ∧
    initSig.lookup (acl2Sym "BAD-ATOM<=") = some 2 ∧
    initSig.lookup (acl2Sym "BINARY-+") = some 2 ∧
    initSig.lookup (acl2Sym "BINARY-*") = some 2 ∧
    initSig.lookup (acl2Sym "BOOLEANP") = some 1 ∧
    initSig.lookup (lispSym "CAR") = some 1 ∧
    initSig.lookup (lispSym "CDR") = some 1 ∧
    initSig.lookup (acl2Sym "CHARACTER-LISTP") = some 1 ∧
    initSig.lookup (lispSym "CHARACTERP") = some 1 ∧
    initSig.lookup (lispSym "CHAR-CODE") = some 1 ∧
    initSig.lookup (acl2Sym "CODE-CHAR") = some 1 ∧
    initSig.lookup (acl2Sym "COERCE") = some 2 ∧
    initSig.lookup (lispSym "COMPLEX") = some 2 ∧
    initSig.lookup (acl2Sym "COMPLEX-RATIONALP") = some 1 ∧
    initSig.lookup (lispSym "CONS") = some 2 ∧
    initSig.lookup (lispSym "CONSP") = some 1 ∧
    initSig.lookup (lispSym "DENOMINATOR") = some 1 ∧
    initSig.lookup (lispSym "EQUAL") = some 2 ∧
    initSig.lookup (acl2Sym "FIX") = some 1 ∧
    initSig.lookup (lispSym "IF") = some 3 ∧
    initSig.lookup (acl2Sym "IFF") = some 2 ∧
    initSig.lookup (lispSym "IMAGPART") = some 1 ∧
    initSig.lookup (acl2Sym "IMPLIES") = some 2 ∧
    initSig.lookup (acl2Sym "INTEGER-ABS") = some 1 ∧
    initSig.lookup (lispSym "INTEGERP") = some 1 ∧
    initSig.lookup (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") = some 2 ∧
    initSig.lookup (acl2Sym "LEN") = some 1 ∧
    initSig.lookup (lispSym "LENGTH") = some 1 ∧
    initSig.lookup (lispSym "<") = some 2 ∧
    initSig.lookup (acl2Sym "MAKE-CHARACTER-LIST") = some 1 ∧
    initSig.lookup (acl2Sym "MEMBER-EQUAL") = some 2 ∧
    initSig.lookup (acl2Sym "MEMBER-SYMBOL-NAME") = some 2 ∧
    initSig.lookup (acl2Sym "NATP") = some 1 ∧
    initSig.lookup (acl2Sym "NO-DUPLICATESP-EQUAL") = some 1 ∧
    initSig.lookup (lispSym "NOT") = some 1 ∧
    initSig.lookup (lispSym "NUMERATOR") = some 1 ∧
    initSig.lookup (acl2Sym "O-FINP") = some 1 ∧
    initSig.lookup (acl2Sym "O-FIRST-COEFF") = some 1 ∧
    initSig.lookup (acl2Sym "O-FIRST-EXPT") = some 1 ∧
    initSig.lookup (acl2Sym "O<") = some 2 ∧
    initSig.lookup (acl2Sym "O-P") = some 1 ∧
    initSig.lookup (acl2Sym "O-RST") = some 1 ∧
    initSig.lookup (acl2Sym "PKG-IMPORTS") = some 1 ∧
    initSig.lookup (acl2Sym "PKG-WITNESS") = some 1 ∧
    initSig.lookup (acl2Sym "POSP") = some 1 ∧
    initSig.lookup (lispSym "RATIONALP") = some 1 ∧
    initSig.lookup (lispSym "REALPART") = some 1 ∧
    initSig.lookup (lispSym "STRINGP") = some 1 ∧
    initSig.lookup (acl2Sym "SYMBOL-LISTP") = some 1 ∧
    initSig.lookup (lispSym "SYMBOL-NAME") = some 1 ∧
    initSig.lookup (lispSym "SYMBOLP") = some 1 ∧
    initSig.lookup (acl2Sym "SYMBOL-PACKAGE-NAME") = some 1 ∧
    initSig.lookup (acl2Sym "UNARY--") = some 1 ∧
    initSig.lookup (acl2Sym "UNARY-/") = some 1 := by
  simp only [initSig, Finmap.dlookup_list_toFinmap]
  decide +kernel
