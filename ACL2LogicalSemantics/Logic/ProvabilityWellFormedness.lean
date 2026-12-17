/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.AbbreviationsWellFormedness
import ACL2LogicalSemantics.Logic.AxiomsWellFormedness

--------------------------------------------------------------------------------

/-!
# Arity Validity and Provability in the ACL2 Logic

The provability predicate `IsTheorem` does not depend on arity tables:
its inference rules do not require
the formulas in a derivation to have valid arities.
For instance, the `propositional` inference rule applies to every formula.
Thus, its theorems do not necessarily have valid arities,
even if the axioms do.

Here we define a provability predicate that depends on an arity table,
by adding arity validity conditions to the inference rules of `IsTheorem`
that introduce arbitrary formulas, substitutions, or functions.
This is closer to [PDL], where terms, formulas, and substitutions
are implicitly relative to a history [PDL:2], and thus to its arity table.

We prove that the theorems of this predicate
are also theorems according to `IsTheorem`,
and that they have valid arities if the axioms have valid arities
and the arity table includes the initial arity table.

To support the main proof of arity validity for theorems,
we also prove some arity validity properties of
the equality and induction formulas used in the definition of provability.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Arities in the Formulas of Equality Axioms for Functions
-/

/--
Validity of the arities in the formula of an equality axiom for a function.

The formula for a function symbol and an arity has valid arities iff
the arity table assigns that arity to that function symbol.
This holds for every arity table.
-/
@[simp]
theorem Formula.validArities_axiomSchemaEqualityForFunctions
    (f : Symbol) (n : Nat) (arities : ArityTable) :
    (axiomSchemaEqualityForFunctions f n).HasValidArities arities ↔
    arities.lookup f = some n := by
  simp [axiomSchemaEqualityForFunctions, Term.HasValidArities]

--------------------------------------------------------------------------------

/-!
## Validity of Arities in the Induction Formulas
-/

/-- Validity of the arities in the formula for the base case of induction. -/
@[simp]
theorem Formula.validArities_inductionBase (p : Term) (qs : List Term) :
    (inductionBase p qs).HasValidArities initialArityTable ↔
    p.HasValidArities initialArityTable ∧
    ∀ q ∈ qs, q.HasValidArities initialArityTable := by
  simp [inductionBase, and_comm]

/--
If the formula for the base case of induction has valid arities,
so does the term `p` that the induction rule derives.

This holds for every arity table,
because `p` is an argument of a function call in the formula.
-/
theorem Term.validArities_of_validArities_inductionBase
    {p : Term} {qs : List Term} {arities : ArityTable}
    (h : (inductionBase p qs).HasValidArities arities) :
    p.HasValidArities arities := by
  simp only [inductionBase,
             callImplies,
             Formula.validArities_neq,
             Term.HasValidArities] at h
  exact h.1.2 p (by simp)

/--
The formula for an induction step has valid arities
if its terms have valid arities
and its substitutions map variables to terms with valid arities.

The converse does not hold,
because a substitution may map to a term with invalid arities
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validArities_inductionStep {p q : Term} {σs : List Substitution}
    (hp : p.HasValidArities initialArityTable)
    (hq : q.HasValidArities initialArityTable)
    (hσs : ∀ σ ∈ σs, ∀ v t,
             σ.lookup v = some t → t.HasValidArities initialArityTable) :
    (inductionStep p q σs).HasValidArities initialArityTable := by
  simp only [inductionStep, Formula.validArities_neq,
             Term.validArities_callImplies, Term.validArities_and,
             Term.validArities_const, and_true, List.forall_mem_cons,
             List.mem_map, forall_exists_index, and_imp,
             forall_apply_eq_imp_iff₂]
  exact ⟨⟨hq, fun σ hσ => Term.validArities_subst hp (hσs σ hσ)⟩, hp⟩

/--
The formulas for the induction steps have valid arities
if their terms have valid arities
and their substitutions map variables to terms with valid arities.
-/
theorem Formula.validArities_of_mem_inductionSteps
    {p : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hp : p.HasValidArities initialArityTable)
    (hqs : ∀ q ∈ qs, q.HasValidArities initialArityTable)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, ∀ v t,
              σ.lookup v = some t → t.HasValidArities initialArityTable)
    (h : φ ∈ inductionSteps p qs σss lenProof) :
    φ.HasValidArities initialArityTable := by
  simp only [inductionSteps,
             ← List.map_uncurry_zip_eq_zipWith,
             List.mem_map] at h
  obtain ⟨⟨q, σs⟩, hmem, rfl⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  exact Formula.validArities_inductionStep hp (hqs q hq) (hσss σs hσs)

/--
Validity of the arities in
the formula for the ordinal condition of induction.
-/
@[simp]
theorem Formula.validArities_inductionOrdinal (m : Term) :
    (inductionOrdinal m).HasValidArities initialArityTable ↔
    m.HasValidArities initialArityTable := by
  simp [inductionOrdinal]

/--
The formula for a measure condition of induction has valid arities
if its terms have valid arities
and its substitution maps variables to terms with valid arities.

The converse does not hold,
because the substitution may map to a term with invalid arities
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validArities_inductionMeasure {m q : Term} {σ : Substitution}
    (hm : m.HasValidArities initialArityTable)
    (hq : q.HasValidArities initialArityTable)
    (hσ : ∀ v t, σ.lookup v = some t → t.HasValidArities initialArityTable) :
    (inductionMeasure m q σ).HasValidArities initialArityTable := by
  simp [inductionMeasure, hm, hq, Term.validArities_subst hm hσ]

/--
The formulas for the measure conditions of induction have valid arities
if their terms have valid arities
and their substitutions map variables to terms with valid arities.
-/
theorem Formula.validArities_of_mem_inductionMeasures
    {m : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hm : m.HasValidArities initialArityTable)
    (hqs : ∀ q ∈ qs, q.HasValidArities initialArityTable)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, ∀ v t,
              σ.lookup v = some t → t.HasValidArities initialArityTable)
    (h : φ ∈ inductionMeasures m qs σss lenProof) :
    φ.HasValidArities initialArityTable := by
  simp only [inductionMeasures, ← List.map_uncurry_zip_eq_zipWith,
             List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨q, σs⟩, hmem, rfl⟩, hφ⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  simp only [Function.uncurry, List.mem_map] at hφ
  obtain ⟨σ, hσ, rfl⟩ := hφ
  exact Formula.validArities_inductionMeasure hm (hqs q hq) (hσss σs hσs σ hσ)

--------------------------------------------------------------------------------

/-!
## Provability within an Arity Table
-/

----------------------------------------

/--
Provability of a theorem from a set of axioms, within an arity table.

The inference rules are the same as the ones of `IsTheorem`,
with an additional premise in four of them:

- In `propositional`, the formula must have valid arities.

- In `expansion`, the added formula must have valid arities.

- In `instantiation`,
  the substitution must map variables to terms with valid arities.

- In `equalityFunc`,
  the function must be in the arity table, with the given arity.

The additional premises of `propositional` and `equalityFunc`
correspond to [PDL:2],
according to which the axioms of a history include
the instances of the propositional axiom schema for the formulas of the history,
and the instances of the equality axiom schema for functions
for the functions in the arity table of the history.

The other inference rules need no additional premises
to preserve the validity of the arities:
their conclusions are axioms,
or are built from formulas and terms that occur in their premises.
-/
inductive IsTheoremIn (arities : ArityTable) (axioms : Finset Formula)
                      : Formula → Prop where
  | fromAxiom (φ : Formula) :
    φ ∈ axioms →
    IsTheoremIn arities axioms φ
  | fromBuiltinFormulaAxiom (φ : Formula) :
    φ ∈ formulaAxioms →
    IsTheoremIn arities axioms φ
  | fromBuiltinTermAxiom (t : Term) :
    t ∈ termAxioms →
    IsTheoremIn arities axioms (.neq t constNil)
  | propositional (φ : Formula) :
    φ.HasValidArities arities →
    IsTheoremIn arities axioms (.or (.not φ) φ)
  | expansion (φ1 : Formula) (φ2 : Formula) :
    φ1.HasValidArities arities →
    IsTheoremIn arities axioms φ2 →
    IsTheoremIn arities axioms (.or φ1 φ2)
  | contraction (φ : Formula) :
    IsTheoremIn arities axioms (.or φ φ) →
    IsTheoremIn arities axioms φ
  | associativity (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheoremIn arities axioms (.or φ1 (.or φ2 φ3)) →
    IsTheoremIn arities axioms (.or (.or φ1 φ2) φ3)
  | cut (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheoremIn arities axioms (.or φ1 φ2) →
    IsTheoremIn arities axioms (.or (.not φ1) φ3) →
    IsTheoremIn arities axioms (.or φ2 φ3)
  | instantiation (φ : Formula) (σ : Substitution) :
    (∀ v t, σ.lookup v = some t → t.HasValidArities arities) →
    IsTheoremIn arities axioms φ →
    IsTheoremIn arities axioms (φ.subst σ)
  | equalityFunc (f : Symbol) (n : Nat) :
    arities.lookup f = some n →
    IsTheoremIn arities axioms (axiomSchemaEqualityForFunctions f n)
  | induction (p : Term) (qs : List Term) (σss : List (List Substitution))
              (m : Term) (lenProof : qs.length = σss.length := by simp) :
    IsTheoremIn arities axioms (inductionBase p qs) →
    (∀ φ ∈ inductionSteps p qs σss lenProof, IsTheoremIn arities axioms φ) →
    IsTheoremIn arities axioms (inductionOrdinal m) →
    (∀ φ ∈ inductionMeasures m qs σss lenProof, IsTheoremIn arities axioms φ) →
    IsTheoremIn arities axioms (.neq p constNil)

----------------------------------------

/--
A theorem within an arity table is a theorem.

The proof is by induction on the derivation of the theorem,
dropping the additional premises of the inference rules.
-/
theorem IsTheoremIn.isTheorem
    {arities : ArityTable}
    {axioms : Finset Formula}
    {φ : Formula}
    (h : IsTheoremIn arities axioms φ) :
    IsTheorem axioms φ := by
  induction h with
  | fromAxiom φ hmem => exact .fromAxiom φ hmem
  | fromBuiltinFormulaAxiom φ hmem => exact .fromBuiltinFormulaAxiom φ hmem
  | fromBuiltinTermAxiom t hmem => exact .fromBuiltinTermAxiom t hmem
  | propositional φ _ => exact .propositional φ
  | expansion φ1 φ2 _ _ ih => exact .expansion φ1 φ2 ih
  | contraction φ _ ih => exact .contraction φ ih
  | associativity φ1 φ2 φ3 _ ih => exact .associativity φ1 φ2 φ3 ih
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact .cut φ1 φ2 φ3 ih1 ih2
  | instantiation φ σ _ _ ih => exact .instantiation φ σ ih
  | equalityFunc f n _ => exact .equalityFunc f n
  | induction p qs σss m lenProof _ _ _ _ ihBase ihSteps ihOrdinal ihMeasures =>
    exact .induction p qs σss m lenProof ihBase ihSteps ihOrdinal ihMeasures

----------------------------------------

/--
A theorem within an arity table has valid arities,
if the axioms have valid arities
and the arity table includes the initial arity table.

The proof is by induction on the derivation of the theorem.
The built-in axioms have valid arities in the initial arity table,
and thus in every arity table that includes it.
-/
theorem IsTheoremIn.validArities
    {arities : ArityTable}
    {axioms : Finset Formula}
    {φ : Formula}
    (harities : initialArityTable.entries ⊆ arities.entries)
    (haxioms : ∀ ψ ∈ axioms, ψ.HasValidArities arities)
    (h : IsTheoremIn arities axioms φ) :
    φ.HasValidArities arities := by
  induction h with
  | fromAxiom φ hmem => exact haxioms φ hmem
  | fromBuiltinFormulaAxiom φ hmem =>
    apply Formula.validArities_mono harities
    exact Formula.validArities_of_mem_formulaAxioms hmem
  | fromBuiltinTermAxiom t hmem =>
    apply Formula.validArities_mono harities
    exact Formula.validArities_neq_constNil_of_mem_termAxioms hmem
  | propositional φ hφ => exact ⟨hφ, hφ⟩
  | expansion φ1 φ2 hφ1 _ ih => exact ⟨hφ1, ih⟩
  | contraction φ _ ih => exact ih.1
  | associativity φ1 φ2 φ3 _ ih => exact ⟨⟨ih.1, ih.2.1⟩, ih.2.2⟩
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact ⟨ih1.2, ih2.2⟩
  | instantiation φ σ hσ _ ih => exact Formula.validArities_subst ih hσ
  | equalityFunc f n hf =>
    exact (Formula.validArities_axiomSchemaEqualityForFunctions f n _).mpr hf
  | induction p qs σss m lenProof _ _ _ _ ihBase _ _ _ =>
    exact ⟨Term.validArities_of_validArities_inductionBase ihBase,
           Term.validArities_const _ _⟩
