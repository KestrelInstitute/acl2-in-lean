/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.ProvabilityWithAritiesAndPackages
import ACL2LogicalSemantics.Logic.AbbreviationsValidArities
import ACL2LogicalSemantics.Logic.AxiomsValidArities

--------------------------------------------------------------------------------

/-!
# Arity Validity and Provability in the ACL2 Logic

We prove that the theorems of the provability predicate `IsTheoremIn`,
defined in `ProvabilityWithAritiesAndPackages.lean`,
have valid arities if the axioms have valid arities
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
if its terms and its substitutions have valid arities.

The converse does not hold,
because a substitution may map to a term with invalid arities
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validArities_inductionStep {p q : Term} {σs : List Substitution}
    (hp : p.HasValidArities initialArityTable)
    (hq : q.HasValidArities initialArityTable)
    (hσs : ∀ σ ∈ σs, σ.HasValidArities initialArityTable) :
    (inductionStep p q σs).HasValidArities initialArityTable := by
  simp only [inductionStep, Formula.validArities_neq,
             Term.validArities_callImplies, Term.validArities_and,
             Term.validArities_const, and_true, List.forall_mem_cons,
             List.mem_map, forall_exists_index, and_imp,
             forall_apply_eq_imp_iff₂]
  exact ⟨⟨hq, fun σ hσ => Term.validArities_subst hp (hσs σ hσ)⟩, hp⟩

/--
The formulas for the induction steps have valid arities
if their terms and their substitutions have valid arities.
-/
theorem Formula.validArities_of_mem_inductionSteps
    {p : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hp : p.HasValidArities initialArityTable)
    (hqs : ∀ q ∈ qs, q.HasValidArities initialArityTable)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, σ.HasValidArities initialArityTable)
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
if its terms and its substitution have valid arities.

The converse does not hold,
because the substitution may map to a term with invalid arities
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validArities_inductionMeasure {m q : Term} {σ : Substitution}
    (hm : m.HasValidArities initialArityTable)
    (hq : q.HasValidArities initialArityTable)
    (hσ : σ.HasValidArities initialArityTable) :
    (inductionMeasure m q σ).HasValidArities initialArityTable := by
  simp [inductionMeasure, hm, hq, Term.validArities_subst hm hσ]

/--
The formulas for the measure conditions of induction have valid arities
if their terms and their substitutions have valid arities.
-/
theorem Formula.validArities_of_mem_inductionMeasures
    {m : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hm : m.HasValidArities initialArityTable)
    (hqs : ∀ q ∈ qs, q.HasValidArities initialArityTable)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, σ.HasValidArities initialArityTable)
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
## Validity of Arities in Theorems
-/

/--
A theorem within an arity table and a package system has valid arities,
if the axioms have valid arities
and the arity table includes the initial arity table.

The proof is by induction on the derivation of the theorem.
The built-in axioms have valid arities in the initial arity table,
and thus in every arity table that includes it.
-/
theorem IsTheoremIn.validArities
    {arities : ArityTable}
    {pkgsys : PackageSystem}
    {axioms : Finset Formula}
    {φ : Formula}
    (harities : initialArityTable.entries ⊆ arities.entries)
    (haxioms : ∀ ψ ∈ axioms, ψ.HasValidArities arities)
    (h : IsTheoremIn arities pkgsys axioms φ) :
    φ.HasValidArities arities := by
  induction h with
  | fromAxiom φ hmem => exact haxioms φ hmem
  | fromBuiltinFormulaAxiom φ hmem =>
    apply Formula.validArities_mono harities
    exact Formula.validArities_of_mem_formulaAxioms hmem
  | fromBuiltinTermAxiom t hmem =>
    apply Formula.validArities_mono harities
    exact Formula.validArities_neq_constNil_of_mem_termAxioms hmem
  | propositional φ hφ _ => exact ⟨hφ, hφ⟩
  | expansion φ1 φ2 hφ1 _ _ ih => exact ⟨hφ1, ih⟩
  | contraction φ _ ih => exact ih.1
  | associativity φ1 φ2 φ3 _ ih => exact ⟨⟨ih.1, ih.2.1⟩, ih.2.2⟩
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact ⟨ih1.2, ih2.2⟩
  | instantiation φ σ hσ _ _ ih => exact Formula.validArities_subst ih hσ
  | equalityFunc f n hf =>
    exact (Formula.validArities_axiomSchemaEqualityForFunctions f n _).mpr hf
  | induction p qs σss m lenProof _ _ _ _ ihBase _ _ _ =>
    exact ⟨Term.validArities_of_validArities_inductionBase ihBase,
           Term.validArities_const _ _⟩
