/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.Signatures
import ACL2LogicalSemantics.Logic.AbbreviationsWellFormed

--------------------------------------------------------------------------------

/-!
# Well-Formedness of the Induction Formulas of the ACL2 Logic

We prove that the formulas for the induction rule of inference
are well-formed with respect to the initial signature,
if the terms from which they are built are well-formed,
and the substitutions from which they are built
map variables to well-formed terms.

The formulas without substitutions are well-formed iff their terms are.
For the formulas with substitutions, only one direction holds,
because a substitution may map to an ill-formed term
a variable that does not occur in the term to which it is applied.

We also prove that, in every signature,
if the formula for the base case is well-formed,
so is the term that the induction rule derives.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-- Well-formedness of the formula for the base case of induction. -/
@[simp]
theorem Formula.wellFormed_inductionBase (p : Term) (qs : List Term) :
    (inductionBase p qs).WellFormed initSig ↔
    p.WellFormed initSig ∧ ∀ q ∈ qs, q.WellFormed initSig := by
  simp [inductionBase, and_comm]

/--
If the formula for the base case of induction is well-formed,
so is the term `p` that the induction rule derives.

This holds for every signature,
because `p` is an argument of a function call in the formula.
-/
theorem Term.wellFormed_of_wellFormed_inductionBase
    {p : Term} {qs : List Term} {sig : Sig}
    (h : (inductionBase p qs).WellFormed sig) :
    p.WellFormed sig := by
  simp only [inductionBase,
             callImplies,
             Formula.wellFormed_neq,
             Term.WellFormed] at h
  exact h.1.2 p (by simp)

/--
The formula for an induction step is well-formed
if its terms are well-formed
and its substitutions map variables to well-formed terms.
-/
theorem Formula.wellFormed_inductionStep {p q : Term} {σs : List Subst}
    (hp : p.WellFormed initSig) (hq : q.WellFormed initSig)
    (hσs : ∀ σ ∈ σs, ∀ v t, σ.lookup v = some t → t.WellFormed initSig) :
    (inductionStep p q σs).WellFormed initSig := by
  simp only [inductionStep, Formula.wellFormed_neq, Term.wellFormed_callImplies,
             Term.wellFormed_and, Term.wellFormed_const, and_true,
             List.forall_mem_cons, List.mem_map, forall_exists_index, and_imp,
             forall_apply_eq_imp_iff₂]
  exact ⟨⟨hq, fun σ hσ => hp.subst (hσs σ hσ)⟩, hp⟩

/--
The formulas for the induction steps are well-formed
if their terms are well-formed
and their substitutions map variables to well-formed terms.
-/
theorem Formula.wellFormed_of_mem_inductionSteps
    {p : Term}
    {qs : List Term}
    {σss : List (List Subst)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hp : p.WellFormed initSig)
    (hqs : ∀ q ∈ qs, q.WellFormed initSig)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, ∀ v t,
              σ.lookup v = some t → t.WellFormed initSig)
    (h : φ ∈ inductionSteps p qs σss lenProof) :
    φ.WellFormed initSig := by
  simp only [inductionSteps,
             ← List.map_uncurry_zip_eq_zipWith,
             List.mem_map] at h
  obtain ⟨⟨q, σs⟩, hmem, rfl⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  exact Formula.wellFormed_inductionStep hp (hqs q hq) (hσss σs hσs)

/-- Well-formedness of the formula for the ordinal condition of induction. -/
@[simp]
theorem Formula.wellFormed_inductionOrdinal (m : Term) :
    (inductionOrdinal m).WellFormed initSig ↔ m.WellFormed initSig := by
  simp [inductionOrdinal]

/--
The formula for a measure condition of induction is well-formed
if its terms are well-formed
and its substitution maps variables to well-formed terms.
-/
theorem Formula.wellFormed_inductionMeasure {m q : Term} {σ : Subst}
    (hm : m.WellFormed initSig)
    (hq : q.WellFormed initSig)
    (hσ : ∀ v t, σ.lookup v = some t → t.WellFormed initSig) :
    (inductionMeasure m q σ).WellFormed initSig := by
  simp [inductionMeasure, hm, hq, hm.subst hσ]

/--
The formulas for the measure conditions of induction are well-formed
if their terms are well-formed
and their substitutions map variables to well-formed terms.
-/
theorem Formula.wellFormed_of_mem_inductionMeasures
    {m : Term}
    {qs : List Term}
    {σss : List (List Subst)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    (hm : m.WellFormed initSig)
    (hqs : ∀ q ∈ qs, q.WellFormed initSig)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, ∀ v t,
              σ.lookup v = some t → t.WellFormed initSig)
    (h : φ ∈ inductionMeasures m qs σss lenProof) :
    φ.WellFormed initSig := by
  simp only [inductionMeasures, ← List.map_uncurry_zip_eq_zipWith,
             List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨q, σs⟩, hmem, rfl⟩, hφ⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  simp only [Function.uncurry, List.mem_map] at hφ
  obtain ⟨σ, hσ, rfl⟩ := hφ
  exact Formula.wellFormed_inductionMeasure hm (hqs q hq) (hσss σs hσs σ hσ)
