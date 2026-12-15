/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.Signatures
import ACL2LogicalSemantics.Logic.AbbreviationsWellFormed
import ACL2LogicalSemantics.Logic.AxiomWellFormedness

--------------------------------------------------------------------------------

/-!
# Well-Formedness and Provability in the ACL2 Logic

The provability predicate `IsTheorem` does not depend on signatures:
its inference rules do not require
the formulas in a derivation to be well-formed.
For instance, the `propositional` inference rule applies to every formula.
Thus, its theorems are not necessarily well-formed, even if the axioms are.

Here we define a provability predicate that depends on a signature,
by adding well-formedness conditions to the inference rules of `IsTheorem`
that introduce arbitrary formulas, substitutions, or functions.
This is closer to [PDL], where terms, formulas, and substitutions
are implicitly relative to a history [PDL:2], and thus to its arity table.

We prove that the theorems of this predicate
are also theorems according to `IsTheorem`,
and that they are well-formed if the axioms are well-formed
and the signature includes the initial signature.

To support the main provability well-formedness proof,
we also prove some well-formedness properties of
the equality and induction formulas used in the definition of provability.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Well-Formedness of the Formulas of Equality Axioms for Functions
-/

/--
Well-formedness of the formula of an equality axiom for a function.

The formula for a function symbol and an arity is well-formed iff
the signature assigns that arity to that function symbol.
This holds for every signature.
-/
@[simp]
theorem Formula.wellFormed_axiomSchemaEqualityForFunctions
    (f : Symbol) (n : Nat) (sig : Sig) :
    (axiomSchemaEqualityForFunctions f n).WellFormed sig ↔
    sig.lookup f = some n := by
  simp [axiomSchemaEqualityForFunctions, Term.WellFormed]

--------------------------------------------------------------------------------

/-!
## Well-Formedness of the Induction Formulas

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

--------------------------------------------------------------------------------

/-!
## Provability within a Signature
-/

----------------------------------------

/--
Provability of a theorem from a set of axioms, within a signature.

The inference rules are the same as the ones of `IsTheorem`,
with an additional premise in four of them:

- In `propositional`, the formula must be well-formed.

- In `expansion`, the added formula must be well-formed.

- In `instantiation`,
  the substitution must map variables to well-formed terms.

- In `equalityFunc`,
  the function must be in the signature, with the given arity.

The additional premises of `propositional` and `equalityFunc`
correspond to [PDL:2],
according to which the axioms of a history include
the instances of the propositional axiom schema for the formulas of the history,
and the instances of the equality axiom schema for functions
for the functions in the arity table of the history.

The other inference rules need no additional premises
to preserve well-formedness:
their conclusions are axioms,
or are built from formulas and terms that occur in their premises.
-/
inductive IsTheoremIn (sig : Sig) (axioms : Finset Formula)
                      : Formula → Prop where
  | fromAxiom (φ : Formula) :
    φ ∈ axioms →
    IsTheoremIn sig axioms φ
  | fromBuiltinFormulaAxiom (φ : Formula) :
    φ ∈ formulaAxioms →
    IsTheoremIn sig axioms φ
  | fromBuiltinTermAxiom (t : Term) :
    t ∈ termAxioms →
    IsTheoremIn sig axioms (.neq t constNil)
  | propositional (φ : Formula) :
    φ.WellFormed sig →
    IsTheoremIn sig axioms (.or (.not φ) φ)
  | expansion (φ1 : Formula) (φ2 : Formula) :
    φ1.WellFormed sig →
    IsTheoremIn sig axioms φ2 →
    IsTheoremIn sig axioms (.or φ1 φ2)
  | contraction (φ : Formula) :
    IsTheoremIn sig axioms (.or φ φ) →
    IsTheoremIn sig axioms φ
  | associativity (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheoremIn sig axioms (.or φ1 (.or φ2 φ3)) →
    IsTheoremIn sig axioms (.or (.or φ1 φ2) φ3)
  | cut (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheoremIn sig axioms (.or φ1 φ2) →
    IsTheoremIn sig axioms (.or (.not φ1) φ3) →
    IsTheoremIn sig axioms (.or φ2 φ3)
  | instantiation (φ : Formula) (σ : Subst) :
    (∀ v t, σ.lookup v = some t → t.WellFormed sig) →
    IsTheoremIn sig axioms φ →
    IsTheoremIn sig axioms (φ.subst σ)
  | equalityFunc (f : Symbol) (n : Nat) :
    sig.lookup f = some n →
    IsTheoremIn sig axioms (axiomSchemaEqualityForFunctions f n)
  | induction (p : Term) (qs : List Term) (σss : List (List Subst)) (m : Term)
              (lenProof : qs.length = σss.length := by simp) :
    IsTheoremIn sig axioms (inductionBase p qs) →
    (∀ φ ∈ inductionSteps p qs σss lenProof, IsTheoremIn sig axioms φ) →
    IsTheoremIn sig axioms (inductionOrdinal m) →
    (∀ φ ∈ inductionMeasures m qs σss lenProof, IsTheoremIn sig axioms φ) →
    IsTheoremIn sig axioms (.neq p constNil)

----------------------------------------

/--
A theorem within a signature is a theorem.

The proof is by induction on the derivation of the theorem,
dropping the additional premises of the inference rules.
-/
theorem IsTheoremIn.isTheorem
    {sig : Sig}
    {axioms : Finset Formula}
    {φ : Formula}
    (h : IsTheoremIn sig axioms φ) :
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
A theorem within a signature is well-formed,
if the axioms are well-formed
and the signature includes the initial signature.

The proof is by induction on the derivation of the theorem.
The built-in axioms are well-formed in the initial signature,
and thus in every signature that includes it.
-/
theorem IsTheoremIn.wellFormed
    {sig : Sig}
    {axioms : Finset Formula}
    {φ : Formula}
    (hsig : initSig.entries ⊆ sig.entries)
    (haxioms : ∀ ψ ∈ axioms, ψ.WellFormed sig)
    (h : IsTheoremIn sig axioms φ) :
    φ.WellFormed sig := by
  induction h with
  | fromAxiom φ hmem => exact haxioms φ hmem
  | fromBuiltinFormulaAxiom φ hmem =>
    exact (Formula.wellFormed_of_mem_formulaAxioms hmem).mono hsig
  | fromBuiltinTermAxiom t hmem =>
    exact (Formula.wellFormed_neq_constNil_of_mem_termAxioms hmem).mono hsig
  | propositional φ hφ => exact ⟨hφ, hφ⟩
  | expansion φ1 φ2 hφ1 _ ih => exact ⟨hφ1, ih⟩
  | contraction φ _ ih => exact ih.1
  | associativity φ1 φ2 φ3 _ ih => exact ⟨⟨ih.1, ih.2.1⟩, ih.2.2⟩
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact ⟨ih1.2, ih2.2⟩
  | instantiation φ σ hσ _ ih => exact ih.subst hσ
  | equalityFunc f n hf =>
    exact (Formula.wellFormed_axiomSchemaEqualityForFunctions f n sig).mpr hf
  | induction p qs σss m lenProof _ _ _ _ ihBase _ _ _ =>
    exact ⟨Term.wellFormed_of_wellFormed_inductionBase ihBase,
           Term.wellFormed_const _ _⟩
