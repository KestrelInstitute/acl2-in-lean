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
import ACL2LogicalSemantics.Logic.InductionFormulasWellFormedness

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
