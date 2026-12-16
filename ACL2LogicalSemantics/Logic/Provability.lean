/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Substitutions
import ACL2LogicalSemantics.Logic.Axioms

--------------------------------------------------------------------------------

/-!
# Provability in the ACL2 Logic

[PDL] defines provability of formulas in the context of a history.
Our formalization uses a more modular approach,
where the provability of formulas is defined
in the context of a set of formulas,
which can be viewed as the axioms in the history.
We formulate provability as judgments of the form `Φ ⊢ φ`,
where `Φ` is a set of formulas and `φ` is a formula:
`Φ` are the axioms, and `φ` is the theorem;
note that each axiom and the theorem are
implicitly universally quantified over their own variables.
We formalize these judgments via a binary predicate,
inductively defined via inference rules.

Our inference rules capture
what [PDL:5] and [PDL:11] call 'rules of inference',
as well as what [PDL:5] calls 'axiom schemas';
the latter are inference rules without provability premises
(with the exception of reflexivity,
which we capture as the axiom `axiomReflexivity`).
We also capture the built-in axioms of the ACL2 logic
as inference rules without provability premises,
which pick the axiom from a defined collection.
(An alternative is to require these axioms to be always part of `Φ`,
but our current approach seems simpler.)

Our formalization of provability dispenses with the notion of arities,
as explained in the module documentation in `Syntax.lean`.

We plan to formalize histories and admissibility of events separately,
on top of provability.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Formulas of Equality Axioms for Functions
-/

/--
Formula of an equality axiom for a function [PDL:5].

This is parameterized over the function symbol and also over the arity.
As explained in the module documentation in `Syntax.lean`,
function symbols are regarded as overloaded.
-/
def axiomSchemaEqualityForFunctions (f : Symbol) (n : Nat) : Formula :=
  let eqXiYi (i : Nat) : Formula := .eq (varNameNum "X" i) (varNameNum "Y" i)
  let eqsX1Y1_XnYn := (1...=n).toList.map eqXiYi
  let X1_Xn := (1...=n).toList.map (varNameNum "X" ·)
  let Y1_Yn := (1...=n).toList.map (varNameNum "Y" ·)
  Formula.impList eqsX1Y1_XnYn (.eq (.call f X1_Xn) (.call f Y1_Yn))

--------------------------------------------------------------------------------

/-!
## Formulas for Induction
-/

/--
Formula for the base case of the induction rule of inference [PDL:11].
-/
def inductionBase (p : Term) (qs : List Term) : Formula :=
  .neq (callImplies (Term.and (qs.map callNot)) p) constNil

/--
Formula for an induction step of
the induction rule of inference [PDL:11].

Here `σs` is the list of substitutions `σᵢ,₁, ..., σᵢ,ₕᵢ` in [PDL:11].
-/
def inductionStep (p : Term) (q : Term) (σs : List Substitution) : Formula :=
  .neq (callImplies (Term.and (q :: (σs.map (p.subst ·)))) p) constNil

/--
Formulas for the induction steps of the induction rule of inference [PDL:11].

Here `σss` is the list of lists of substitutions
`σ₁,₁, ..., σ₁,ₕ₁; ...; σₖ,₁, ..., σₖ,ₕₖ` in [PDL:11].
-/
def inductionSteps (p : Term) (qs : List Term) (σss : List (List Substitution))
                   (_lenProof : qs.length = σss.length := by simp)
                   : List Formula :=
  List.zipWith (λ q σs => inductionStep p q σs) qs σss

/--
Formula for the ordinal condition of the induction rule of inference [PDL:11].

[PDL:11] uses `e0-ordinalp`,
but it is `o-p` [man:o-p] in [impl],
which has evolved since [PDL].
-/
def inductionOrdinal (m : Term) : Formula :=
  .neq (callOP m) constNil

/--
Formula for a measure condition of the induction rule of inference [PDL:11].

Here `σ` is the substitution `σᵢ,ⱼ` in [PDL:11].

[PDL:11] uses `e0-ord-<`,
but it is `o<` [man:o<] in [impl],
which has evolved since [PDL].
-/
def inductionMeasure (m : Term) (q : Term) (σ : Substitution) : Formula :=
  .neq (callImplies q (callOLessThan (m.subst σ) m)) constNil

/--
Formulas for the measure conditions of the induction rule of inference [PDL:11].

Here `σss` is the list of lists of substitutions
`σ₁,₁, ..., σ₁,ₕ₁; ...; σₖ,₁, ..., σₖ,ₕₖ` in [PDL:11].
-/
def inductionMeasures (m : Term) (qs : List Term)
                      (σss : List (List Substitution))
                      (_lenProof : qs.length = σss.length := by simp)
                      : List Formula :=
  List.flatten (List.zipWith (λ q σs => σs.map (inductionMeasure m q)) qs σss)

--------------------------------------------------------------------------------

/-!
## Definition of Provability
-/

/--
Provability of a theorem `φ` from a set of axioms `Φ`.

We formalize the judgment `Φ ⊢ φ` (see the documentation of this module)
as `IsTheorem Φ φ`.

The `fromAxiom` inference rule is implied by [PDL:2].
It makes every axiom in the set a theorem.

The `fromBuiltinFormulaAxiom` and `fromBuiltinTermAxiom` inference rules
say that the built-in axioms are theorems.
See the documentation of this module for a discussion on this.

The `propositional` inference rule captures
the propositional axiom schema in [PDL:5].

The
`expansion`,
`contraction`,
`associativity`,
`cut`, and
`instantiation`
inference rules capture the homonymous rules of inference in [PDL:5].

The `equalityFunc` inference rule captures
the equality axiom schema for functions in [PDL:5].

The `induction` inference rule
captures the homonymous rule of inference in [PDL:11].
-/
inductive IsTheorem (axioms : Finset Formula) : Formula → Prop where
  | fromAxiom (φ : Formula) :
    φ ∈ axioms →
    IsTheorem axioms φ
  | fromBuiltinFormulaAxiom (φ : Formula) :
    φ ∈ formulaAxioms →
    IsTheorem axioms φ
  | fromBuiltinTermAxiom (t : Term) :
    t ∈ termAxioms →
    IsTheorem axioms (.neq t constNil)
  | propositional (φ : Formula) :
    IsTheorem axioms (.or (.not φ) φ)
  | expansion (φ1 : Formula) (φ2 : Formula) :
    IsTheorem axioms φ2 →
    IsTheorem axioms (.or φ1 φ2)
  | contraction (φ : Formula) :
    IsTheorem axioms (.or φ φ) →
    IsTheorem axioms φ
  | associativity (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheorem axioms (.or φ1 (.or φ2 φ3)) →
    IsTheorem axioms (.or (.or φ1 φ2) φ3)
  | cut (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    IsTheorem axioms (.or φ1 φ2) →
    IsTheorem axioms (.or (.not φ1) φ3) →
    IsTheorem axioms (.or φ2 φ3)
  | instantiation (φ : Formula) (σ : Substitution) :
    IsTheorem axioms φ →
    IsTheorem axioms (φ.subst σ)
  | equalityFunc (f : Symbol) (n : Nat) :
    IsTheorem axioms (axiomSchemaEqualityForFunctions f n)
  | induction (p : Term) (qs : List Term) (σss : List (List Substitution))
              (m : Term) (lenProof : qs.length = σss.length := by simp) :
    IsTheorem axioms (inductionBase p qs) →
    (∀ φ ∈ inductionSteps p qs σss lenProof, IsTheorem axioms φ) →
    IsTheorem axioms (inductionOrdinal m) →
    (∀ φ ∈ inductionMeasures m qs σss lenProof, IsTheorem axioms φ) →
    IsTheorem axioms (.neq p constNil)

--------------------------------------------------------------------------------

/-!
## Monotonicity of Provability
-/

/--
Monotonicity of provability with respect to the axioms.

A theorem remains a theorem when more axioms are added:
if `axioms1 ⊆ axioms2`,
every theorem of `axioms1` is also a theorem of `axioms2`.

The proof is by induction on the derivation of the theorem;
the inclusion is only needed for the `fromAxiom` inference rule.
-/
theorem IsTheorem.mono {axioms1 axioms2 : Finset Formula} {φ : Formula}
                       (hsub : axioms1 ⊆ axioms2) (h : IsTheorem axioms1 φ)
                       : IsTheorem axioms2 φ := by
  induction h with
  | fromAxiom φ hmem => exact .fromAxiom φ (hsub hmem)
  | fromBuiltinFormulaAxiom φ hmem => exact .fromBuiltinFormulaAxiom φ hmem
  | fromBuiltinTermAxiom t hmem => exact .fromBuiltinTermAxiom t hmem
  | propositional φ => exact .propositional φ
  | expansion φ1 φ2 _ ih => exact .expansion φ1 φ2 ih
  | contraction φ _ ih => exact .contraction φ ih
  | associativity φ1 φ2 φ3 _ ih => exact .associativity φ1 φ2 φ3 ih
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact .cut φ1 φ2 φ3 ih1 ih2
  | instantiation φ σ _ ih => exact .instantiation φ σ ih
  | equalityFunc f n => exact .equalityFunc f n
  | induction p qs σss m lenProof _ _ _ _ ihBase ihSteps ihOrdinal ihMeasures =>
    exact .induction p qs σss m lenProof ihBase ihSteps ihOrdinal ihMeasures
