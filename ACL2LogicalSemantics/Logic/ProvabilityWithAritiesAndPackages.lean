/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.ArityTables

--------------------------------------------------------------------------------

/-!
# Provability within an Arity Table and a Package System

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
are also theorems according to `IsTheorem`.
In `ProvabilityValidArities.lean` we prove that they have valid arities,
under suitable conditions.

We plan to extend this predicate with a package system,
by adding conditions on the validity of variable symbols.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/--
Provability of a theorem from a set of axioms, within an arity table.

The inference rules are the same as the ones of `IsTheorem`,
with an additional premise in four of them:

- In `propositional`, the formula must have valid arities.

- In `expansion`, the added formula must have valid arities.

- In `instantiation`, the substitution must have valid arities.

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
    σ.HasValidArities arities →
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
