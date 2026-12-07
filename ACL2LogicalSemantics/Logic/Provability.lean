/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Substitutions
import ACL2LogicalSemantics.Logic.Axioms

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

def axiomSchemaEqualityForFunctions (f : Symbol) (n : Nat) : Formula :=
  let eqXiYi (i : Nat) : Formula := .eq (varNameNum "X" i) (varNameNum "Y" i)
  let eqsX1Y1_XnYn := (1...=n).toList.map eqXiYi
  let X1_Xn := (1...=n).toList.map (varNameNum "X" ·)
  let Y1_Yn := (1...=n).toList.map (varNameNum "Y" ·)
  Formula.impList eqsX1Y1_XnYn (.eq (.call f X1_Xn) (.call f Y1_Yn))

--------------------------------------------------------------------------------

def inductionBase (p : Term) (qs : List Term) : Formula :=
  .neq (callImplies (Term.and (qs.map callNot)) p) constNil

def inductionStep (p : Term) (q : Term) (σs : List Subst) : Formula :=
  .neq (callImplies (Term.and (q :: (σs.map (p.subst ·)))) p) constNil

def inductionSteps (p : Term) (qs : List Term) (σss : List (List Subst))
                   (_lenProof : qs.length = σss.length := by simp)
                   : List Formula :=
  List.zipWith (λ q σs => inductionStep p q σs) qs σss

def inductionOrdinal (m : Term) : Formula :=
  .neq (callOP m) constNil

def inductionMeasure (m : Term) (q : Term) (σ : Subst) : Formula :=
  .neq (callImplies q (callOLessThan (m.subst σ) m)) constNil

def inductionMeasures (m : Term) (q : Term) (σs : List Subst) : List Formula :=
  σs.map (inductionMeasure m q)

def inductionMeasuress (m : Term) (qs : List Term) (σss : List (List Subst))
                       (_lenProof : qs.length = σss.length := by simp)
                       : List Formula :=
  List.flatten (List.zipWith (inductionMeasures m) qs σss)

--------------------------------------------------------------------------------

inductive Provable (Φ : Finset Formula) : Formula → Prop where
  | assumption (φ : Formula) :
    φ ∈ Φ →
    Provable Φ φ
  | propositional (φ : Formula) :
    Provable Φ (.or (.not φ) φ)
  | expansion (φ1 : Formula) (φ2 : Formula) :
    Provable Φ φ2 →
    Provable Φ (.or φ1 φ2)
  | contraction (φ : Formula) :
    Provable Φ (.or φ φ) →
    Provable Φ φ
  | associativity (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    Provable Φ (.or φ1 (.or φ2 φ3)) →
    Provable Φ (.or (.or φ1 φ2) φ3)
  | cut (φ1 : Formula) (φ2 : Formula) (φ3 : Formula) :
    Provable Φ (.or φ1 φ2) →
    Provable Φ (.or (.not φ1) φ3) →
    Provable Φ (.or φ2 φ3)
  | instantiation (φ : Formula) (σ : Subst) :
    Provable Φ φ →
    Provable Φ (φ.subst σ)
  | equalityFunc (f : Symbol) (n : Nat) :
    Provable Φ (axiomSchemaEqualityForFunctions f n)
  | axiomFormula (φ : Formula) :
    φ ∈ formulaAxioms →
    Provable Φ φ
  | axiomTerm (t : Term) :
    t ∈ termAxioms →
    Provable Φ (.neq t constNil)
  | induction (p : Term) (qs : List Term) (σss : List (List Subst)) (m : Term)
              (lenProof : qs.length = σss.length := by simp) :
    Provable Φ (inductionBase p qs) →
    (∀ φ ∈ inductionSteps p qs σss lenProof, Provable Φ φ) →
    Provable Φ (inductionOrdinal m) →
    (∀ φ ∈ inductionMeasuress m qs σss lenProof, Provable Φ φ) →
    Provable Φ (.neq p constNil)
