/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Axioms
import ACL2LogicalSemantics.Logic.PackageSystems
import ACL2LogicalSemantics.Logic.ArityTablesValidSymbols
import ACL2LogicalSemantics.Logic.AxiomsValidArities
import ACL2LogicalSemantics.Logic.AbbreviationsValidVariableSymbols

--------------------------------------------------------------------------------

/-!
# Symbol Validity in the Axioms of the ACL2 Logic

We prove that the built-in axioms have valid symbols
with respect to the initial package system.

We first prove that the axioms have valid variable symbols.
The axioms are built using abbreviations in `Abbreviations.lean`.
Thus, the proofs unfold the axioms,
and then use the theorems in `AbbreviationsValidVariableSymbols.lean`
about the validity of the variable symbols in the abbreviations,
together with the validity of the specific variable symbols
used in the axioms, which we prove by evaluation.
As in `AxiomsValidArities.lean`,
the proofs do not expand the abbreviations into the logic syntax.

We then prove that the axioms have valid symbols,
from the validity of their variable symbols,
the validity of their arities (proved in `AxiomsValidArities.lean`),
and the validity of the symbols in the initial arity table,
via the theorems in `ArityTablesValidSymbols.lean`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Variable Symbols in the Axioms
-/

/--
Validity of the variable symbols used in the built-in axioms,
in the initial package system.

Each conjunct corresponds to
an abbreviation for a specific variable in `Abbreviations.lean`.
The theorem is proved by evaluation in Lean's kernel.
-/
@[simp]
theorem Symbol.isValid_axiomVariables :
    (acl2Sym "C").IsValid initialPackageSystem ∧
    (acl2Sym "L").IsValid initialPackageSystem ∧
    (acl2Sym "N").IsValid initialPackageSystem ∧
    (acl2Sym "P").IsValid initialPackageSystem ∧
    (acl2Sym "Q").IsValid initialPackageSystem ∧
    (acl2Sym "R").IsValid initialPackageSystem ∧
    (acl2Sym "X").IsValid initialPackageSystem ∧
    (acl2Sym "Y").IsValid initialPackageSystem ∧
    (acl2Sym "Z").IsValid initialPackageSystem ∧
    (acl2Sym "X1").IsValid initialPackageSystem ∧
    (acl2Sym "X2").IsValid initialPackageSystem ∧
    (acl2Sym "Y1").IsValid initialPackageSystem ∧
    (acl2Sym "Y2").IsValid initialPackageSystem ∧
    (acl2Sym "LST").IsValid initialPackageSystem ∧
    (acl2Sym "PKG").IsValid initialPackageSystem ∧
    (acl2Sym "PKG-NAME").IsValid initialPackageSystem ∧
    (acl2Sym "STR").IsValid initialPackageSystem := by
  decide +kernel

-- Unfold the abbreviations for specific variables.
attribute [local simp]
  varC varL varN varP varQ varR varX varY varZ
  varX1 varX2 varY1 varY2
  varLst varPkg varPkgName varStr

/--
All the axioms expressed as formulas
have valid variable symbols in the initial package system.
-/
theorem Formula.validVariableSymbols_of_mem_formulaAxioms {φ : Formula}
    (h : φ ∈ formulaAxioms) :
    φ.HasValidVariableSymbols initialPackageSystem := by
  revert φ
  simp [formulaAxioms,
        axiomEqualityForEqual,
        axiomReflexivity,
        axiomTIsNotNil,
        axiomEqualDefT,
        axiomEqualDefNil,
        axiomIfDefNil,
        axiomIfDefNotNil,
        axiomNotDef,
        axiomImpliesDef,
        axiomIffDef,
        axiomBooleanpDef,
        axiomAcl2NumberpDef,
        axiomFixDef,
        axiomCharacterListpDef,
        axiomMemberSymbolNameDef,
        axiomAtomDef,
        axiomMakeCharacterListDef,
        axiomNatpDef,
        axiomPospDef,
        axiomOFinpDef,
        axiomOFirstExptDef,
        axiomOFirstCoeffDef,
        axiomORstDef,
        axiomOLessThanDef,
        axiomOPDef,
        axiomLenDef,
        axiomLengthDef,
        axiomIntegerAbsDef,
        axiomAcl2CountDef,
        axiomSymbolListpDef,
        axiomMemberEqualDef,
        axiomNoDuplicatespEqualDef,
        axiomBadAtomDef]

/--
All the axioms expressed as terms
have valid variable symbols in the initial package system.
-/
theorem Term.validVariableSymbols_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) :
    t.HasValidVariableSymbols initialPackageSystem := by
  revert t
  simp [termAxioms,
        axiomBooleanpComplexRationalp,
        axiomBooleanpRationalp,
        axiomBooleanpIntegerp,
        axiomBooleanpEqual,
        axiomBooleanpConsp,
        axiomBooleanpSymbolp,
        axiomBooleanpStringp,
        axiomBooleanpCharacterp,
        axiomBooleanpLessThan,
        axiomDisjointComplexRationalpAndRationalp,
        axiomIntegerImpliesRational,
        axiomDisjointness,
        axiomClosure,
        axiomAssociativityOfPlus,
        axiomCommutativityOfPlus,
        axiomUnicityOf0,
        axiomInverseOfPlus,
        axiomAssociativityOfTimes,
        axiomCommutativityOfTimes,
        axiomUnicityOf1,
        axiomInverseOfTimes,
        axiomDistributivity,
        axiomLessThanOnOthers,
        axiomZero,
        axiomTrichotomy,
        axiomPositive,
        axiomRationalImplies1,
        axiomRationalImplies2,
        axiomComplexImplies1,
        axiomComplexDefinition,
        axiomSquareOfI,
        axiomNonzeroImagpart,
        axiomRealpartImagpartElim,
        axiomRealpartComplex,
        axiomImagpartComplex,
        axiomNonnegativeProduct,
        axiomInteger0,
        axiomInteger1,
        axiom0LessThan1,
        axiomIntegerStep,
        axiomLowestTerms,
        axiomConspCons,
        axiomCarCdrElim,
        axiomCarCons,
        axiomCdrCons,
        axiomCharCodeType,
        axiomCodeCharType,
        axiomCodeCharCharCodeIsIdentity,
        axiomCharCodeCodeCharIsIdentity,
        axiomCoerceInverse1,
        axiomCoerceInverse2,
        axiomStringpCoerceToString,
        axiomCharacterListpCoerce,
        axiomSymbolPackageNamePkgWitnessName,
        axiomSymbolNamePkgWitness,
        axiomNilSymbol,
        axiomStringSymbol,
        axiomStringpSymbolName,
        axiomStringpSymbolPackageName,
        axiomSymbolpInternInPackageOfSymbol,
        axiomInternInPackageOfSymbolSymbolName,
        axiomSymbolNameInternInPackageOfSymbol,
        axiomLispPackage,
        axiomKeywordPackage,
        axiomAcl2Package,
        axiomAcl2InputChannelPackage,
        axiomAcl2OutputChannelPackage,
        axiomSymbolPackageNameInternInPackageOfSymbol,
        axiomInternInPackageOfSymbolIsIdentity,
        axiomCompletionOfPlus,
        axiomCompletionOfTimes,
        axiomCompletionOfUnaryMinus,
        axiomCompletionOfUnarySlash,
        axiomCompletionOfLessThan,
        axiomCompletionOfCar,
        axiomCompletionOfCdr,
        axiomCompletionOfCharCode,
        axiomCompletionOfCodeChar,
        axiomCompletionOfComplex,
        axiomCompletionOfCoerce,
        axiomCompletionOfDenominator,
        axiomCompletionOfImagpart,
        axiomCompletionOfInternInPackageOfSymbol,
        axiomCompletionOfNumerator,
        axiomCompletionOfRealpart,
        axiomCompletionOfSymbolName,
        axiomCompletionOfSymbolPackageName,
        axiomAcl2CountType,
        axiomCompletionOfPkgImports,
        axiomSymbolListpPkgImports,
        axiomNoDuplicatespEqPkgImports,
        axiomSymbolpPkgWitness,
        axiomBooleanpBadAtomLeq,
        axiomBadAtomLeqAntisymmetric,
        axiomBadAtomLeqTransitive,
        axiomBadAtomLeqTotal]

/--
All the formulas abbreviated by the axioms expressed as terms
have valid variable symbols in the initial package system.

These are the formulas `t ≠ NIL`,
where `t` is an axiom expressed as a term.
-/
theorem Formula.validVariableSymbols_neq_constNil_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) :
    (Formula.neq t constNil).HasValidVariableSymbols initialPackageSystem := by
  simp [Term.validVariableSymbols_of_mem_termAxioms h]

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in the Axioms
-/

/--
All the axioms expressed as formulas
have valid symbols in the initial package system.
-/
theorem Formula.validSymbols_of_mem_formulaAxioms {φ : Formula}
    (h : φ ∈ formulaAxioms) :
    φ.HasValidSymbols initialPackageSystem :=
  Formula.validSymbols_of_validArities
    ArityTable.validSymbols_initialArityTable
    (Formula.validArities_of_mem_formulaAxioms h)
    (Formula.validVariableSymbols_of_mem_formulaAxioms h)

/--
All the axioms expressed as terms
have valid symbols in the initial package system.
-/
theorem Term.validSymbols_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) :
    t.HasValidSymbols initialPackageSystem :=
  Term.validSymbols_of_validArities
    ArityTable.validSymbols_initialArityTable
    (Term.validArities_of_mem_termAxioms h)
    (Term.validVariableSymbols_of_mem_termAxioms h)

/--
All the formulas abbreviated by the axioms expressed as terms
have valid symbols in the initial package system.

These are the formulas `t ≠ NIL`,
where `t` is an axiom expressed as a term.
-/
theorem Formula.validSymbols_neq_constNil_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) :
    (Formula.neq t constNil).HasValidSymbols initialPackageSystem :=
  Formula.validSymbols_of_validArities
    ArityTable.validSymbols_initialArityTable
    (Formula.validArities_neq_constNil_of_mem_termAxioms h)
    (Formula.validVariableSymbols_neq_constNil_of_mem_termAxioms h)
