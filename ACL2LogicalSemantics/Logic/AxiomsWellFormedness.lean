/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Axioms
import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.AbbreviationsWellFormedness

--------------------------------------------------------------------------------

/-!
# Well-Formedness of the Axioms of the ACL2 Logic

We prove that the built-in axioms are well-formed
with respect to the initial signature.

The axioms are built using abbreviations in `Abbreviations.lean`.
Thus, the proofs unfold the axioms,
and then use the theorems about the well-formedness of the abbreviations
in `AbbreviationsWellFormedness.lean`.
The proofs do not expand the abbreviations into the logic syntax;
in particular, they do not expand
the list of quoted symbols in `axiomAcl2Package`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

-- Unfold the abbreviations for specific variables.
attribute [local simp]
  varC varL varN varP varQ varR varX varY varZ
  varX1 varX2 varY1 varY2
  varLst varPkg varPkgName varStr

/--
All the axioms expressed as formulas
are well-formed in the initial signature.
-/
theorem Formula.wellFormed_of_mem_formulaAxioms {φ : Formula}
    (h : φ ∈ formulaAxioms) : φ.WellFormed initSig := by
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
are well-formed in the initial signature.
-/
theorem Term.wellFormed_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) : t.WellFormed initSig := by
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
are well-formed in the initial signature.

These are the formulas `t ≠ NIL`,
where `t` is an axiom expressed as a term.
-/
theorem Formula.wellFormed_neq_constNil_of_mem_termAxioms {t : Term}
    (h : t ∈ termAxioms) : (Formula.neq t constNil).WellFormed initSig := by
  simp [Term.wellFormed_of_mem_termAxioms h]
