/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Abbreviations
import ACL2LogicalSemantics.Logic.PackageSystems

--------------------------------------------------------------------------------

/-!
# Variable Symbol Validity in the Abbreviations of the ACL2 Logic

We prove theorems about the validity of the variable symbols in
the abbreviations in `Abbreviations.lean`:
each abbreviation has valid variable symbols
if its components have valid variable symbols
(and, for most abbreviations, only if they do).
These theorems hold for every package system.

These theorems are simplification rules,
which reduce the validity of the variable symbols in
a term or formula built via the abbreviations
to the validity of the variable symbols in its components,
without expanding the abbreviations into the logic syntax.

We do not prove analogous theorems for the validity of all the symbols,
i.e. also the function symbols, in the abbreviations.
The validity of the function symbols follows from the validity of the arities
with respect to an arity table with valid symbols,
as proved in `ArityTablesValidSymbols.lean`;
the validity of the arities in the abbreviations
are proved in `AbbreviationsValidArities.lean`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Variable Symbols in Abbreviations for Terms

The theorems are in the same order as the abbreviations in `Abbreviations.lean`.
-/

----------------------------------------

/-!
### Validity of Variable Symbols in Abbreviations for Variables

A variable abbreviation consists of a variable symbol in the `ACL2` package,
whose validity depends on the name and on the package system.

We do not prove a theorem for `varNameNum` for now.
That abbreviation is only used in the equality axioms for functions
(see `Provability.lean`),
whose variable symbols are shown to be valid in `ProvabilityValidSymbols.lean`.

We do not prove theorems for the abbreviations for specific variables,
such as `varX`:
since they are defined via `varName`, it suffices to unfold them.
-/

/-- Validity of the variable symbols in a variable abbreviation. -/
@[simp]
theorem Term.validVariableSymbols_varName
    (name : String) (namePrf) (pkgsys : PackageSystem) :
    (varName name namePrf).HasValidVariableSymbols pkgsys ↔
    (acl2Sym name namePrf).IsValid pkgsys := by
  simp [varName]

----------------------------------------

/-!
### Validity of Variable Symbols in Abbreviations for Function Calls

A call of a built-in function has valid variable symbols
iff its arguments do.
The function symbol plays no role.
-/

/-- Validity of the variable symbols in a call of `ACL2-COUNT`. -/
@[simp]
theorem Term.validVariableSymbols_callAcl2Count
    (t : Term) (pkgsys : PackageSystem) :
    (callAcl2Count t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callAcl2Count, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `ACL2-NUMBERP`. -/
@[simp]
theorem Term.validVariableSymbols_callAcl2Numberp
    (t : Term) (pkgsys : PackageSystem) :
    (callAcl2Numberp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callAcl2Numberp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `ATOM`. -/
@[simp]
theorem Term.validVariableSymbols_callAtom
    (t : Term) (pkgsys : PackageSystem) :
    (callAtom t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callAtom, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `BAD-ATOM`. -/
@[simp]
theorem Term.validVariableSymbols_callBadAtom
    (t : Term) (pkgsys : PackageSystem) :
    (callBadAtom t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callBadAtom, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `BAD-ATOM<=`. -/
@[simp]
theorem Term.validVariableSymbols_callBadAtomLeq
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callBadAtomLeq t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callBadAtomLeq, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `BINARY-+`. -/
@[simp]
theorem Term.validVariableSymbols_callBinaryPlus
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callBinaryPlus t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callBinaryPlus, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `BINARY-*`. -/
@[simp]
theorem Term.validVariableSymbols_callBinaryTimes
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callBinaryTimes t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callBinaryTimes, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `BOOLEANP`. -/
@[simp]
theorem Term.validVariableSymbols_callBooleanp
    (t : Term) (pkgsys : PackageSystem) :
    (callBooleanp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callBooleanp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CAR`. -/
@[simp]
theorem Term.validVariableSymbols_callCar
    (t : Term) (pkgsys : PackageSystem) :
    (callCar t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCar, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CDR`. -/
@[simp]
theorem Term.validVariableSymbols_callCdr
    (t : Term) (pkgsys : PackageSystem) :
    (callCdr t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCdr, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CHARACTER-LISTP`. -/
@[simp]
theorem Term.validVariableSymbols_callCharacterListp
    (t : Term) (pkgsys : PackageSystem) :
    (callCharacterListp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCharacterListp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CHARACTERP`. -/
@[simp]
theorem Term.validVariableSymbols_callCharacterp
    (t : Term) (pkgsys : PackageSystem) :
    (callCharacterp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCharacterp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CHAR-CODE`. -/
@[simp]
theorem Term.validVariableSymbols_callCharCode
    (t : Term) (pkgsys : PackageSystem) :
    (callCharCode t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCharCode, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CODE-CHAR`. -/
@[simp]
theorem Term.validVariableSymbols_callCodeChar
    (t : Term) (pkgsys : PackageSystem) :
    (callCodeChar t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callCodeChar, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `COERCE`. -/
@[simp]
theorem Term.validVariableSymbols_callCoerce
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callCoerce t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callCoerce, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `COMPLEX`. -/
@[simp]
theorem Term.validVariableSymbols_callComplex
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callComplex t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callComplex, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `COMPLEX-RATIONALP`. -/
@[simp]
theorem Term.validVariableSymbols_callComplexRationalp
    (t : Term) (pkgsys : PackageSystem) :
    (callComplexRationalp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callComplexRationalp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CONS`. -/
@[simp]
theorem Term.validVariableSymbols_callCons
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callCons t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callCons, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `CONSP`. -/
@[simp]
theorem Term.validVariableSymbols_callConsp
    (t : Term) (pkgsys : PackageSystem) :
    (callConsp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callConsp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `DENOMINATOR`. -/
@[simp]
theorem Term.validVariableSymbols_callDenominator
    (t : Term) (pkgsys : PackageSystem) :
    (callDenominator t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callDenominator, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `EQUAL`. -/
@[simp]
theorem Term.validVariableSymbols_callEqual
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callEqual t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callEqual, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `FIX`. -/
@[simp]
theorem Term.validVariableSymbols_callFix
    (t : Term) (pkgsys : PackageSystem) :
    (callFix t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callFix, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `IF`. -/
@[simp]
theorem Term.validVariableSymbols_callIf
    (t1 t2 t3 : Term) (pkgsys : PackageSystem) :
    (callIf t1 t2 t3).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧
    t2.HasValidVariableSymbols pkgsys ∧
    t3.HasValidVariableSymbols pkgsys := by
  simp [callIf, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `IFF`. -/
@[simp]
theorem Term.validVariableSymbols_callIff
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callIff t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callIff, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `IMAGPART`. -/
@[simp]
theorem Term.validVariableSymbols_callImagpart
    (t : Term) (pkgsys : PackageSystem) :
    (callImagpart t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callImagpart, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `IMPLIES`. -/
@[simp]
theorem Term.validVariableSymbols_callImplies
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callImplies t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callImplies, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `INTEGER-ABS`. -/
@[simp]
theorem Term.validVariableSymbols_callIntegerAbs
    (t : Term) (pkgsys : PackageSystem) :
    (callIntegerAbs t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callIntegerAbs, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `INTEGERP`. -/
@[simp]
theorem Term.validVariableSymbols_callIntegerp
    (t : Term) (pkgsys : PackageSystem) :
    (callIntegerp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callIntegerp, Term.HasValidVariableSymbols]

/--
Validity of the variable symbols in
a call of `INTERN-IN-PACKAGE-OF-SYMBOL`.
-/
@[simp]
theorem Term.validVariableSymbols_callInternInPackageOfSymbol
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callInternInPackageOfSymbol t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callInternInPackageOfSymbol, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `LEN`. -/
@[simp]
theorem Term.validVariableSymbols_callLen
    (t : Term) (pkgsys : PackageSystem) :
    (callLen t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callLen, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `LENGTH`. -/
@[simp]
theorem Term.validVariableSymbols_callLength
    (t : Term) (pkgsys : PackageSystem) :
    (callLength t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callLength, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `<`. -/
@[simp]
theorem Term.validVariableSymbols_callLessThan
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callLessThan t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callLessThan, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `MAKE-CHARACTER-LIST`. -/
@[simp]
theorem Term.validVariableSymbols_callMakeCharacterList
    (t : Term) (pkgsys : PackageSystem) :
    (callMakeCharacterList t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callMakeCharacterList, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `MEMBER-EQUAL`. -/
@[simp]
theorem Term.validVariableSymbols_callMemberEqual
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callMemberEqual t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callMemberEqual, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `MEMBER-SYMBOL-NAME`. -/
@[simp]
theorem Term.validVariableSymbols_callMemberSymbolName
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callMemberSymbolName t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callMemberSymbolName, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `NATP`. -/
@[simp]
theorem Term.validVariableSymbols_callNatp
    (t : Term) (pkgsys : PackageSystem) :
    (callNatp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callNatp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `NO-DUPLICATESP-EQUAL`. -/
@[simp]
theorem Term.validVariableSymbols_callNoDuplicatespEqual
    (t : Term) (pkgsys : PackageSystem) :
    (callNoDuplicatespEqual t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callNoDuplicatespEqual, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `NOT`. -/
@[simp]
theorem Term.validVariableSymbols_callNot
    (t : Term) (pkgsys : PackageSystem) :
    (callNot t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callNot, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `NUMERATOR`. -/
@[simp]
theorem Term.validVariableSymbols_callNumerator
    (t : Term) (pkgsys : PackageSystem) :
    (callNumerator t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callNumerator, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O-FINP`. -/
@[simp]
theorem Term.validVariableSymbols_callOFinp
    (t : Term) (pkgsys : PackageSystem) :
    (callOFinp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callOFinp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O-FIRST-COEFF`. -/
@[simp]
theorem Term.validVariableSymbols_callOFirstCoeff
    (t : Term) (pkgsys : PackageSystem) :
    (callOFirstCoeff t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callOFirstCoeff, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O-FIRST-EXPT`. -/
@[simp]
theorem Term.validVariableSymbols_callOFirstExpt
    (t : Term) (pkgsys : PackageSystem) :
    (callOFirstExpt t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callOFirstExpt, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O<`. -/
@[simp]
theorem Term.validVariableSymbols_callOLessThan
    (t1 t2 : Term) (pkgsys : PackageSystem) :
    (callOLessThan t1 t2).HasValidVariableSymbols pkgsys ↔
    t1.HasValidVariableSymbols pkgsys ∧ t2.HasValidVariableSymbols pkgsys := by
  simp [callOLessThan, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O-P`. -/
@[simp]
theorem Term.validVariableSymbols_callOP
    (t : Term) (pkgsys : PackageSystem) :
    (callOP t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callOP, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `O-RST`. -/
@[simp]
theorem Term.validVariableSymbols_callORst
    (t : Term) (pkgsys : PackageSystem) :
    (callORst t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callORst, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `PKG-IMPORTS`. -/
@[simp]
theorem Term.validVariableSymbols_callPkgImports
    (t : Term) (pkgsys : PackageSystem) :
    (callPkgImports t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callPkgImports, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `PKG-WITNESS`. -/
@[simp]
theorem Term.validVariableSymbols_callPkgWitness
    (t : Term) (pkgsys : PackageSystem) :
    (callPkgWitness t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callPkgWitness, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `POSP`. -/
@[simp]
theorem Term.validVariableSymbols_callPosp
    (t : Term) (pkgsys : PackageSystem) :
    (callPosp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callPosp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `RATIONALP`. -/
@[simp]
theorem Term.validVariableSymbols_callRationalp
    (t : Term) (pkgsys : PackageSystem) :
    (callRationalp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callRationalp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `REALPART`. -/
@[simp]
theorem Term.validVariableSymbols_callRealpart
    (t : Term) (pkgsys : PackageSystem) :
    (callRealpart t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callRealpart, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `STRINGP`. -/
@[simp]
theorem Term.validVariableSymbols_callStringp
    (t : Term) (pkgsys : PackageSystem) :
    (callStringp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callStringp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `SYMBOL-LISTP`. -/
@[simp]
theorem Term.validVariableSymbols_callSymbolListp
    (t : Term) (pkgsys : PackageSystem) :
    (callSymbolListp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callSymbolListp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `SYMBOL-NAME`. -/
@[simp]
theorem Term.validVariableSymbols_callSymbolName
    (t : Term) (pkgsys : PackageSystem) :
    (callSymbolName t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callSymbolName, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `SYMBOLP`. -/
@[simp]
theorem Term.validVariableSymbols_callSymbolp
    (t : Term) (pkgsys : PackageSystem) :
    (callSymbolp t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callSymbolp, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `SYMBOL-PACKAGE-NAME`. -/
@[simp]
theorem Term.validVariableSymbols_callSymbolPackageName
    (t : Term) (pkgsys : PackageSystem) :
    (callSymbolPackageName t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callSymbolPackageName, Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in a call of `UNARY--`. -/
@[simp]
theorem Term.validVariableSymbols_callUnaryMinus
    (t : Term) (pkgsys : PackageSystem) :
    (callUnaryMinus t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callUnaryMinus, Term.HasValidVariableSymbols]

/--
Validity of the variable symbols in a call of `UNARY- /`.
(The extra space is to avoid closing the doc comment prematurely.)
-/
@[simp]
theorem Term.validVariableSymbols_callUnarySlash
    (t : Term) (pkgsys : PackageSystem) :
    (callUnarySlash t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [callUnarySlash, Term.HasValidVariableSymbols]

----------------------------------------

/-!
### Validity of Variable Symbols in Abbreviations for Macros (Part 1)
-/

/-- Validity of the variable symbols in a call of the `LIST` macro. -/
@[simp]
theorem Term.validVariableSymbols_list
    (ts : List Term) (pkgsys : PackageSystem) :
    (Term.list ts).HasValidVariableSymbols pkgsys ↔
    ∀ t ∈ ts, t.HasValidVariableSymbols pkgsys := by
  fun_induction Term.list ts <;> simp_all

/--
Validity of the variable symbols in
a call of the `+` macro on a list of terms.
-/
@[simp]
theorem Term.validVariableSymbols_add
    (ts : List Term) (pkgsys : PackageSystem) :
    (Term.add ts).HasValidVariableSymbols pkgsys ↔
    ∀ t ∈ ts, t.HasValidVariableSymbols pkgsys := by
  fun_induction Term.add ts <;> simp_all

/--
Validity of the variable symbols in
a call of the `*` macro on a list of terms.
-/
@[simp]
theorem Term.validVariableSymbols_mul
    (ts : List Term) (pkgsys : PackageSystem) :
    (Term.mul ts).HasValidVariableSymbols pkgsys ↔
    ∀ t ∈ ts, t.HasValidVariableSymbols pkgsys := by
  fun_induction Term.mul ts <;> simp_all

/-- Validity of the variable symbols in a call of the `-` macro on a term. -/
@[simp]
theorem Term.validVariableSymbols_neg
    (t : Term) (pkgsys : PackageSystem) :
    (Term.neg t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [Term.neg]

/-- Validity of the variable symbols in a call of the `-` macro on two terms. -/
@[simp]
theorem Term.validVariableSymbols_sub
    (t t' : Term) (pkgsys : PackageSystem) :
    (Term.sub t t').HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys ∧ t'.HasValidVariableSymbols pkgsys := by
  simp [Term.sub]

/-- Validity of the variable symbols in a call of the `/` macro on a term. -/
@[simp]
theorem Term.validVariableSymbols_inv
    (t : Term) (pkgsys : PackageSystem) :
    (Term.inv t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [Term.inv]

/-- Validity of the variable symbols in a call of the `/` macro on two terms. -/
@[simp]
theorem Term.validVariableSymbols_div
    (t t' : Term) (pkgsys : PackageSystem) :
    (Term.div t t').HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys ∧ t'.HasValidVariableSymbols pkgsys := by
  simp [Term.div]

----------------------------------------

/-!
### Validity of Variable Symbols in Abbreviations for Quoted Constants

The quoted constants always have valid variable symbols.
-/

/-- A quoted natural number always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_nat
    (n : Nat) (pkgsys : PackageSystem) :
    (Term.nat n).HasValidVariableSymbols pkgsys := by
  fun_induction Term.nat n <;> simp_all

/-- A quoted integer always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_int
    (i : Int) (pkgsys : PackageSystem) :
    (Term.int i).HasValidVariableSymbols pkgsys := by
  unfold Term.int
  split <;> simp

/-- A quoted rational number always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_rat
    (r : Rat) (pkgsys : PackageSystem) :
    (Term.rat r).HasValidVariableSymbols pkgsys := by
  unfold Term.rat
  split <;> simp

/-- A quoted complex number always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_complex
    (re im : Rat) (pkgsys : PackageSystem) :
    (Term.complex re im).HasValidVariableSymbols pkgsys := by
  unfold Term.complex
  split <;> simp

/-- A quoted character given by its code always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_char
    (code : UInt8) (pkgsys : PackageSystem) :
    (Term.char code).HasValidVariableSymbols pkgsys := by
  simp [Term.char]

/-- A quoted ASCII character always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_charAscii
    (char : Char) (prf) (pkgsys : PackageSystem) :
    (Term.charAscii char prf).HasValidVariableSymbols pkgsys := by
  simp [Term.charAscii]

/--
A quoted string given by a list of character codes
always has valid variable symbols.
-/
@[simp]
theorem Term.validVariableSymbols_string
    (codes : List UInt8) (pkgsys : PackageSystem) :
    (Term.string codes).HasValidVariableSymbols pkgsys := by
  simp [Term.string]

/-- A quoted ASCII string always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_stringAscii
    (str : String) (prf) (pkgsys : PackageSystem) :
    (Term.stringAscii str prf).HasValidVariableSymbols pkgsys := by
  simp [Term.stringAscii]

/-- A quoted symbol always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_symbol
    (sym : Symbol) (pkgsys : PackageSystem) :
    (Term.symbol sym).HasValidVariableSymbols pkgsys := by
  simp [Term.symbol]

/-- The symbol `T` always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_symT (pkgsys : PackageSystem) :
    symT.HasValidVariableSymbols pkgsys := by
  simp [symT]

/-- The symbol `NIL` always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_symNil (pkgsys : PackageSystem) :
    symNil.HasValidVariableSymbols pkgsys := by
  simp [symNil]

/-- The symbol `STRING` always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_symString (pkgsys : PackageSystem) :
    symString.HasValidVariableSymbols pkgsys := by
  simp [symString]

/-- The symbol `LIST` always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_symList (pkgsys : PackageSystem) :
    symList.HasValidVariableSymbols pkgsys := by
  simp [symList]

----------------------------------------

/-!
### Validity of Variable Symbols in Abbreviations for Macros (Part 2)
-/

/-- Validity of the variable symbols in a call of the `AND` macro. -/
@[simp]
theorem Term.validVariableSymbols_and
    (ts : List Term) (pkgsys : PackageSystem) :
    (Term.and ts).HasValidVariableSymbols pkgsys ↔
    ∀ t ∈ ts, t.HasValidVariableSymbols pkgsys := by
  fun_induction Term.and ts <;> simp_all

/-- Validity of the variable symbols in a call of the `OR` macro. -/
@[simp]
theorem Term.validVariableSymbols_or
    (ts : List Term) (pkgsys : PackageSystem) :
    (Term.or ts).HasValidVariableSymbols pkgsys ↔
    ∀ t ∈ ts, t.HasValidVariableSymbols pkgsys := by
  fun_induction Term.or ts <;> simp_all

/-- Validity of the variable symbols in a call of the `<=` macro. -/
@[simp]
theorem Term.validVariableSymbols_leq
    (t t' : Term) (pkgsys : PackageSystem) :
    (Term.leq t t').HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys ∧ t'.HasValidVariableSymbols pkgsys := by
  simp [Term.leq, and_comm]

/-- Validity of the variable symbols in a call of the `>=` macro. -/
@[simp]
theorem Term.validVariableSymbols_geq
    (t t' : Term) (pkgsys : PackageSystem) :
    (Term.geq t t').HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys ∧ t'.HasValidVariableSymbols pkgsys := by
  simp [Term.geq]

/-- Validity of the variable symbols in a call of the `CAAR` macro. -/
@[simp]
theorem Term.validVariableSymbols_caar
    (t : Term) (pkgsys : PackageSystem) :
    (Term.caar t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [Term.caar]

/-- Validity of the variable symbols in a call of the `CDAR` macro. -/
@[simp]
theorem Term.validVariableSymbols_cdar
    (t : Term) (pkgsys : PackageSystem) :
    (Term.cdar t).HasValidVariableSymbols pkgsys ↔
    t.HasValidVariableSymbols pkgsys := by
  simp [Term.cdar]

/--
A `LET` has valid variable symbols
if the variables are valid symbols
and the terms bound to them and the body have valid variable symbols.

The converse does not hold,
because the body may not contain some of the variables.
-/
@[simp]
theorem Term.validVariableSymbols_let
    {binds : List (Symbol × Term)} {body : Term} {pkgsys : PackageSystem}
    (hvars : ∀ bind ∈ binds, bind.1.IsValid pkgsys)
    (hbinds : ∀ bind ∈ binds, bind.2.HasValidVariableSymbols pkgsys)
    (hbody : body.HasValidVariableSymbols pkgsys) :
    (Term.let binds body).HasValidVariableSymbols pkgsys := by
  apply Term.validVariableSymbols_subst hbody
  intro v t' h
  rw [Finmap.dlookup_list_toFinmap] at h
  have hmem := List.of_mem_dlookup h
  simp only [List.mem_map] at hmem
  obtain ⟨⟨v', t''⟩, hbind, heq⟩ := hmem
  simp only [Prod.toSigma, Sigma.mk.injEq, heq_eq_eq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨hvars _ hbind, hbinds _ hbind⟩

--------------------------------------------------------------------------------

/-!
## Validity of Variable Symbols in Abbreviations for Formulas
-/

/-- Validity of the variable symbols in a non-equality. -/
@[simp]
theorem Formula.validVariableSymbols_neq
    (lhs rhs : Term) (pkgsys : PackageSystem) :
    (Formula.neq lhs rhs).HasValidVariableSymbols pkgsys ↔
    lhs.HasValidVariableSymbols pkgsys ∧ rhs.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/-- Validity of the variable symbols in a conjunction. -/
@[simp]
theorem Formula.validVariableSymbols_and
    (φ1 φ2 : Formula) (pkgsys : PackageSystem) :
    (Formula.and φ1 φ2).HasValidVariableSymbols pkgsys ↔
    φ1.HasValidVariableSymbols pkgsys ∧ φ2.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/-- Validity of the variable symbols in an implication. -/
@[simp]
theorem Formula.validVariableSymbols_imp
    (φ1 φ2 : Formula) (pkgsys : PackageSystem) :
    (Formula.imp φ1 φ2).HasValidVariableSymbols pkgsys ↔
    φ1.HasValidVariableSymbols pkgsys ∧ φ2.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/--
Validity of the variable symbols in
an implication from a list of formulas.
-/
@[simp]
theorem Formula.validVariableSymbols_impList
    (φs : List Formula) (φ : Formula) (pkgsys : PackageSystem) :
    (Formula.impList φs φ).HasValidVariableSymbols pkgsys ↔
    (∀ ψ ∈ φs, ψ.HasValidVariableSymbols pkgsys) ∧
    φ.HasValidVariableSymbols pkgsys := by
  induction φs with
  | nil => simp [Formula.impList]
  | cons ψ φs ih =>
    simp only [Formula.impList, List.foldr_cons] at ih ⊢
    simp [ih, and_assoc]

/-- Validity of the variable symbols in an equivalence. -/
@[simp]
theorem Formula.validVariableSymbols_iff
    (φ1 φ2 : Formula) (pkgsys : PackageSystem) :
    (Formula.iff φ1 φ2).HasValidVariableSymbols pkgsys ↔
    φ1.HasValidVariableSymbols pkgsys ∧ φ2.HasValidVariableSymbols pkgsys := by
  simp only [Formula.iff, Formula.validVariableSymbols_and,
             Formula.validVariableSymbols_imp]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, h.2, h.1⟩
