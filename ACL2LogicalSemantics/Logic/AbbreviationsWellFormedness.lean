/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Abbreviations
import ACL2LogicalSemantics.Logic.ArityTables

--------------------------------------------------------------------------------

/-!
# Arity Validity in the Abbreviations of the ACL2 Logic

We prove theorems about the validity of the arities in
the abbreviations in `Abbreviations.lean`:
each abbreviation has valid arities in the initial arity table
if its components have valid arities
(and, for most abbreviations, only if they do).

These theorems are simplification rules,
which reduce the validity of the arities in
a term or formula built via the abbreviations
to the validity of the arities in its components,
without expanding the abbreviations into the logic syntax.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Arities in Abbreviations for Terms

The theorems are in the same order as the abbreviations in `Abbreviations.lean`.
-/

----------------------------------------

/-!
### Validity of Arities in Abbreviations for Variables

These theorems hold for every arity table.

We do not prove theorems for the abbreviations for specific variables,
such as `varX`:
since they are defined via `varName`, it suffices to unfold them.
-/

/-- A variable abbreviation always has valid arities. -/
@[simp]
theorem Term.validArities_varName
    (name : String) (namePrf) (arities : ArityTable) :
    (varName name namePrf).HasValidArities arities := by
  simp [varName]

/-- A numbered variable abbreviation always has valid arities. -/
@[simp]
theorem Term.validArities_varNameNum
    (name : String) (num : Nat) (namePrf) (arities : ArityTable) :
    (varNameNum name num namePrf).HasValidArities arities := by
  simp [varNameNum]

----------------------------------------

/-!
### Validity of Arities in Abbreviations for Function Calls

A call of a built-in function has valid arities in the initial arity table
iff its arguments do.
This depends on the arity of the function in the initial arity table,
which is given by the theorem `lookup_initialArityTable` in `ArityTables.lean`.
-/

/-- Validity of the arities in a call of `ACL2-COUNT`. -/
@[simp]
theorem Term.validArities_callAcl2Count (t : Term) :
    (callAcl2Count t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callAcl2Count, Term.HasValidArities]

/-- Validity of the arities in a call of `ACL2-NUMBERP`. -/
@[simp]
theorem Term.validArities_callAcl2Numberp (t : Term) :
    (callAcl2Numberp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callAcl2Numberp, Term.HasValidArities]

/-- Validity of the arities in a call of `ATOM`. -/
@[simp]
theorem Term.validArities_callAtom (t : Term) :
    (callAtom t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callAtom, Term.HasValidArities]

/-- Validity of the arities in a call of `BAD-ATOM`. -/
@[simp]
theorem Term.validArities_callBadAtom (t : Term) :
    (callBadAtom t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callBadAtom, Term.HasValidArities]

/-- Validity of the arities in a call of `BAD-ATOM<=`. -/
@[simp]
theorem Term.validArities_callBadAtomLeq (t1 t2 : Term) :
    (callBadAtomLeq t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callBadAtomLeq, Term.HasValidArities]

/-- Validity of the arities in a call of `BINARY-+`. -/
@[simp]
theorem Term.validArities_callBinaryPlus (t1 t2 : Term) :
    (callBinaryPlus t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callBinaryPlus, Term.HasValidArities]

/-- Validity of the arities in a call of `BINARY-*`. -/
@[simp]
theorem Term.validArities_callBinaryTimes (t1 t2 : Term) :
    (callBinaryTimes t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callBinaryTimes, Term.HasValidArities]

/-- Validity of the arities in a call of `BOOLEANP`. -/
@[simp]
theorem Term.validArities_callBooleanp (t : Term) :
    (callBooleanp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callBooleanp, Term.HasValidArities]

/-- Validity of the arities in a call of `CAR`. -/
@[simp]
theorem Term.validArities_callCar (t : Term) :
    (callCar t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCar, Term.HasValidArities]

/-- Validity of the arities in a call of `CDR`. -/
@[simp]
theorem Term.validArities_callCdr (t : Term) :
    (callCdr t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCdr, Term.HasValidArities]

/-- Validity of the arities in a call of `CHARACTER-LISTP`. -/
@[simp]
theorem Term.validArities_callCharacterListp (t : Term) :
    (callCharacterListp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCharacterListp, Term.HasValidArities]

/-- Validity of the arities in a call of `CHARACTERP`. -/
@[simp]
theorem Term.validArities_callCharacterp (t : Term) :
    (callCharacterp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCharacterp, Term.HasValidArities]

/-- Validity of the arities in a call of `CHAR-CODE`. -/
@[simp]
theorem Term.validArities_callCharCode (t : Term) :
    (callCharCode t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCharCode, Term.HasValidArities]

/-- Validity of the arities in a call of `CODE-CHAR`. -/
@[simp]
theorem Term.validArities_callCodeChar (t : Term) :
    (callCodeChar t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callCodeChar, Term.HasValidArities]

/-- Validity of the arities in a call of `COERCE`. -/
@[simp]
theorem Term.validArities_callCoerce (t1 t2 : Term) :
    (callCoerce t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callCoerce, Term.HasValidArities]

/-- Validity of the arities in a call of `COMPLEX`. -/
@[simp]
theorem Term.validArities_callComplex (t1 t2 : Term) :
    (callComplex t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callComplex, Term.HasValidArities]

/-- Validity of the arities in a call of `COMPLEX-RATIONALP`. -/
@[simp]
theorem Term.validArities_callComplexRationalp (t : Term) :
    (callComplexRationalp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callComplexRationalp, Term.HasValidArities]

/-- Validity of the arities in a call of `CONS`. -/
@[simp]
theorem Term.validArities_callCons (t1 t2 : Term) :
    (callCons t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callCons, Term.HasValidArities]

/-- Validity of the arities in a call of `CONSP`. -/
@[simp]
theorem Term.validArities_callConsp (t : Term) :
    (callConsp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callConsp, Term.HasValidArities]

/-- Validity of the arities in a call of `DENOMINATOR`. -/
@[simp]
theorem Term.validArities_callDenominator (t : Term) :
    (callDenominator t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callDenominator, Term.HasValidArities]

/-- Validity of the arities in a call of `EQUAL`. -/
@[simp]
theorem Term.validArities_callEqual (t1 t2 : Term) :
    (callEqual t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callEqual, Term.HasValidArities]

/-- Validity of the arities in a call of `FIX`. -/
@[simp]
theorem Term.validArities_callFix (t : Term) :
    (callFix t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callFix, Term.HasValidArities]

/-- Validity of the arities in a call of `IF`. -/
@[simp]
theorem Term.validArities_callIf (t1 t2 t3 : Term) :
    (callIf t1 t2 t3).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable ∧
    t3.HasValidArities initialArityTable := by
  simp [callIf, Term.HasValidArities]

/-- Validity of the arities in a call of `IFF`. -/
@[simp]
theorem Term.validArities_callIff (t1 t2 : Term) :
    (callIff t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callIff, Term.HasValidArities]

/-- Validity of the arities in a call of `IMAGPART`. -/
@[simp]
theorem Term.validArities_callImagpart (t : Term) :
    (callImagpart t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callImagpart, Term.HasValidArities]

/-- Validity of the arities in a call of `IMPLIES`. -/
@[simp]
theorem Term.validArities_callImplies (t1 t2 : Term) :
    (callImplies t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callImplies, Term.HasValidArities]

/-- Validity of the arities in a call of `INTEGER-ABS`. -/
@[simp]
theorem Term.validArities_callIntegerAbs (t : Term) :
    (callIntegerAbs t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callIntegerAbs, Term.HasValidArities]

/-- Validity of the arities in a call of `INTEGERP`. -/
@[simp]
theorem Term.validArities_callIntegerp (t : Term) :
    (callIntegerp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callIntegerp, Term.HasValidArities]

/-- Validity of the arities in a call of `INTERN-IN-PACKAGE-OF-SYMBOL`. -/
@[simp]
theorem Term.validArities_callInternInPackageOfSymbol (t1 t2 : Term) :
    (callInternInPackageOfSymbol t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callInternInPackageOfSymbol, Term.HasValidArities]

/-- Validity of the arities in a call of `LEN`. -/
@[simp]
theorem Term.validArities_callLen (t : Term) :
    (callLen t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callLen, Term.HasValidArities]

/-- Validity of the arities in a call of `LENGTH`. -/
@[simp]
theorem Term.validArities_callLength (t : Term) :
    (callLength t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callLength, Term.HasValidArities]

/-- Validity of the arities in a call of `<`. -/
@[simp]
theorem Term.validArities_callLessThan (t1 t2 : Term) :
    (callLessThan t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callLessThan, Term.HasValidArities]

/-- Validity of the arities in a call of `MAKE-CHARACTER-LIST`. -/
@[simp]
theorem Term.validArities_callMakeCharacterList (t : Term) :
    (callMakeCharacterList t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callMakeCharacterList, Term.HasValidArities]

/-- Validity of the arities in a call of `MEMBER-EQUAL`. -/
@[simp]
theorem Term.validArities_callMemberEqual (t1 t2 : Term) :
    (callMemberEqual t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callMemberEqual, Term.HasValidArities]

/-- Validity of the arities in a call of `MEMBER-SYMBOL-NAME`. -/
@[simp]
theorem Term.validArities_callMemberSymbolName (t1 t2 : Term) :
    (callMemberSymbolName t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callMemberSymbolName, Term.HasValidArities]

/-- Validity of the arities in a call of `NATP`. -/
@[simp]
theorem Term.validArities_callNatp (t : Term) :
    (callNatp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callNatp, Term.HasValidArities]

/-- Validity of the arities in a call of `NO-DUPLICATESP-EQUAL`. -/
@[simp]
theorem Term.validArities_callNoDuplicatespEqual (t : Term) :
    (callNoDuplicatespEqual t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callNoDuplicatespEqual, Term.HasValidArities]

/-- Validity of the arities in a call of `NOT`. -/
@[simp]
theorem Term.validArities_callNot (t : Term) :
    (callNot t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callNot, Term.HasValidArities]

/-- Validity of the arities in a call of `NUMERATOR`. -/
@[simp]
theorem Term.validArities_callNumerator (t : Term) :
    (callNumerator t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callNumerator, Term.HasValidArities]

/-- Validity of the arities in a call of `O-FINP`. -/
@[simp]
theorem Term.validArities_callOFinp (t : Term) :
    (callOFinp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callOFinp, Term.HasValidArities]

/-- Validity of the arities in a call of `O-FIRST-COEFF`. -/
@[simp]
theorem Term.validArities_callOFirstCoeff (t : Term) :
    (callOFirstCoeff t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callOFirstCoeff, Term.HasValidArities]

/-- Validity of the arities in a call of `O-FIRST-EXPT`. -/
@[simp]
theorem Term.validArities_callOFirstExpt (t : Term) :
    (callOFirstExpt t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callOFirstExpt, Term.HasValidArities]

/-- Validity of the arities in a call of `O<`. -/
@[simp]
theorem Term.validArities_callOLessThan (t1 t2 : Term) :
    (callOLessThan t1 t2).HasValidArities initialArityTable ↔
    t1.HasValidArities initialArityTable ∧
    t2.HasValidArities initialArityTable := by
  simp [callOLessThan, Term.HasValidArities]

/-- Validity of the arities in a call of `O-P`. -/
@[simp]
theorem Term.validArities_callOP (t : Term) :
    (callOP t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callOP, Term.HasValidArities]

/-- Validity of the arities in a call of `O-RST`. -/
@[simp]
theorem Term.validArities_callORst (t : Term) :
    (callORst t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callORst, Term.HasValidArities]

/-- Validity of the arities in a call of `PKG-IMPORTS`. -/
@[simp]
theorem Term.validArities_callPkgImports (t : Term) :
    (callPkgImports t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callPkgImports, Term.HasValidArities]

/-- Validity of the arities in a call of `PKG-WITNESS`. -/
@[simp]
theorem Term.validArities_callPkgWitness (t : Term) :
    (callPkgWitness t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callPkgWitness, Term.HasValidArities]

/-- Validity of the arities in a call of `POSP`. -/
@[simp]
theorem Term.validArities_callPosp (t : Term) :
    (callPosp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callPosp, Term.HasValidArities]

/-- Validity of the arities in a call of `RATIONALP`. -/
@[simp]
theorem Term.validArities_callRationalp (t : Term) :
    (callRationalp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callRationalp, Term.HasValidArities]

/-- Validity of the arities in a call of `REALPART`. -/
@[simp]
theorem Term.validArities_callRealpart (t : Term) :
    (callRealpart t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callRealpart, Term.HasValidArities]

/-- Validity of the arities in a call of `STRINGP`. -/
@[simp]
theorem Term.validArities_callStringp (t : Term) :
    (callStringp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callStringp, Term.HasValidArities]

/-- Validity of the arities in a call of `SYMBOL-LISTP`. -/
@[simp]
theorem Term.validArities_callSymbolListp (t : Term) :
    (callSymbolListp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callSymbolListp, Term.HasValidArities]

/-- Validity of the arities in a call of `SYMBOL-NAME`. -/
@[simp]
theorem Term.validArities_callSymbolName (t : Term) :
    (callSymbolName t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callSymbolName, Term.HasValidArities]

/-- Validity of the arities in a call of `SYMBOLP`. -/
@[simp]
theorem Term.validArities_callSymbolp (t : Term) :
    (callSymbolp t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callSymbolp, Term.HasValidArities]

/-- Validity of the arities in a call of `SYMBOL-PACKAGE-NAME`. -/
@[simp]
theorem Term.validArities_callSymbolPackageName (t : Term) :
    (callSymbolPackageName t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callSymbolPackageName, Term.HasValidArities]

/-- Validity of the arities in a call of `UNARY--`. -/
@[simp]
theorem Term.validArities_callUnaryMinus (t : Term) :
    (callUnaryMinus t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callUnaryMinus, Term.HasValidArities]

/--
Validity of the arities in a call of `UNARY- /`.
(The extra space is to avoid closing the doc comment prematurely.)
-/
@[simp]
theorem Term.validArities_callUnarySlash (t : Term) :
    (callUnarySlash t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [callUnarySlash, Term.HasValidArities]

----------------------------------------

/-!
### Validity of Arities in Abbreviations for Macros (Part 1)
-/

/-- Validity of the arities in a call of the `LIST` macro. -/
@[simp]
theorem Term.validArities_list (ts : List Term) :
    (Term.list ts).HasValidArities initialArityTable ↔
    ∀ t ∈ ts, t.HasValidArities initialArityTable := by
  fun_induction Term.list ts <;> simp_all

/-- Validity of the arities in a call of the `+` macro on a list of terms. -/
@[simp]
theorem Term.validArities_add (ts : List Term) :
    (Term.add ts).HasValidArities initialArityTable ↔
    ∀ t ∈ ts, t.HasValidArities initialArityTable := by
  fun_induction Term.add ts <;> simp_all

/-- Validity of the arities in a call of the `*` macro on a list of terms. -/
@[simp]
theorem Term.validArities_mul (ts : List Term) :
    (Term.mul ts).HasValidArities initialArityTable ↔
    ∀ t ∈ ts, t.HasValidArities initialArityTable := by
  fun_induction Term.mul ts <;> simp_all

/-- Validity of the arities in a call of the `-` macro on a term. -/
@[simp]
theorem Term.validArities_neg (t : Term) :
    (Term.neg t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [Term.neg]

/-- Validity of the arities in a call of the `-` macro on two terms. -/
@[simp]
theorem Term.validArities_sub (t t' : Term) :
    (Term.sub t t').HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable ∧
    t'.HasValidArities initialArityTable := by
  simp [Term.sub]

/-- Validity of the arities in a call of the `/` macro on a term. -/
@[simp]
theorem Term.validArities_inv (t : Term) :
    (Term.inv t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [Term.inv]

/-- Validity of the arities in a call of the `/` macro on two terms. -/
@[simp]
theorem Term.validArities_div (t t' : Term) :
    (Term.div t t').HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable ∧
    t'.HasValidArities initialArityTable := by
  simp [Term.div]

----------------------------------------

/-!
### Validity of Arities in Abbreviations for Quoted Constants

The quoted constants have valid arities in the initial arity table.
-/

/-- A quoted natural number has valid arities. -/
@[simp]
theorem Term.validArities_nat (n : Nat) :
    (Term.nat n).HasValidArities initialArityTable := by
  fun_induction Term.nat n <;> simp_all

/-- A quoted integer has valid arities. -/
@[simp]
theorem Term.validArities_int (i : Int) :
    (Term.int i).HasValidArities initialArityTable := by
  unfold Term.int
  split <;> simp

/-- A quoted rational number has valid arities. -/
@[simp]
theorem Term.validArities_rat (r : Rat) :
    (Term.rat r).HasValidArities initialArityTable := by
  unfold Term.rat
  split <;> simp

/-- A quoted complex number has valid arities. -/
@[simp]
theorem Term.validArities_complex (re im : Rat) :
    (Term.complex re im).HasValidArities initialArityTable := by
  unfold Term.complex
  split <;> simp

/-- A quoted character given by its code has valid arities. -/
@[simp]
theorem Term.validArities_char (code : UInt8) :
    (Term.char code).HasValidArities initialArityTable := by
  simp [Term.char]

/-- A quoted ASCII character has valid arities. -/
@[simp]
theorem Term.validArities_charAscii (char : Char) (prf) :
    (Term.charAscii char prf).HasValidArities initialArityTable := by
  simp [Term.charAscii]

/-- A quoted string given by a list of character codes has valid arities. -/
@[simp]
theorem Term.validArities_string (codes : List UInt8) :
    (Term.string codes).HasValidArities initialArityTable := by
  simp [Term.string]

/-- A quoted ASCII string has valid arities. -/
@[simp]
theorem Term.validArities_stringAscii (str : String) (prf) :
    (Term.stringAscii str prf).HasValidArities initialArityTable := by
  simp [Term.stringAscii]

/-- A quoted symbol has valid arities. -/
@[simp]
theorem Term.validArities_symbol (sym : Symbol) :
    (Term.symbol sym).HasValidArities initialArityTable := by
  simp [Term.symbol]

/-- The symbol `T` has valid arities. -/
@[simp]
theorem Term.validArities_symT :
    symT.HasValidArities initialArityTable := by
  simp [symT]

/-- The symbol `NIL` has valid arities. -/
@[simp]
theorem Term.validArities_symNil :
    symNil.HasValidArities initialArityTable := by
  simp [symNil]

/-- The symbol `STRING` has valid arities. -/
@[simp]
theorem Term.validArities_symString :
    symString.HasValidArities initialArityTable := by
  simp [symString]

/-- The symbol `LIST` has valid arities. -/
@[simp]
theorem Term.validArities_symList :
    symList.HasValidArities initialArityTable := by
  simp [symList]

----------------------------------------

/-!
### Validity of Arities in Abbreviations for Macros (Part 2)
-/

/-- Validity of the arities in a call of the `AND` macro. -/
@[simp]
theorem Term.validArities_and (ts : List Term) :
    (Term.and ts).HasValidArities initialArityTable ↔
    ∀ t ∈ ts, t.HasValidArities initialArityTable := by
  fun_induction Term.and ts <;> simp_all

/-- Validity of the arities in a call of the `OR` macro. -/
@[simp]
theorem Term.validArities_or (ts : List Term) :
    (Term.or ts).HasValidArities initialArityTable ↔
    ∀ t ∈ ts, t.HasValidArities initialArityTable := by
  fun_induction Term.or ts <;> simp_all

/-- Validity of the arities in a call of the `<=` macro. -/
@[simp]
theorem Term.validArities_leq (t t' : Term) :
    (Term.leq t t').HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable ∧
    t'.HasValidArities initialArityTable := by
  simp [Term.leq, and_comm]

/-- Validity of the arities in a call of the `>=` macro. -/
@[simp]
theorem Term.validArities_geq (t t' : Term) :
    (Term.geq t t').HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable ∧
    t'.HasValidArities initialArityTable := by
  simp [Term.geq]

/-- Validity of the arities in a call of the `CAAR` macro. -/
@[simp]
theorem Term.validArities_caar (t : Term) :
    (Term.caar t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [Term.caar]

/-- Validity of the arities in a call of the `CDAR` macro. -/
@[simp]
theorem Term.validArities_cdar (t : Term) :
    (Term.cdar t).HasValidArities initialArityTable ↔
    t.HasValidArities initialArityTable := by
  simp [Term.cdar]

/--
A `LET` has valid arities
if the terms bound to the variables and the body have valid arities.

This theorem holds for every arity table.
The converse does not hold,
because the body may not contain some of the variables.
-/
@[simp]
theorem Term.validArities_let
    {binds : List (Symbol × Term)} {body : Term} {arities : ArityTable}
    (hbinds : ∀ bind ∈ binds, bind.2.HasValidArities arities)
    (hbody : body.HasValidArities arities) :
    (Term.let binds body).HasValidArities arities := by
  apply Term.validArities_subst hbody
  intro v t' h
  rw [Finmap.dlookup_list_toFinmap] at h
  have hmem := List.of_mem_dlookup h
  simp only [List.mem_map] at hmem
  obtain ⟨⟨v', t''⟩, hbind, heq⟩ := hmem
  simp only [Prod.toSigma, Sigma.mk.injEq, heq_eq_eq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact hbinds _ hbind

--------------------------------------------------------------------------------

/-!
## Validity of Arities in Abbreviations for Formulas

These theorems hold for every arity table.
-/

/-- Validity of the arities in a non-equality. -/
@[simp]
theorem Formula.validArities_neq (lhs rhs : Term) (arities : ArityTable) :
    (Formula.neq lhs rhs).HasValidArities arities ↔
    lhs.HasValidArities arities ∧ rhs.HasValidArities arities :=
  Iff.rfl

/-- Validity of the arities in a conjunction. -/
@[simp]
theorem Formula.validArities_and (φ1 φ2 : Formula) (arities : ArityTable) :
    (Formula.and φ1 φ2).HasValidArities arities ↔
    φ1.HasValidArities arities ∧ φ2.HasValidArities arities :=
  Iff.rfl

/-- Validity of the arities in an implication. -/
@[simp]
theorem Formula.validArities_imp (φ1 φ2 : Formula) (arities : ArityTable) :
    (Formula.imp φ1 φ2).HasValidArities arities ↔
    φ1.HasValidArities arities ∧ φ2.HasValidArities arities :=
  Iff.rfl

/-- Validity of the arities in an implication from a list of formulas. -/
@[simp]
theorem Formula.validArities_impList
  (φs : List Formula) (φ : Formula) (arities : ArityTable)
  : (Formula.impList φs φ).HasValidArities arities ↔
    (∀ ψ ∈ φs, ψ.HasValidArities arities) ∧ φ.HasValidArities arities := by
  induction φs with
  | nil => simp [Formula.impList]
  | cons ψ φs ih =>
    simp only [Formula.impList, List.foldr_cons] at ih ⊢
    simp [ih, and_assoc]

/-- Validity of the arities in an equivalence. -/
@[simp]
theorem Formula.validArities_iff (φ1 φ2 : Formula) (arities : ArityTable) :
    (Formula.iff φ1 φ2).HasValidArities arities ↔
    φ1.HasValidArities arities ∧ φ2.HasValidArities arities := by
  simp only [Formula.iff, Formula.validArities_and, Formula.validArities_imp]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, h.2, h.1⟩
