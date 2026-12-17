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
# Well-Formedness of the Abbreviations of the ACL2 Logic

We prove theorems about the well-formedness of
the abbreviations in `Abbreviations.lean`:
each abbreviation is well-formed in the initial signature
if its components are well-formed
(and, for most abbreviations, only if they are).

These theorems are simplification rules,
which reduce the well-formedness of
a term or formula built via the abbreviations
to the well-formedness of its components,
without expanding the abbreviations into the logic syntax.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Well-Formedness of Abbreviations for Terms

The theorems are in the same order as the abbreviations in `Abbreviations.lean`.
-/

----------------------------------------

/-!
### Well-Formedness of Abbreviations for Variables

These theorems hold for every signature.

We do not prove theorems for the abbreviations for specific variables,
such as `varX`:
since they are defined via `varName`, it suffices to unfold them.
-/

/-- A variable abbreviation is well-formed. -/
@[simp]
theorem Term.wellFormed_varName (name : String) (namePrf) (sig : Sig) :
    (varName name namePrf).WellFormed sig := by
  simp [varName]

/-- A numbered variable abbreviation is well-formed. -/
@[simp]
theorem Term.wellFormed_varNameNum (name : String) (num : Nat) (namePrf)
    (sig : Sig) : (varNameNum name num namePrf).WellFormed sig := by
  simp [varNameNum]

----------------------------------------

/-!
### Well-Formedness of Abbreviations for Function Calls

A call of a built-in function is well-formed in the initial signature
iff its arguments are.
This depends on the arity of the function in the initial signature,
which is given by the theorem `lookup_initSig` in `Signatures.lean`.
-/

/-- Well-formedness of a call of `ACL2-COUNT`. -/
@[simp]
theorem Term.wellFormed_callAcl2Count (t : Term) :
    (callAcl2Count t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callAcl2Count, Term.WellFormed]

/-- Well-formedness of a call of `ACL2-NUMBERP`. -/
@[simp]
theorem Term.wellFormed_callAcl2Numberp (t : Term) :
    (callAcl2Numberp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callAcl2Numberp, Term.WellFormed]

/-- Well-formedness of a call of `ATOM`. -/
@[simp]
theorem Term.wellFormed_callAtom (t : Term) :
    (callAtom t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callAtom, Term.WellFormed]

/-- Well-formedness of a call of `BAD-ATOM`. -/
@[simp]
theorem Term.wellFormed_callBadAtom (t : Term) :
    (callBadAtom t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callBadAtom, Term.WellFormed]

/-- Well-formedness of a call of `BAD-ATOM<=`. -/
@[simp]
theorem Term.wellFormed_callBadAtomLeq (t1 t2 : Term) :
    (callBadAtomLeq t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callBadAtomLeq, Term.WellFormed]

/-- Well-formedness of a call of `BINARY-+`. -/
@[simp]
theorem Term.wellFormed_callBinaryPlus (t1 t2 : Term) :
    (callBinaryPlus t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callBinaryPlus, Term.WellFormed]

/-- Well-formedness of a call of `BINARY-*`. -/
@[simp]
theorem Term.wellFormed_callBinaryTimes (t1 t2 : Term) :
    (callBinaryTimes t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callBinaryTimes, Term.WellFormed]

/-- Well-formedness of a call of `BOOLEANP`. -/
@[simp]
theorem Term.wellFormed_callBooleanp (t : Term) :
    (callBooleanp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callBooleanp, Term.WellFormed]

/-- Well-formedness of a call of `CAR`. -/
@[simp]
theorem Term.wellFormed_callCar (t : Term) :
    (callCar t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCar, Term.WellFormed]

/-- Well-formedness of a call of `CDR`. -/
@[simp]
theorem Term.wellFormed_callCdr (t : Term) :
    (callCdr t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCdr, Term.WellFormed]

/-- Well-formedness of a call of `CHARACTER-LISTP`. -/
@[simp]
theorem Term.wellFormed_callCharacterListp (t : Term) :
    (callCharacterListp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCharacterListp, Term.WellFormed]

/-- Well-formedness of a call of `CHARACTERP`. -/
@[simp]
theorem Term.wellFormed_callCharacterp (t : Term) :
    (callCharacterp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCharacterp, Term.WellFormed]

/-- Well-formedness of a call of `CHAR-CODE`. -/
@[simp]
theorem Term.wellFormed_callCharCode (t : Term) :
    (callCharCode t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCharCode, Term.WellFormed]

/-- Well-formedness of a call of `CODE-CHAR`. -/
@[simp]
theorem Term.wellFormed_callCodeChar (t : Term) :
    (callCodeChar t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callCodeChar, Term.WellFormed]

/-- Well-formedness of a call of `COERCE`. -/
@[simp]
theorem Term.wellFormed_callCoerce (t1 t2 : Term) :
    (callCoerce t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callCoerce, Term.WellFormed]

/-- Well-formedness of a call of `COMPLEX`. -/
@[simp]
theorem Term.wellFormed_callComplex (t1 t2 : Term) :
    (callComplex t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callComplex, Term.WellFormed]

/-- Well-formedness of a call of `COMPLEX-RATIONALP`. -/
@[simp]
theorem Term.wellFormed_callComplexRationalp (t : Term) :
    (callComplexRationalp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callComplexRationalp, Term.WellFormed]

/-- Well-formedness of a call of `CONS`. -/
@[simp]
theorem Term.wellFormed_callCons (t1 t2 : Term) :
    (callCons t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callCons, Term.WellFormed]

/-- Well-formedness of a call of `CONSP`. -/
@[simp]
theorem Term.wellFormed_callConsp (t : Term) :
    (callConsp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callConsp, Term.WellFormed]

/-- Well-formedness of a call of `DENOMINATOR`. -/
@[simp]
theorem Term.wellFormed_callDenominator (t : Term) :
    (callDenominator t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callDenominator, Term.WellFormed]

/-- Well-formedness of a call of `EQUAL`. -/
@[simp]
theorem Term.wellFormed_callEqual (t1 t2 : Term) :
    (callEqual t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callEqual, Term.WellFormed]

/-- Well-formedness of a call of `FIX`. -/
@[simp]
theorem Term.wellFormed_callFix (t : Term) :
    (callFix t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callFix, Term.WellFormed]

/-- Well-formedness of a call of `IF`. -/
@[simp]
theorem Term.wellFormed_callIf (t1 t2 t3 : Term) :
    (callIf t1 t2 t3).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig ∧ t3.WellFormed initSig := by
  simp [callIf, Term.WellFormed]

/-- Well-formedness of a call of `IFF`. -/
@[simp]
theorem Term.wellFormed_callIff (t1 t2 : Term) :
    (callIff t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callIff, Term.WellFormed]

/-- Well-formedness of a call of `IMAGPART`. -/
@[simp]
theorem Term.wellFormed_callImagpart (t : Term) :
    (callImagpart t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callImagpart, Term.WellFormed]

/-- Well-formedness of a call of `IMPLIES`. -/
@[simp]
theorem Term.wellFormed_callImplies (t1 t2 : Term) :
    (callImplies t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callImplies, Term.WellFormed]

/-- Well-formedness of a call of `INTEGER-ABS`. -/
@[simp]
theorem Term.wellFormed_callIntegerAbs (t : Term) :
    (callIntegerAbs t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callIntegerAbs, Term.WellFormed]

/-- Well-formedness of a call of `INTEGERP`. -/
@[simp]
theorem Term.wellFormed_callIntegerp (t : Term) :
    (callIntegerp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callIntegerp, Term.WellFormed]

/-- Well-formedness of a call of `INTERN-IN-PACKAGE-OF-SYMBOL`. -/
@[simp]
theorem Term.wellFormed_callInternInPackageOfSymbol (t1 t2 : Term) :
    (callInternInPackageOfSymbol t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callInternInPackageOfSymbol, Term.WellFormed]

/-- Well-formedness of a call of `LEN`. -/
@[simp]
theorem Term.wellFormed_callLen (t : Term) :
    (callLen t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callLen, Term.WellFormed]

/-- Well-formedness of a call of `LENGTH`. -/
@[simp]
theorem Term.wellFormed_callLength (t : Term) :
    (callLength t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callLength, Term.WellFormed]

/-- Well-formedness of a call of `<`. -/
@[simp]
theorem Term.wellFormed_callLessThan (t1 t2 : Term) :
    (callLessThan t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callLessThan, Term.WellFormed]

/-- Well-formedness of a call of `MAKE-CHARACTER-LIST`. -/
@[simp]
theorem Term.wellFormed_callMakeCharacterList (t : Term) :
    (callMakeCharacterList t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callMakeCharacterList, Term.WellFormed]

/-- Well-formedness of a call of `MEMBER-EQUAL`. -/
@[simp]
theorem Term.wellFormed_callMemberEqual (t1 t2 : Term) :
    (callMemberEqual t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callMemberEqual, Term.WellFormed]

/-- Well-formedness of a call of `MEMBER-SYMBOL-NAME`. -/
@[simp]
theorem Term.wellFormed_callMemberSymbolName (t1 t2 : Term) :
    (callMemberSymbolName t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callMemberSymbolName, Term.WellFormed]

/-- Well-formedness of a call of `NATP`. -/
@[simp]
theorem Term.wellFormed_callNatp (t : Term) :
    (callNatp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callNatp, Term.WellFormed]

/-- Well-formedness of a call of `NO-DUPLICATESP-EQUAL`. -/
@[simp]
theorem Term.wellFormed_callNoDuplicatespEqual (t : Term) :
    (callNoDuplicatespEqual t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callNoDuplicatespEqual, Term.WellFormed]

/-- Well-formedness of a call of `NOT`. -/
@[simp]
theorem Term.wellFormed_callNot (t : Term) :
    (callNot t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callNot, Term.WellFormed]

/-- Well-formedness of a call of `NUMERATOR`. -/
@[simp]
theorem Term.wellFormed_callNumerator (t : Term) :
    (callNumerator t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callNumerator, Term.WellFormed]

/-- Well-formedness of a call of `O-FINP`. -/
@[simp]
theorem Term.wellFormed_callOFinp (t : Term) :
    (callOFinp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callOFinp, Term.WellFormed]

/-- Well-formedness of a call of `O-FIRST-COEFF`. -/
@[simp]
theorem Term.wellFormed_callOFirstCoeff (t : Term) :
    (callOFirstCoeff t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callOFirstCoeff, Term.WellFormed]

/-- Well-formedness of a call of `O-FIRST-EXPT`. -/
@[simp]
theorem Term.wellFormed_callOFirstExpt (t : Term) :
    (callOFirstExpt t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callOFirstExpt, Term.WellFormed]

/-- Well-formedness of a call of `O<`. -/
@[simp]
theorem Term.wellFormed_callOLessThan (t1 t2 : Term) :
    (callOLessThan t1 t2).WellFormed initSig ↔
    t1.WellFormed initSig ∧ t2.WellFormed initSig := by
  simp [callOLessThan, Term.WellFormed]

/-- Well-formedness of a call of `O-P`. -/
@[simp]
theorem Term.wellFormed_callOP (t : Term) :
    (callOP t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callOP, Term.WellFormed]

/-- Well-formedness of a call of `O-RST`. -/
@[simp]
theorem Term.wellFormed_callORst (t : Term) :
    (callORst t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callORst, Term.WellFormed]

/-- Well-formedness of a call of `PKG-IMPORTS`. -/
@[simp]
theorem Term.wellFormed_callPkgImports (t : Term) :
    (callPkgImports t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callPkgImports, Term.WellFormed]

/-- Well-formedness of a call of `PKG-WITNESS`. -/
@[simp]
theorem Term.wellFormed_callPkgWitness (t : Term) :
    (callPkgWitness t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callPkgWitness, Term.WellFormed]

/-- Well-formedness of a call of `POSP`. -/
@[simp]
theorem Term.wellFormed_callPosp (t : Term) :
    (callPosp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callPosp, Term.WellFormed]

/-- Well-formedness of a call of `RATIONALP`. -/
@[simp]
theorem Term.wellFormed_callRationalp (t : Term) :
    (callRationalp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callRationalp, Term.WellFormed]

/-- Well-formedness of a call of `REALPART`. -/
@[simp]
theorem Term.wellFormed_callRealpart (t : Term) :
    (callRealpart t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callRealpart, Term.WellFormed]

/-- Well-formedness of a call of `STRINGP`. -/
@[simp]
theorem Term.wellFormed_callStringp (t : Term) :
    (callStringp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callStringp, Term.WellFormed]

/-- Well-formedness of a call of `SYMBOL-LISTP`. -/
@[simp]
theorem Term.wellFormed_callSymbolListp (t : Term) :
    (callSymbolListp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callSymbolListp, Term.WellFormed]

/-- Well-formedness of a call of `SYMBOL-NAME`. -/
@[simp]
theorem Term.wellFormed_callSymbolName (t : Term) :
    (callSymbolName t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callSymbolName, Term.WellFormed]

/-- Well-formedness of a call of `SYMBOLP`. -/
@[simp]
theorem Term.wellFormed_callSymbolp (t : Term) :
    (callSymbolp t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callSymbolp, Term.WellFormed]

/-- Well-formedness of a call of `SYMBOL-PACKAGE-NAME`. -/
@[simp]
theorem Term.wellFormed_callSymbolPackageName (t : Term) :
    (callSymbolPackageName t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callSymbolPackageName, Term.WellFormed]

/-- Well-formedness of a call of `UNARY--`. -/
@[simp]
theorem Term.wellFormed_callUnaryMinus (t : Term) :
    (callUnaryMinus t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callUnaryMinus, Term.WellFormed]

/--
Well-formedness of a call of `UNARY- /`.
(The extra space is to avoid closing the doc comment prematurely.)
-/
@[simp]
theorem Term.wellFormed_callUnarySlash (t : Term) :
    (callUnarySlash t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [callUnarySlash, Term.WellFormed]

----------------------------------------

/-!
### Well-Formedness of Abbreviations for Macros (Part 1)
-/

/-- Well-formedness of a call of the `LIST` macro. -/
@[simp]
theorem Term.wellFormed_list (ts : List Term) :
    (Term.list ts).WellFormed initSig ↔ ∀ t ∈ ts, t.WellFormed initSig := by
  fun_induction Term.list ts <;> simp_all

/-- Well-formedness of a call of the `+` macro on a list of terms. -/
@[simp]
theorem Term.wellFormed_add (ts : List Term) :
    (Term.add ts).WellFormed initSig ↔ ∀ t ∈ ts, t.WellFormed initSig := by
  fun_induction Term.add ts <;> simp_all

/-- Well-formedness of a call of the `*` macro on a list of terms. -/
@[simp]
theorem Term.wellFormed_mul (ts : List Term) :
    (Term.mul ts).WellFormed initSig ↔ ∀ t ∈ ts, t.WellFormed initSig := by
  fun_induction Term.mul ts <;> simp_all

/-- Well-formedness of a call of the `-` macro on a term. -/
@[simp]
theorem Term.wellFormed_neg (t : Term) :
    (Term.neg t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [Term.neg]

/-- Well-formedness of a call of the `-` macro on two terms. -/
@[simp]
theorem Term.wellFormed_sub (t t' : Term) :
    (Term.sub t t').WellFormed initSig ↔
    t.WellFormed initSig ∧ t'.WellFormed initSig := by
  simp [Term.sub]

/-- Well-formedness of a call of the `/` macro on a term. -/
@[simp]
theorem Term.wellFormed_inv (t : Term) :
    (Term.inv t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [Term.inv]

/-- Well-formedness of a call of the `/` macro on two terms. -/
@[simp]
theorem Term.wellFormed_div (t t' : Term) :
    (Term.div t t').WellFormed initSig ↔
    t.WellFormed initSig ∧ t'.WellFormed initSig := by
  simp [Term.div]

----------------------------------------

/-!
### Well-Formedness of Abbreviations for Quoted Constants

The quoted constants are well-formed in the initial signature.
-/

/-- A quoted natural number is well-formed. -/
@[simp]
theorem Term.wellFormed_nat (n : Nat) : (Term.nat n).WellFormed initSig := by
  fun_induction Term.nat n <;> simp_all

/-- A quoted integer is well-formed. -/
@[simp]
theorem Term.wellFormed_int (i : Int) : (Term.int i).WellFormed initSig := by
  unfold Term.int
  split <;> simp

/-- A quoted rational number is well-formed. -/
@[simp]
theorem Term.wellFormed_rat (r : Rat) : (Term.rat r).WellFormed initSig := by
  unfold Term.rat
  split <;> simp

/-- A quoted complex number is well-formed. -/
@[simp]
theorem Term.wellFormed_complex (re im : Rat) :
    (Term.complex re im).WellFormed initSig := by
  unfold Term.complex
  split <;> simp

/-- A quoted character given by its code is well-formed. -/
@[simp]
theorem Term.wellFormed_char (code : UInt8) :
    (Term.char code).WellFormed initSig := by
  simp [Term.char]

/-- A quoted ASCII character is well-formed. -/
@[simp]
theorem Term.wellFormed_charAscii (char : Char) (prf) :
    (Term.charAscii char prf).WellFormed initSig := by
  simp [Term.charAscii]

/-- A quoted string given by a list of character codes is well-formed. -/
@[simp]
theorem Term.wellFormed_string (codes : List UInt8) :
    (Term.string codes).WellFormed initSig := by
  simp [Term.string]

/-- A quoted ASCII string is well-formed. -/
@[simp]
theorem Term.wellFormed_stringAscii (str : String) (prf) :
    (Term.stringAscii str prf).WellFormed initSig := by
  simp [Term.stringAscii]

/-- A quoted symbol is well-formed. -/
@[simp]
theorem Term.wellFormed_symbol (sym : Symbol) :
    (Term.symbol sym).WellFormed initSig := by
  simp [Term.symbol]

/-- The symbol `T` is well-formed. -/
@[simp]
theorem Term.wellFormed_symT : symT.WellFormed initSig := by
  simp [symT]

/-- The symbol `NIL` is well-formed. -/
@[simp]
theorem Term.wellFormed_symNil : symNil.WellFormed initSig := by
  simp [symNil]

/-- The symbol `STRING` is well-formed. -/
@[simp]
theorem Term.wellFormed_symString : symString.WellFormed initSig := by
  simp [symString]

/-- The symbol `LIST` is well-formed. -/
@[simp]
theorem Term.wellFormed_symList : symList.WellFormed initSig := by
  simp [symList]

----------------------------------------

/-!
### Well-Formedness of Abbreviations for Macros (Part 2)
-/

/-- Well-formedness of a call of the `AND` macro. -/
@[simp]
theorem Term.wellFormed_and (ts : List Term) :
    (Term.and ts).WellFormed initSig ↔ ∀ t ∈ ts, t.WellFormed initSig := by
  fun_induction Term.and ts <;> simp_all

/-- Well-formedness of a call of the `OR` macro. -/
@[simp]
theorem Term.wellFormed_or (ts : List Term) :
    (Term.or ts).WellFormed initSig ↔ ∀ t ∈ ts, t.WellFormed initSig := by
  fun_induction Term.or ts <;> simp_all

/-- Well-formedness of a call of the `<=` macro. -/
@[simp]
theorem Term.wellFormed_leq (t t' : Term) :
    (Term.leq t t').WellFormed initSig ↔
    t.WellFormed initSig ∧ t'.WellFormed initSig := by
  simp [Term.leq, and_comm]

/-- Well-formedness of a call of the `>=` macro. -/
@[simp]
theorem Term.wellFormed_geq (t t' : Term) :
    (Term.geq t t').WellFormed initSig ↔
    t.WellFormed initSig ∧ t'.WellFormed initSig := by
  simp [Term.geq]

/-- Well-formedness of a call of the `CAAR` macro. -/
@[simp]
theorem Term.wellFormed_caar (t : Term) :
    (Term.caar t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [Term.caar]

/-- Well-formedness of a call of the `CDAR` macro. -/
@[simp]
theorem Term.wellFormed_cdar (t : Term) :
    (Term.cdar t).WellFormed initSig ↔ t.WellFormed initSig := by
  simp [Term.cdar]

/--
A `LET` is well-formed
if the terms bound to the variables and the body are well-formed.

This theorem holds for every signature.
The converse does not hold,
because the body may not contain some of the variables.
-/
@[simp]
theorem Term.wellFormed_let {binds : List (Symbol × Term)}
                            {body : Term}
                            {sig : Sig}
                            (hbinds : ∀ bind ∈ binds, bind.2.WellFormed sig)
                            (hbody : body.WellFormed sig)
                            : (Term.let binds body).WellFormed sig := by
  apply hbody.subst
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
## Well-Formedness of Abbreviations for Formulas

These theorems hold for every signature.
-/

/-- Well-formedness of a non-equality. -/
@[simp]
theorem Formula.wellFormed_neq (lhs rhs : Term) (sig : Sig) :
    (Formula.neq lhs rhs).WellFormed sig ↔
    lhs.WellFormed sig ∧ rhs.WellFormed sig :=
  Iff.rfl

/-- Well-formedness of a conjunction. -/
@[simp]
theorem Formula.wellFormed_and (φ1 φ2 : Formula) (sig : Sig) :
    (Formula.and φ1 φ2).WellFormed sig ↔
    φ1.WellFormed sig ∧ φ2.WellFormed sig :=
  Iff.rfl

/-- Well-formedness of an implication. -/
@[simp]
theorem Formula.wellFormed_imp (φ1 φ2 : Formula) (sig : Sig) :
    (Formula.imp φ1 φ2).WellFormed sig ↔
    φ1.WellFormed sig ∧ φ2.WellFormed sig :=
  Iff.rfl

/-- Well-formedness of an implication from a list of formulas. -/
@[simp]
theorem Formula.wellFormed_impList
  (φs : List Formula) (φ : Formula) (sig : Sig)
  : (Formula.impList φs φ).WellFormed sig ↔
    (∀ ψ ∈ φs, ψ.WellFormed sig) ∧ φ.WellFormed sig := by
  induction φs with
  | nil => simp [Formula.impList]
  | cons ψ φs ih =>
    simp only [Formula.impList, List.foldr_cons] at ih ⊢
    simp [ih, and_assoc]

/-- Well-formedness of an equivalence. -/
@[simp]
theorem Formula.wellFormed_iff (φ1 φ2 : Formula) (sig : Sig) :
    (Formula.iff φ1 φ2).WellFormed sig ↔
    φ1.WellFormed sig ∧ φ2.WellFormed sig := by
  simp only [Formula.iff, Formula.wellFormed_and, Formula.wellFormed_imp]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, h.2, h.1⟩
