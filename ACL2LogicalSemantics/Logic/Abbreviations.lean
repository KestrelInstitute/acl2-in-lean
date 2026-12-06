/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

import ACL2LogicalSemantics.ForMathlib
import ACL2LogicalSemantics.Logic.Substitutions

namespace ACL2.Logic

def Symbol.fromStrings
  (pack name : String)
  (_packPrf : pack.all Char.isAscii := by simp [Char.isAscii])
  (_namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  { pack := pack.toList.map Char.toUInt8,
    name := name.toList.map Char.toUInt8 }

def lispSym
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  Symbol.fromStrings "COMMON-LISP" name (by simp [Char.isAscii]) namePrf

def acl2Sym
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  Symbol.fromStrings "ACL2" name (by simp [Char.isAscii]) namePrf

abbrev constZero : Term :=
  .const .zero

abbrev constOne : Term :=
  .const .one

abbrev constNil : Term :=
  .const .nil

abbrev constString : Term :=
  .const .string

def varName
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Term :=
  .var (acl2Sym name namePrf)

def varNameNum
  (name : String) (num : Nat)
  (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Term :=
  .var (acl2Sym (name ++ num.repr)
                (by simp_all [@Nat.isDigit_of_mem_toDigits 10 num,
                              Char.isAscii_of_isDigit]))

def varC : Term :=
  varName "C"

def varL : Term :=
  varName "L"

def varN : Term :=
  varName "N"

def varP : Term :=
  varName "P"

def varQ : Term :=
  varName "Q"

def varR : Term :=
  varName "R"

def varX : Term :=
  varName "X"

def varY : Term :=
  varName "Y"

def varZ : Term :=
  varName "Z"

def varX1 : Term :=
  varNameNum "X" 1

def varX2 : Term :=
  varNameNum "X" 2

def varY1 : Term :=
  varNameNum "Y" 1

def varY2 : Term :=
  varNameNum "Y" 2

def varLst : Term :=
  varName "LST"

def varPkg : Term :=
  varName "PKG"

def varPkgName : Term :=
  varName "PKG-NAME"

def varStr : Term :=
  varName "STR"

def callAcl2Count (t : Term) : Term :=
  .call (acl2Sym "ACL2-COUNT") [t]

def callAcl2Numberp (t : Term) : Term :=
  .call (acl2Sym "ACL2-NUMBERP") [t]

def callAtom (t : Term) : Term :=
  .call (lispSym "ATOM") [t]

def callBadAtom (t : Term) : Term :=
  .call (acl2Sym "BAD-ATOM") [t]

def callBadAtomLeq (t1 t2 : Term) : Term :=
  .call (acl2Sym "BAD-ATOM<=") [t1, t2]

def callBinaryPlus (t1 t2 : Term) : Term :=
  .call (acl2Sym "BINARY-+") [t1, t2]

def callBinaryTimes (t1 t2 : Term) : Term :=
  .call (acl2Sym "BINARY-*") [t1, t2]

def callBooleanp (t : Term) : Term :=
  .call (acl2Sym "BOOLEANP") [t]

def callCar (t : Term) : Term :=
  .call (lispSym "CAR") [t]

def callCdr (t : Term) : Term :=
  .call (lispSym "CDR") [t]

def callCharacterListp (t : Term) : Term :=
  .call (acl2Sym "CHARACTER-LISTP") [t]

def callCharacterp (t : Term) : Term :=
  .call (lispSym "CHARACTERP") [t]

def callCharCode (t : Term) : Term :=
  .call (lispSym "CHAR-CODE") [t]

def callCodeChar (t : Term) : Term :=
  .call (acl2Sym "CODE-CHAR") [t]

def callCoerce (t1 t2 : Term) : Term :=
  .call (acl2Sym "COERCE") [t1, t2]

def callComplex (t1 t2 : Term) : Term :=
  .call (lispSym "COMPLEX") [t1, t2]

def callComplexRationalp (t : Term) : Term :=
  .call (acl2Sym "COMPLEX-RATIONALP") [t]

def callCons (t1 t2 : Term) : Term :=
  .call (lispSym "CONS") [t1, t2]

def callConsp (t : Term) : Term :=
  .call (lispSym "CONSP") [t]

def callDenominator (t : Term) : Term :=
  .call (lispSym "DENOMINATOR") [t]

def callEqual (t1 t2 : Term) : Term :=
  .call (lispSym "EQUAL") [t1, t2]

def callFix (t : Term) : Term :=
  .call (acl2Sym "FIX") [t]

def callIf (t1 t2 t3 : Term) : Term :=
  .call (lispSym "IF") [t1, t2, t3]

def callIff (t1 t2 : Term) : Term :=
  .call (acl2Sym "IFF") [t1, t2]

def callImagpart (t : Term) : Term :=
  .call (lispSym "IMAGPART") [t]

def callImplies (t1 t2 : Term) : Term :=
  .call (acl2Sym "IMPLIES") [t1, t2]

def callIntegerAbs (t : Term) : Term :=
  .call (acl2Sym "INTEGER-ABS") [t]

def callIntegerp (t : Term) : Term :=
  .call (lispSym "INTEGERP") [t]

def callInternInPackageOfSymbol (t1 t2 : Term) : Term :=
  .call (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [t1, t2]

def callLen (t : Term) : Term :=
  .call (acl2Sym "LEN") [t]

def callLength (t : Term) : Term :=
  .call (lispSym "LENGTH") [t]

def callLessThan (t1 t2 : Term) : Term :=
  .call (lispSym "<") [t1, t2]

def callMakeCharacterList (t : Term) : Term :=
  .call (acl2Sym "MAKE-CHARACTER-LIST") [t]

def callMemberEqual (t1 t2 : Term) : Term :=
  .call (acl2Sym "MEMBER-EQUAL") [t1, t2]

def callMemberSymbolName (t1 t2 : Term) : Term :=
  .call (acl2Sym "MEMBER-SYMBOL-NAME") [t1, t2]

def callNatp (t : Term) : Term :=
  .call (acl2Sym "NATP") [t]

def callNoDuplicatespEqual (t : Term) : Term :=
  .call (acl2Sym "NO-DUPLICATESP-EQUAL") [t]

def callNot (t : Term) : Term :=
  .call (lispSym "NOT") [t]

def callNumerator (t : Term) : Term :=
  .call (lispSym "NUMERATOR") [t]

def callOFinp (t : Term) : Term :=
  .call (acl2Sym "O-FINP") [t]

def callOFirstCoeff (t : Term) : Term :=
  .call (acl2Sym "O-FIRST-COEFF") [t]

def callOFirstExpt (t : Term) : Term :=
  .call (acl2Sym "O-FIRST-EXPT") [t]

def callOLessThan (t1 t2 : Term) : Term :=
  .call (acl2Sym "O<") [t1, t2]

def callOP (t : Term) : Term :=
  .call (acl2Sym "O-P") [t]

def callORst (t : Term) : Term :=
  .call (acl2Sym "O-RST") [t]

def callPkgImports (t : Term) : Term :=
  .call (acl2Sym "PKG-IMPORTS") [t]

def callPkgWitness (t : Term) : Term :=
  .call (acl2Sym "PKG-WITNESS") [t]

def callPosp (t : Term) : Term :=
  .call (acl2Sym "POSP") [t]

def callRationalp (t : Term) : Term :=
  .call (lispSym "RATIONALP") [t]

def callRealpart (t : Term) : Term :=
  .call (lispSym "REALPART") [t]

def callStringp (t : Term) : Term :=
  .call (lispSym "STRINGP") [t]

def callSymbolListp (t : Term) : Term :=
  .call (acl2Sym "SYMBOL-LISTP") [t]

def callSymbolName (t : Term) : Term :=
  .call (lispSym "SYMBOL-NAME") [t]

def callSymbolp (t : Term) : Term :=
  .call (lispSym "SYMBOLP") [t]

def callSymbolPackageName (t : Term) : Term :=
  .call (acl2Sym "SYMBOL-PACKAGE-NAME") [t]

def callUnaryMinus (t : Term) : Term :=
  .call (acl2Sym "UNARY--") [t]

def callUnarySlash (t : Term) : Term :=
  .call (acl2Sym "UNARY-/") [t]

def Term.list (ts : List Term) : Term :=
  match ts with
  | [] => constNil
  | t :: ts => callCons t (Term.list ts)

def Term.add (ts : List Term) : Term :=
  match ts with
  | [] => constZero
  | t :: [] => callBinaryPlus constZero t
  | t :: t' :: [] => callBinaryPlus t t'
  | t :: ts => callBinaryPlus t (Term.add ts)

def Term.mul (ts : List Term) : Term :=
  match ts with
  | [] => constOne
  | t :: [] => callBinaryTimes constOne t
  | t :: t' :: [] => callBinaryTimes t t'
  | t :: ts => callBinaryTimes t (Term.mul ts)

def Term.neg (t : Term) : Term :=
  callUnaryMinus t

def Term.sub (t t' : Term) : Term :=
  callBinaryPlus t (neg t')

def Term.inv (t : Term) : Term :=
  callUnarySlash t

def Term.div (t t' : Term) : Term :=
  callBinaryTimes t (inv t')

def Term.nat (n : Nat) : Term :=
  match n with
  | 0 => constZero
  | 1 => constOne
  | n' + 1 => add [constOne, nat n']

def Term.int (i : Int) : Term :=
  if i ≥ 0
  then nat i.toNat
  else neg (nat (-i).toNat)

def Term.rat (r : Rat) : Term :=
  if r.den = 1
  then int r.num
  else div (int r.num) (nat r.den)

def Term.complex (re im : Rat) : Term :=
  if im = 0
  then rat re
  else callComplex (rat re) (rat im)

def Term.char (code : UInt8) : Term :=
  callCodeChar (nat code.toNat)

def Term.charAscii (char : Char)
                   (_prf : char.isAscii := by simp [Char.isAscii])
                   : Term :=
  callCodeChar (nat char.toUInt8.toNat)

def Term.string (codes : List UInt8) : Term :=
  callCoerce (list (codes.map char)) constString

def Term.stringAscii (str : String)
                     (_prf : str.all Char.isAscii := by simp [Char.isAscii])
                     : Term :=
  string (str.toList.map Char.toUInt8)

def Term.symbol (sym : Symbol) : Term :=
  callInternInPackageOfSymbol (string sym.name)
                              (callPkgWitness (string sym.pack))

def symT : Term :=
  .symbol (lispSym "T")

def symNil : Term :=
  .symbol (lispSym "NIL")

def symString : Term :=
  .symbol (lispSym "STRING")

def symList : Term :=
  .symbol (lispSym "LIST")

def Term.and (ts : List Term) : Term :=
  match ts with
  | [] => symT
  | t :: [] => t
  | t :: ts => callIf t (Term.and ts) constNil

def Term.or (ts : List Term) : Term :=
  match ts with
  | [] => constNil
  | t :: [] => t
  | t :: ts => callIf t t (Term.or ts)

def Term.leq (t t' : Term) : Term :=
  callNot (callLessThan t' t)

def Term.geq (t t' : Term) : Term :=
  callNot (callLessThan t t')

def Term.caar (t : Term) : Term :=
  callCar (callCar t)

def Term.cdar (t : Term) : Term :=
  callCdr (callCar t)

def Term.let (binds : List (Symbol × Term)) (body : Term) : Term :=
  body.subst (binds.map Prod.toSigma).toFinmap

def Formula.neq (lhs : Term) (rhs : Term) : Formula :=
  not (eq lhs rhs)

def Formula.and (φ1 : Formula) (φ2 : Formula) : Formula :=
  not (or (not φ1) (not φ2))

def Formula.imp (φ1 : Formula) (φ2 : Formula) : Formula :=
  or (not φ1) φ2

def Formula.impList (φs : List Formula) (φ : Formula) : Formula :=
  φs.foldr Formula.imp φ

def Formula.iff (φ1 : Formula) (φ2 : Formula) : Formula :=
  and (imp φ1 φ2) (imp φ2 φ1)
