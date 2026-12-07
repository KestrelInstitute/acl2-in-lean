/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.ForMathlib
import ACL2LogicalSemantics.Logic.Substitutions

--------------------------------------------------------------------------------

/-!
# Abbreviations of the ACL2 Logic

We capture
the abbreviations for terms in [PDL:6] and [PDL:7],
the abbreviations for formulas in [PDL:5], and
some additional abbreviations for conciseness and readability,
via functions at the meta level that expand to values of the logic syntax.
[PDL] defines term abbreviations as a binary relation between terms,
but our approach is more obviously seen to be normalizing;
the functions have to be defined in the appropriate order.

Although some of the abbreviations correspond to
the abbreviations for quoted constants in [PDL:7],
in the logic proper we do not define quoted constants explicitly;
we will do so when we define the mapping
from translated terms to the core logic syntax.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Abbreviations for Symbols
-/

/--
Build a symbol from two ASCII strings.

The two strings are the package name and the name.
-/
def Symbol.fromStrings
  (pack name : String)
  (_packPrf : pack.all Char.isAscii := by simp [Char.isAscii])
  (_namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  { pack := pack.toList.map Char.toUInt8,
    name := name.toList.map Char.toUInt8 }

/--
Build a symbol in the `COMMON-LISP` package
with the given ASCII string as name.
-/
def lispSym
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  Symbol.fromStrings "COMMON-LISP" name (by simp [Char.isAscii]) namePrf

/--
Build a symbol in the `ACL2` package
with the given ASCII string as name.
-/
def acl2Sym
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Symbol :=
  Symbol.fromStrings "ACL2" name (by simp [Char.isAscii]) namePrf

--------------------------------------------------------------------------------

/-!
## Abbreviations for Terms
-/

----------------------------------------

/-!
### Abbreviations for Constants
-/

/-- The constant 0. -/
abbrev constZero : Term :=
  .const .zero

/-- The constant 1. -/
abbrev constOne : Term :=
  .const .one

/-- The constant `NIL`. -/
abbrev constNil : Term :=
  .const .nil

/-- The constant `STRING`. -/
abbrev constString : Term :=
  .const .string

----------------------------------------

/-!
### Abbreviations for Variables

All these abbreviations build variable symbols in the `ACL2` package,
which is the only package that we use for variable abbreviations.
Thus, the names of the Lean functions do not mention the `ACL2` package,
keeping the function names shorter.
-/

/--
The variable in the `ACL2` package with the given ASCII name.
-/
def varName
  (name : String) (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Term :=
  .var (acl2Sym name namePrf)

/--
The variable in the `ACL2` package with
the given ASCII name followed by the given number.
-/
def varNameNum
  (name : String) (num : Nat)
  (namePrf : name.all Char.isAscii := by simp [Char.isAscii])
  : Term :=
  .var (acl2Sym (name ++ num.repr)
                (by simp_all [@Nat.isDigit_of_mem_toDigits 10 num,
                              Char.isAscii_of_isDigit]))

/-- The variable `C` in the `ACL2` package. -/
def varC : Term :=
  varName "C"

/-- The variable `L` in the `ACL2` package. -/
def varL : Term :=
  varName "L"

/-- The variable `N` in the `ACL2` package. -/
def varN : Term :=
  varName "N"

/-- The variable `P` in the `ACL2` package. -/
def varP : Term :=
  varName "P"

/-- The variable `Q` in the `ACL2` package. -/
def varQ : Term :=
  varName "Q"

/-- The variable `R` in the `ACL2` package. -/
def varR : Term :=
  varName "R"

/-- The variable `X` in the `ACL2` package. -/
def varX : Term :=
  varName "X"

/-- The variable `Y` in the `ACL2` package. -/
def varY : Term :=
  varName "Y"

/-- The variable `Z` in the `ACL2` package. -/
def varZ : Term :=
  varName "Z"

/-- The variable `X1` in the `ACL2` package. -/
def varX1 : Term :=
  varNameNum "X" 1

/-- The variable `X2` in the `ACL2` package. -/
def varX2 : Term :=
  varNameNum "X" 2

/-- The variable `Y1` in the `ACL2` package. -/
def varY1 : Term :=
  varNameNum "Y" 1

/-- The variable `Y2` in the `ACL2` package. -/
def varY2 : Term :=
  varNameNum "Y" 2

/-- The variable `LST` in the `ACL2` package. -/
def varLst : Term :=
  varName "LST"

/-- The variable `PKG` in the `ACL2` package. -/
def varPkg : Term :=
  varName "PKG"

/-- The variable `PKG-NAME` in the `ACL2` package. -/
def varPkgName : Term :=
  varName "PKG-NAME"

/-- The variable `STR` in the `ACL2` package. -/
def varStr : Term :=
  varName "STR"

----------------------------------------

/-!
### Abbreviations for Function Calls

These are all for calls of ACL2 built-in functions.
All their symbols are in the `COMMON-LISP` or `ACL2` package.
Most of these functions are documented in [man].
-/

/-- A call of `ACL2-COUNT` [man:acl2-count] on a term. -/
def callAcl2Count (t : Term) : Term :=
  .call (acl2Sym "ACL2-COUNT") [t]

/-- A call of `ACL2-NUMBERP` [man:acl2-numberp] on a term. -/
def callAcl2Numberp (t : Term) : Term :=
  .call (acl2Sym "ACL2-NUMBERP") [t]

/-- A call of `ATOM` [man:atom] on a term. -/
def callAtom (t : Term) : Term :=
  .call (lispSym "ATOM") [t]

/-- A call of `BAD-ATOM` on a term. -/
def callBadAtom (t : Term) : Term :=
  .call (acl2Sym "BAD-ATOM") [t]

/-- A call of `BAD-ATOM<=` on two terms. -/
def callBadAtomLeq (t1 t2 : Term) : Term :=
  .call (acl2Sym "BAD-ATOM<=") [t1, t2]

/-- A call of `BINARY-+` [man:binary-+] on two terms. -/
def callBinaryPlus (t1 t2 : Term) : Term :=
  .call (acl2Sym "BINARY-+") [t1, t2]

/-- A call of `BINARY-*` [man:binary-*] on two terms. -/
def callBinaryTimes (t1 t2 : Term) : Term :=
  .call (acl2Sym "BINARY-*") [t1, t2]

/-- A call of `BOOLEANP` [man:booleanp] on a term. -/
def callBooleanp (t : Term) : Term :=
  .call (acl2Sym "BOOLEANP") [t]

/-- A call of `CAR` [man:car] on a term. -/
def callCar (t : Term) : Term :=
  .call (lispSym "CAR") [t]

/-- A call of `CDR` [man:cdr] on a term. -/
def callCdr (t : Term) : Term :=
  .call (lispSym "CDR") [t]

/-- A call of `CHARACTER-LISTP` [man:character-listp] on a term. -/
def callCharacterListp (t : Term) : Term :=
  .call (acl2Sym "CHARACTER-LISTP") [t]

/-- A call of `CHARACTERP` [man:characterp] on a term. -/
def callCharacterp (t : Term) : Term :=
  .call (lispSym "CHARACTERP") [t]

/-- A call of `CHAR-CODE` [man:char-code] on a term. -/
def callCharCode (t : Term) : Term :=
  .call (lispSym "CHAR-CODE") [t]

/-- A call of `CODE-CHAR` [man:code-char] on a term. -/
def callCodeChar (t : Term) : Term :=
  .call (acl2Sym "CODE-CHAR") [t]

/-- A call of `COERCE` [man:coerce] on two terms. -/
def callCoerce (t1 t2 : Term) : Term :=
  .call (acl2Sym "COERCE") [t1, t2]

/-- A call of `COMPLEX` [man:complex] on two terms. -/
def callComplex (t1 t2 : Term) : Term :=
  .call (lispSym "COMPLEX") [t1, t2]

/-- A call of `COMPLEX-RATIONALP` [man:complex-rationalp] on a term. -/
def callComplexRationalp (t : Term) : Term :=
  .call (acl2Sym "COMPLEX-RATIONALP") [t]

/-- A call of `CONS` [man:cons] on two terms. -/
def callCons (t1 t2 : Term) : Term :=
  .call (lispSym "CONS") [t1, t2]

/-- A call of `CONSP` [man:consp] on a term. -/
def callConsp (t : Term) : Term :=
  .call (lispSym "CONSP") [t]

/-- A call of `DENOMINATOR` [man:denominator] on a term. -/
def callDenominator (t : Term) : Term :=
  .call (lispSym "DENOMINATOR") [t]

/-- A call of `EQUAL` [man:equal] on two terms. -/
def callEqual (t1 t2 : Term) : Term :=
  .call (lispSym "EQUAL") [t1, t2]

/-- A call of `FIX` [man:fix] on a term. -/
def callFix (t : Term) : Term :=
  .call (acl2Sym "FIX") [t]

/-- A call of `IF` [man:if] on three terms. -/
def callIf (t1 t2 t3 : Term) : Term :=
  .call (lispSym "IF") [t1, t2, t3]

/-- A call of `IFF` [man:iff] on two terms. -/
def callIff (t1 t2 : Term) : Term :=
  .call (acl2Sym "IFF") [t1, t2]

/-- A call of `IMAGPART` [man:imagpart] on a term. -/
def callImagpart (t : Term) : Term :=
  .call (lispSym "IMAGPART") [t]

/-- A call of `IMPLIES` [man:implies] on two terms. -/
def callImplies (t1 t2 : Term) : Term :=
  .call (acl2Sym "IMPLIES") [t1, t2]

/-- A call of `INTEGER-ABS` on a term. -/
def callIntegerAbs (t : Term) : Term :=
  .call (acl2Sym "INTEGER-ABS") [t]

/-- A call of `INTEGERP` [man:integerp] on a term. -/
def callIntegerp (t : Term) : Term :=
  .call (lispSym "INTEGERP") [t]

/--
A call of `INTERN-IN-PACKAGE-OF-SYMBOL` [man:intern-in-package-of-symbol]
on two terms.
-/
def callInternInPackageOfSymbol (t1 t2 : Term) : Term :=
  .call (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [t1, t2]

/-- A call of `LEN` [man:len] on a term. -/
def callLen (t : Term) : Term :=
  .call (acl2Sym "LEN") [t]

/-- A call of `LENGTH` [man:length] on a term. -/
def callLength (t : Term) : Term :=
  .call (lispSym "LENGTH") [t]

/-- A call of `<` [man:<] on two terms. -/
def callLessThan (t1 t2 : Term) : Term :=
  .call (lispSym "<") [t1, t2]

/-- A call of `MAKE-CHARACTER-LIST` [man:make-character-list] on a term. -/
def callMakeCharacterList (t : Term) : Term :=
  .call (acl2Sym "MAKE-CHARACTER-LIST") [t]

/-- A call of `MEMBER-EQUAL` [man:member-equal] on two terms. -/
def callMemberEqual (t1 t2 : Term) : Term :=
  .call (acl2Sym "MEMBER-EQUAL") [t1, t2]

/-- A call of `MEMBER-SYMBOL-NAME` on two terms. -/
def callMemberSymbolName (t1 t2 : Term) : Term :=
  .call (acl2Sym "MEMBER-SYMBOL-NAME") [t1, t2]

/-- A call of `NATP` [man:natp] on a term. -/
def callNatp (t : Term) : Term :=
  .call (acl2Sym "NATP") [t]

/-- A call of `NO-DUPLICATESP-EQUAL` [man:no-duplicatesp-equal] on a term. -/
def callNoDuplicatespEqual (t : Term) : Term :=
  .call (acl2Sym "NO-DUPLICATESP-EQUAL") [t]

/-- A call of `NOT` [man:not] on a term. -/
def callNot (t : Term) : Term :=
  .call (lispSym "NOT") [t]

/-- A call of `NUMERATOR` [man:numerator] on a term. -/
def callNumerator (t : Term) : Term :=
  .call (lispSym "NUMERATOR") [t]

/-- A call of `O-FINP` [man:o-finp] on a term. -/
def callOFinp (t : Term) : Term :=
  .call (acl2Sym "O-FINP") [t]

/-- A call of `O-FIRST-COEFF` [man:o-first-coeff] on a term. -/
def callOFirstCoeff (t : Term) : Term :=
  .call (acl2Sym "O-FIRST-COEFF") [t]

/-- A call of `O-FIRST-EXPT` [man:o-first-expt] on a term. -/
def callOFirstExpt (t : Term) : Term :=
  .call (acl2Sym "O-FIRST-EXPT") [t]

/-- A call of `O<` [man:o<] on two terms. -/
def callOLessThan (t1 t2 : Term) : Term :=
  .call (acl2Sym "O<") [t1, t2]

/-- A call of `O-P` [man:o-p] on a term. -/
def callOP (t : Term) : Term :=
  .call (acl2Sym "O-P") [t]

/-- A call of `O-RST` [man:o-rst] on a term. -/
def callORst (t : Term) : Term :=
  .call (acl2Sym "O-RST") [t]

/-- A call of `PKG-IMPORTS` [man:pkg-imports] on a term. -/
def callPkgImports (t : Term) : Term :=
  .call (acl2Sym "PKG-IMPORTS") [t]

/-- A call of `PKG-WITNESS` [man:pkg-witness] on a term. -/
def callPkgWitness (t : Term) : Term :=
  .call (acl2Sym "PKG-WITNESS") [t]

/-- A call of `POSP` [man:posp] on a term. -/
def callPosp (t : Term) : Term :=
  .call (acl2Sym "POSP") [t]

/-- A call of `RATIONALP` [man:rationalp] on a term. -/
def callRationalp (t : Term) : Term :=
  .call (lispSym "RATIONALP") [t]

/-- A call of `REALPART` [man:realpart] on a term. -/
def callRealpart (t : Term) : Term :=
  .call (lispSym "REALPART") [t]

/-- A call of `STRINGP` [man:stringp] on a term. -/
def callStringp (t : Term) : Term :=
  .call (lispSym "STRINGP") [t]

/-- A call of `SYMBOL-LISTP` [man:symbol-listp] on a term. -/
def callSymbolListp (t : Term) : Term :=
  .call (acl2Sym "SYMBOL-LISTP") [t]

/-- A call of `SYMBOL-NAME` [man:symbol-name] on a term. -/
def callSymbolName (t : Term) : Term :=
  .call (lispSym "SYMBOL-NAME") [t]

/-- A call of `SYMBOLP` [man:symbolp] on a term. -/
def callSymbolp (t : Term) : Term :=
  .call (lispSym "SYMBOLP") [t]

/-- A call of `SYMBOL-PACKAGE-NAME` [man:symbol-package-name] on a term. -/
def callSymbolPackageName (t : Term) : Term :=
  .call (acl2Sym "SYMBOL-PACKAGE-NAME") [t]

/-- A call of `UNARY--` [man:unary--] on a term. -/
def callUnaryMinus (t : Term) : Term :=
  .call (acl2Sym "UNARY--") [t]

/--
A call of `UNARY- /` [man:unary- /] on a term.
(The extra space is to avoid closing the doc comment prematurely.)
-/
def callUnarySlash (t : Term) : Term :=
  .call (acl2Sym "UNARY-/") [t]

----------------------------------------

/-!
### Abbreviations for Macros (Part 1)

Although the logic syntax does not include macros explicitly,
these abbreviations correspond to the ones for macros in [PDL:6].

They are split into two parts because there are mutual dependencies
between abbreviations for macros and abbreviations for quoted constants,
and thus these two groups cannot be sequenced one after the other.
-/

/-- A call of the `LIST` macro on a list of terms. -/
def Term.list (ts : List Term) : Term :=
  match ts with
  | [] => constNil
  | t :: ts => callCons t (Term.list ts)

/-- A call of the `+` macro on a list of terms. -/
def Term.add (ts : List Term) : Term :=
  match ts with
  | [] => constZero
  | t :: [] => callBinaryPlus constZero t
  | t :: t' :: [] => callBinaryPlus t t'
  | t :: ts => callBinaryPlus t (Term.add ts)

/-- A call of the `*` macro on a list of terms. -/
def Term.mul (ts : List Term) : Term :=
  match ts with
  | [] => constOne
  | t :: [] => callBinaryTimes constOne t
  | t :: t' :: [] => callBinaryTimes t t'
  | t :: ts => callBinaryTimes t (Term.mul ts)

/-- A call of the `-` macro on a term. -/
def Term.neg (t : Term) : Term :=
  callUnaryMinus t

/-- A call of the `-` macro on two terms. -/
def Term.sub (t t' : Term) : Term :=
  callBinaryPlus t (neg t')

/-- A call of the `/` macro on a term. -/
def Term.inv (t : Term) : Term :=
  callUnarySlash t

/-- A call of the `/` macro on two terms. -/
def Term.div (t t' : Term) : Term :=
  callBinaryTimes t (inv t')

----------------------------------------

/-!
### Abbreviations for Quoted Constants

Although the logic syntax does not include quoted constants explicitly,
these abbreviations correspond to the ones for quoted constants in [PDL:7].
-/

/-- A quoted natural number. -/
def Term.nat (n : Nat) : Term :=
  match n with
  | 0 => constZero
  | 1 => constOne
  | n' + 1 => add [constOne, nat n']

/-- A quoted integer. -/
def Term.int (i : Int) : Term :=
  if i ≥ 0
  then nat i.toNat
  else neg (nat (-i).toNat)

/-- A quoted rational number. -/
def Term.rat (r : Rat) : Term :=
  if r.den = 1
  then int r.num
  else div (int r.num) (nat r.den)

/-- A quoted complex number. -/
def Term.complex (re im : Rat) : Term :=
  if im = 0
  then rat re
  else callComplex (rat re) (rat im)

/-- A quoted character given by its code. -/
def Term.char (code : UInt8) : Term :=
  callCodeChar (nat code.toNat)

/-- A quoted ASCII character. -/
def Term.charAscii (char : Char)
                   (_prf : char.isAscii := by simp [Char.isAscii])
                   : Term :=
  callCodeChar (nat char.toUInt8.toNat)

/-- A quoted string given by a list of character codes. -/
def Term.string (codes : List UInt8) : Term :=
  callCoerce (list (codes.map char)) constString

/-- A quoted ASCII string. -/
def Term.stringAscii (str : String)
                     (_prf : str.all Char.isAscii := by simp [Char.isAscii])
                     : Term :=
  string (str.toList.map Char.toUInt8)

/-- A quoted symbol. -/
def Term.symbol (sym : Symbol) : Term :=
  callInternInPackageOfSymbol (string sym.name)
                              (callPkgWitness (string sym.pack))

/-- The symbol `T`. -/
def symT : Term :=
  .symbol (lispSym "T")

/-- The symbol `NIL`. -/
def symNil : Term :=
  .symbol (lispSym "NIL")

/-- The symbol `STRING`. -/
def symString : Term :=
  .symbol (lispSym "STRING")

/-- The symbol `LIST`. -/
def symList : Term :=
  .symbol (lispSym "LIST")

----------------------------------------

/-!
### Abbreviations for Macros (Part 2)

See the overview documentation for Part 1.
-/

/-- A call of the `AND` macro on a list of terms. -/
def Term.and (ts : List Term) : Term :=
  match ts with
  | [] => symT
  | t :: [] => t
  | t :: ts => callIf t (Term.and ts) constNil

/-- A call of the `OR` macro on a list of terms. -/
def Term.or (ts : List Term) : Term :=
  match ts with
  | [] => constNil
  | t :: [] => t
  | t :: ts => callIf t t (Term.or ts)

/-- A call of the `<=` macro on two terms. -/
def Term.leq (t t' : Term) : Term :=
  callNot (callLessThan t' t)

/-- A call of the `>=` macro on two terms. -/
def Term.geq (t t' : Term) : Term :=
  callNot (callLessThan t t')

/-- A call of the `CAAR` macro on a term. -/
def Term.caar (t : Term) : Term :=
  callCar (callCar t)

/-- A call of the `CDAR` macro on a term. -/
def Term.cdar (t : Term) : Term :=
  callCdr (callCar t)

/--
A call of `LET` on a list of bindings and a body term.

Each binding consists of a variable symbol and a term.

`LET` [man:let] is not actually a macro, but just a construct;
however, it is under the abbreviations for macros in [PDL:6],
and so we include it under the abbreviations for macros.
-/
def Term.let (binds : List (Symbol × Term)) (body : Term) : Term :=
  body.subst (binds.map Prod.toSigma).toFinmap

--------------------------------------------------------------------------------

/-!
## Abbreviations for Formulas

These are in [PDL:5],
except for `Formula.impList`, which is just a generalization of `Formula.imp`.
-/

/-- Non-equality of two terms. -/
def Formula.neq (lhs : Term) (rhs : Term) : Formula :=
  not (eq lhs rhs)

/-- Conjunction of two formulas. -/
def Formula.and (φ1 : Formula) (φ2 : Formula) : Formula :=
  not (or (not φ1) (not φ2))

/-- Implication between two formulas. -/
def Formula.imp (φ1 : Formula) (φ2 : Formula) : Formula :=
  or (not φ1) φ2

/-- Implication from a list of formulas to a formula. -/
def Formula.impList (φs : List Formula) (φ : Formula) : Formula :=
  φs.foldr Formula.imp φ

/-- Equivalence between two formulas. -/
def Formula.iff (φ1 : Formula) (φ2 : Formula) : Formula :=
  and (imp φ1 φ2) (imp φ2 φ1)
