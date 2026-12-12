/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import Mathlib.Data.Finset.Basic
import ACL2LogicalSemantics.Logic.Abbreviations
import ACL2LogicalSemantics.Logic.CommonLispSymbols

--------------------------------------------------------------------------------

/-!
# Axioms of the ACL2 Logic

Axioms are formulas,
but many axioms of the ACL2 logic have the form
`t ≠ NIL`, where `t` is a term [PDL:9.1].
Thus, we define two collections of axioms:
one consisting of formulas, and one consisting of terms;
the latter are meant to abbreviate the formula mentioned above.

The axioms that we formalize here are taken from [PDL] and [impl].
The two are largely, but not completely, aligned:
each one has some axioms that the other one does not have,
and some axioms in both are formulated differently.
There are a few reasons for this:

- Axioms expressed as formulas (i.e. not as terms) in [PDL]
  are not expressible directly in [impl].

- [impl] has evolved since [PDL] was written.

- [PDL] and [impl] have different purposes:
  the former is a specification, while the latter is an implementation.

Since our purpose here is to provide a specification,
we follow primarily [PDL],
with the necessary extensions and adaptations based on [impl].
The current formulation is still work in progress:
we expect that some revisions and updates to the axioms may be needed or useful.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Axioms Expressed as Formulas
-/

----------------------------------------

/--
Equality axiom for equality.

This is in [PDL:5]; it is not a numbered axiom.
It is related to the equality axiom schema for functions
(see `axiomSchemaEqualityForFunctions`):
equality is the (only) built-in predicate of the logic.
-/
def axiomEqualityForEqual : Formula :=
  let x1y1 := .eq varX1 varY1
  let x2y2 := .eq varX2 varY2
  let x1x2 := .eq varX1 varX2
  let y1y2 := .eq varY1 varY2
  Formula.impList [x1y1, x2y2, x1x2] y1y2

----------------------------------------

/--
Reflexivity.

This is an axiom schema in [PDL:5],
but since we have the instantiation rule of inference,
we can just make it an axiom.
-/
def axiomReflexivity : Formula :=
  .eq varX varX

----------------------------------------

/--
Non-equality of `T` and `NIL`.

This is axiom 1 in [PDL:9.1].
-/
def axiomTIsNotNil : Formula :=
  .neq symT constNil

----------------------------------------

/--
Definition of `EQUAL` when it returns `T`.

This is axiom 2 in [PDL:9.1].
-/
def axiomEqualDefT : Formula :=
  .imp (.eq varX varY) (.eq (callEqual varX varY) symT)

--------------------

/--
Definition of `EQUAL` when it returns `NIL`.

This is axiom 3 in [PDL:9.1].
-/
def axiomEqualDefNil : Formula :=
  .imp (.neq varX varY) (.eq (callEqual varX varY) constNil)

----------------------------------------

/--
Definition of `IF` when the test is `NIL`.

This is axiom 4 in [PDL:9.1].
-/
def axiomIfDefNil : Formula :=
  .imp (.eq varX constNil) (.eq (callIf varX varY varZ) varZ)

--------------------

/--
Definition of `IF` when the test is not `NIL`.

This is axiom 5 in [PDL:9.1].
-/
def axiomIfDefNotNil : Formula :=
  .imp (.neq varX constNil) (.eq (callIf varX varY varZ) varY)

----------------------------------------

/--
Definition of `NOT`.

This is axiom 6 in [PDL:9.1],
and is isomorphic to the definition of `NOT` in [impl].
-/
def axiomNotDef : Formula :=
  .eq (callNot varP) (callIf varP constNil symT)

----------------------------------------

/--
Definition of `IMPLIES`.

This is axiom 7 in [PDL:9.1],
and is isomorphic to the definition of `IMPLIES` in [impl].
-/
def axiomImpliesDef : Formula :=
  .eq (callImplies varP varQ) (callIf varP (callIf varQ symT constNil) symT)

----------------------------------------

/--
Definition of `IFF`.

This is axiom 8 in [PDL:9.1],
and is equivalent, but not isomorphic,
to the definition of `IFF` in [impl]
(which uses a nest of `IF`s).
-/
def axiomIffDef : Formula :=
  .eq (callIff varP varQ)
      (Term.and [callImplies varP varQ, callImplies varQ varP])

----------------------------------------

/--
Definition of `BOOLEANP`.

This is axiom 9 in [PDL:9.2],
and is essentially isomorphic to
the definition of `BOOLEANP` in [impl]
(except that the latter uses `EQ`).
-/
def axiomBooleanpDef : Formula :=
  .eq (callBooleanp varX)
      (callIf (callEqual varX symT) symT (callEqual varX constNil))

----------------------------------------

/--
Definition of `ACL2-NUMBERP`.

This is axiom 11 in [PDL:9.3].
It has no corresponding function definition in [impl],
where `ACL2-NUMBERP` is a primitive [man:primitive];
but it has a corresponding axiom `ACL2-NUMBERP-DEFINITION` in [impl],
which is phrased with `EQUAL` (i.e. as a term)
and using `REAL/RATIONALP` and `COMPLEX/COMPLEX-RATIONALP`
(which expand to `RATIONALP` and `COMPLEX-RATIONALP` outside ACL2(r)).

Axiom `BOOLEANP-ACL2-NUMBERP` in [impl] should be derivable from this axiom,
`axiomBooleanpComplexRationalp`, and `axiomBooleanpRationalp`;
we plan to prove that.
-/
def axiomAcl2NumberpDef : Formula :=
  .eq (callAcl2Numberp varX)
      (Term.or [callComplexRationalp varX, callRationalp varX])

----------------------------------------

/--
Definition of `FIX`.

This is axiom 18 in [PDL:9.4],
and is isomorphic to the definition of `FIX` in [impl].
-/
def axiomFixDef : Formula :=
  .eq (callFix varX)
      (callIf (callAcl2Numberp varX) varX constZero)

----------------------------------------

/--
Definition of `CHARACTER-LISTP`.

This is axiom 53 in [PDL:9.6],
and is equivalent, but not isomorphic,
to the definition of `CHARACTER-LISTP` in [impl]
(which tests `(ATOM L)` instead of `(CONSP L)`,
with the two branches swapped,
and it uses `COND` instead of `IF`).
-/
def axiomCharacterListpDef : Formula :=
  .eq (callCharacterListp varL)
      (callIf (callConsp varL)
              (Term.and [callCharacterp (callCar varL),
                         callCharacterListp (callCdr varL)])
              (callEqual varL constNil))

----------------------------------------

/--
Definition of `MEMBER-SYMBOL-NAME`.

This is essentially axiom 66 in [PDL:9.7]
(except that the latter uses `COND` instead of `IF`),
and is essentially isomorphic to
the definition of `MEMBER-SYMBOL-NAME` in [impl]
(except that the latter tests `(ENDP L)`
instead of `(NOT (CONSP L))`,
and it uses `COND` instead of `IF`).
-/
def axiomMemberSymbolNameDef : Formula :=
  .eq (callMemberSymbolName varStr varL)
      (callIf (callNot (callConsp varL))
              constNil
              (callIf (callEqual varStr (callSymbolName (callCar varL)))
                      varL
                      (callMemberSymbolName varStr (callCdr varL))))

----------------------------------------

/--
Definition of `ATOM`.

This is axiom 80.1 in [PDL:9.8],
and is isomorphic to the definition of `ATOM` in [impl].
-/
def axiomAtomDef : Formula :=
  .eq (callAtom varX)
      (callNot (callConsp varX))

----------------------------------------

/--
Definition of `MAKE-CHARACTER-LIST`.

This is essentially axiom 80.2 in [PDL:9.8]
(except that the latter uses `COND` instead of `IF`),
and is essentially isomorphic to
the definition of `MAKE-CHARACTER-LIST` in [impl]
(except that the latter uses the named constant `*NULL-CHAR*`,
whose value is `(CODE-CHAR 0)`,
and it uses `COND` instead of `IF`).
-/
def axiomMakeCharacterListDef : Formula :=
  .eq (callMakeCharacterList varX)
      (callIf (callAtom varX)
              constNil
              (callIf (callCharacterp (callCar varX))
                      (callCons (callCar varX)
                                (callMakeCharacterList (callCdr varX)))
                      (callCons (callCodeChar constZero)
                                (callMakeCharacterList (callCdr varX)))))

----------------------------------------

/--
Definition of `NATP`.

This is not in [PDL];
it is isomorphic to the definition of `NATP` in [impl].
-/
def axiomNatpDef : Formula :=
  .eq (callNatp varX)
      (Term.and [callIntegerp varX, .leq constZero varX])

----------------------------------------

/--
Definition of `POSP`.

This is not in [PDL];
it is isomorphic to the definition of `POSP` in [impl].
-/
def axiomPospDef : Formula :=
  .eq (callPosp varX)
      (Term.and [callIntegerp varX, callLessThan constZero varX])

----------------------------------------

/--
Definition of `O-FINP`.

This is not in [PDL];
it is isomorphic to the definition of `O-FINP` in [impl].
-/
def axiomOFinpDef : Formula :=
  .eq (callOFinp varX)
      (callAtom varX)

----------------------------------------

/--
Definition of `O-FIRST-EXPT`.

This is not in [PDL];
it is isomorphic to the definition of `O-FIRST-EXPT` in [impl].
-/
def axiomOFirstExptDef : Formula :=
  .eq (callOFirstExpt varX)
      (callIf (callOFinp varX) constZero (.caar varX))

----------------------------------------

/--
Definition of `O-FIRST-COEFF`.

This is not in [PDL];
it is isomorphic to the definition of `O-FIRST-COEFF` in [impl].
-/
def axiomOFirstCoeffDef : Formula :=
  .eq (callOFirstCoeff varX)
      (callIf (callOFinp varX) varX (.cdar varX))

----------------------------------------

/--
Definition of `O-RST`.

This is not in [PDL];
it is isomorphic to the definition of `O-RST` in [impl].
-/
def axiomORstDef : Formula :=
  .eq (callORst varX)
      (callCdr varX)

----------------------------------------

/--
Definition of `O<`.

This corresponds to axiom 89 in [PDL:10],
which defines `E0-ORD-<`:
[impl] now has `O<`;
it has evolved since [PDL] was written.
This axiom is essentially isomorphic to
the definition of `O<` in [impl]
(except that the latter uses `=` instead of `EQUAL`
on the first coefficients,
it uses `(O-INFP Y)` instead of `(NOT (O-FINP Y))`,
and it uses `COND` instead of `IF`).
-/
def axiomOLessThanDef : Formula :=
  .eq (callOLessThan varX varY)
      (callIf (callOFinp varX)
              (Term.or [callNot (callOFinp varY),
                        callLessThan varX varY])
              (callIf (callOFinp varY)
                      constNil
                      (callIf (callNot (callEqual (callOFirstExpt varX)
                                                  (callOFirstExpt varY)))
                              (callOLessThan (callOFirstExpt varX)
                                             (callOFirstExpt varY))
                              (callIf (callNot (callEqual
                                                (callOFirstCoeff varX)
                                                (callOFirstCoeff varY)))
                                      (callLessThan (callOFirstCoeff varX)
                                                    (callOFirstCoeff varY))
                                      (callOLessThan (callORst varX)
                                                     (callORst varY))))))

----------------------------------------

/--
Definition of `O-P`.

This corresponds to axiom 90 in [PDL:10],
which defines `E0-ORDINALP`:
[impl] now has `O-P`;
it has evolved since [PDL] was written.
This axiom is essentially isomorphic to
the definition of `O-P` in [impl]
(except that the latter uses `EQL`).
-/
def axiomOPDef : Formula :=
  .eq (callOP varX)
      (callIf (callOFinp varX)
              (callNatp varX)
              (Term.and [callConsp (callCar varX),
                         callOP (callOFirstExpt varX),
                         callNot (callEqual constZero (callOFirstExpt varX)),
                         callPosp (callOFirstCoeff varX),
                         callOP (callORst varX),
                         callOLessThan (callOFirstExpt (callORst varX))
                                       (callOFirstExpt varX)]))

----------------------------------------

/--
Definition of `LEN`.

This is axiom 91 in [PDL:10.1],
and is isomorphic to the definition of `LEN` in [impl].
-/
def axiomLenDef : Formula :=
  .eq (callLen varX)
      (callIf (callConsp varX)
              (.add [constOne, callLen (callCdr varX)])
              constZero)

----------------------------------------

/--
Definition of `LENGTH`.

This is axiom 92 in [PDL:10.1],
and is isomorphic to the definition of `LENGTH` in [impl].
-/
def axiomLengthDef : Formula :=
  .eq (callLength varX)
      (callIf (callStringp varX)
              (callLen (callCoerce varX symList))
              (callLen varX))

----------------------------------------

/--
Definition of `INTEGER-ABS`.

This is axiom 93 in [PDL:10.1],
and is isomorphic to the definition of `INTEGER-ABS` in [impl].
-/
def axiomIntegerAbsDef : Formula :=
  .eq (callIntegerAbs varX)
      (callIf (callIntegerp varX)
              (callIf (callLessThan varX constZero)
                      (.neg varX)
                      varX)
              constZero)

----------------------------------------

/--
Definition of `ACL2-COUNT`.

This is axiom 94 in [PDL:10.1],
and is essentially isomorphic to
the definition of `ACL2-COUNT` in [impl]
(except that the latter uses
the macro `COMPLEX/COMPLEX-RATIONALP`,
which abbreviates `COMPLEX-RATIONALP` outside ACL2(r)).
-/
def axiomAcl2CountDef : Formula :=
  .eq (callAcl2Count varX)
      (callIf (callConsp varX)
              (.add [constOne,
                     callAcl2Count (callCar varX),
                     callAcl2Count (callCdr varX)])
              (callIf (callRationalp varX)
                      (callIf (callIntegerp varX)
                              (callIntegerAbs varX)
                              (.add [callIntegerAbs (callNumerator varX),
                                     callDenominator varX]))
                      (callIf (callComplexRationalp varX)
                              (.add [constOne,
                                     callAcl2Count (callRealpart varX),
                                     callAcl2Count (callImagpart varX)])
                              (callIf (callStringp varX)
                                      (callLength varX)
                                      constZero))))

----------------------------------------

/--
Definition of `SYMBOL-LISTP`.

This is not in [PDL];
it is essentially isomorphic to
the definition of `SYMBOL-LISTP` in [impl]
(except that the latter uses `EQ`,
and it uses `COND` instead of `IF`).
-/
def axiomSymbolListpDef : Formula :=
  .eq (callSymbolListp varLst)
      (callIf (callAtom varLst)
              (callEqual varLst constNil)
              (Term.and [callSymbolp (callCar varLst),
                         callSymbolListp (callCdr varLst)]))

----------------------------------------

/--
Definition of `MEMBER-EQUAL`.

This is not in [PDL];
it is essentially isomorphic to
the definition of `MEMBER-EQUAL` in [impl]
(except that the latter tests `(ENDP LST)`
instead of `(ATOM LST)`,
and it uses `COND` instead of `IF`).
-/
def axiomMemberEqualDef : Formula :=
  .eq (callMemberEqual varX varLst)
      (callIf (callAtom varLst)
              constNil
              (callIf (callEqual varX (callCar varLst))
                      varLst
                      (callMemberEqual varX (callCdr varLst))))

----------------------------------------

/--
Definition of `NO-DUPLICATESP-EQUAL`.

This is not in [PDL];
it is essentially isomorphic to
the definition of `NO-DUPLICATESP-EQUAL` in [impl]
(except that the latter tests `(ENDP L)`
instead of `(ATOM L)`,
and it uses `COND` instead of `IF`).
-/
def axiomNoDuplicatespEqualDef : Formula :=
  .eq (callNoDuplicatespEqual varL)
      (callIf (callAtom varL)
              symT
              (callIf (callMemberEqual (callCar varL)
                                       (callCdr varL))
                      constNil
                      (callNoDuplicatespEqual (callCdr varL))))

----------------------------------------

/--
Definition of `BAD-ATOM`.

This is not in [PDL];
it is isomorphic to the definition of `BAD-ATOM` in [impl].
-/
def axiomBadAtomDef : Formula :=
  .eq (callBadAtom varX)
      (callNot (Term.or [callConsp varX,
                         callAcl2Numberp varX,
                         callSymbolp varX,
                         callCharacterp varX,
                         callStringp varX]))

----------------------------------------

/--
Set of all the axioms expressed as formulas.
-/
def formulaAxioms : Finset Formula :=
  {axiomEqualityForEqual,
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
   axiomBadAtomDef}

--------------------------------------------------------------------------------

/-!
## Axioms Expressed as Terms
-/

----------------------------------------

/--
Boolean-valuedness of `COMPLEX-RATIONALP`.

This is the first conjunct of axiom 10 in [PDL:9.2],
and essentially axiom `BOOLEANP-COMPLEX/COMPLEX-RATIONALP` in [impl]
(except that the latter uses the macro `COMPLEX/COMPLEX-RATIONALP`,
which abbreviates `COMPLEX-RATIONALP` outside ACL2(r)).
-/
def axiomBooleanpComplexRationalp : Term :=
  callBooleanp (callComplexRationalp varX)

----------------------------------------

/--
Boolean-valuedness of `RATIONALP`.

This is the second conjunct of axiom 10 in [PDL:9.2],
and essentially axiom `BOOLEANP-REAL/RATIONALP` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomBooleanpRationalp : Term :=
  callBooleanp (callRationalp varX)

----------------------------------------

/--
Boolean-valuedness of `INTEGERP`.

This is the third conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-INTEGERP` in [impl].
-/
def axiomBooleanpIntegerp : Term :=
  callBooleanp (callIntegerp varX)

----------------------------------------

/--
Boolean-valuedness of `EQUAL`.

This is the fourth conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-EQUAL` in [impl].

This axiom should be redundant,
given `axiomEqualDefT` and `axiomEqualDefNil`;
we plan to prove that.
-/
def axiomBooleanpEqual : Term :=
  callBooleanp (callEqual varX varY)

----------------------------------------

/--
Boolean-valuedness of `CONSP`.

This is the fifth conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-CONSP` in [impl].
-/
def axiomBooleanpConsp : Term :=
  callBooleanp (callConsp varX)

----------------------------------------

/--
Boolean-valuedness of `SYMBOLP`.

This is the sixth conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-SYMBOLP` in [impl].
-/
def axiomBooleanpSymbolp : Term :=
  callBooleanp (callSymbolp varX)

----------------------------------------

/--
Boolean-valuedness of `STRINGP`.

This is the seventh conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-STRINGP` in [impl].
-/
def axiomBooleanpStringp : Term :=
  callBooleanp (callStringp varX)

----------------------------------------

/--
Boolean-valuedness of `CHARACTERP`.

This is the eighth conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-CHARACTERP` in [impl].
-/
def axiomBooleanpCharacterp : Term :=
  callBooleanp (callCharacterp varX)

----------------------------------------

/--
Boolean-valuedness of less-than.

This is the ninth conjunct of axiom 10 in [PDL:9.2],
and axiom `BOOLEANP-<` in [impl].
-/
def axiomBooleanpLessThan : Term :=
  callBooleanp (callLessThan varX varY)

----------------------------------------

/--
Disjointness of `COMPLEX-RATIONALP` and `RATIONALP`.

This is axiom 12 in [PDL:9.3].
It has no corresponding axiom in [impl],
where this disjointness is built into type sets.
-/
def axiomDisjointComplexRationalpAndRationalp : Term :=
  Term.and [callImplies (callComplexRationalp varX)
                        (callNot (callRationalp varX)),
            callImplies (callRationalp varX)
                        (callNot (callComplexRationalp varX))]

----------------------------------------

/--
Inclusion of `INTEGERP` in `RATIONALP`.

This is axiom 13 in [PDL:9.3],
and axiom `INTEGER-IMPLIES-RATIONAL` in [impl].
-/
def axiomIntegerImpliesRational : Term :=
  callImplies (callIntegerp varX) (callRationalp varX)

----------------------------------------

/--
Pairwise disjointness of
`ACL2-NUMBERP`,
`CHARACTERP`,
`CONSP`,
`STRINGP`, and
`SYMBOLP`.

This is axiom 14 in [PDL:9.3].
It has no corresponding axiom in [impl],
where this disjointness is built into type sets.
-/
def axiomDisjointness : Term :=
  Term.and [callImplies (callAcl2Numberp varX)
                        (callNot (callCharacterp varX)),
            callImplies (callAcl2Numberp varX)
                        (callNot (callConsp varX)),
            callImplies (callAcl2Numberp varX)
                        (callNot (callStringp varX)),
            callImplies (callAcl2Numberp varX)
                        (callNot (callSymbolp varX)),
            callImplies (callCharacterp varX)
                        (callNot (callAcl2Numberp varX)),
            callImplies (callCharacterp varX)
                        (callNot (callConsp varX)),
            callImplies (callCharacterp varX)
                        (callNot (callStringp varX)),
            callImplies (callCharacterp varX)
                        (callNot (callSymbolp varX)),
            callImplies (callConsp varX)
                        (callNot (callAcl2Numberp varX)),
            callImplies (callConsp varX)
                        (callNot (callCharacterp varX)),
            callImplies (callConsp varX)
                        (callNot (callStringp varX)),
            callImplies (callConsp varX)
                        (callNot (callSymbolp varX)),
            callImplies (callStringp varX)
                        (callNot (callAcl2Numberp varX)),
            callImplies (callStringp varX)
                        (callNot (callCharacterp varX)),
            callImplies (callStringp varX)
                        (callNot (callConsp varX)),
            callImplies (callStringp varX)
                        (callNot (callSymbolp varX)),
            callImplies (callSymbolp varX)
                        (callNot (callAcl2Numberp varX)),
            callImplies (callSymbolp varX)
                        (callNot (callCharacterp varX)),
            callImplies (callSymbolp varX)
                        (callNot (callConsp varX)),
            callImplies (callSymbolp varX)
                        (callNot (callStringp varX))]

----------------------------------------

/--
Closure of numbers under the arithmetic operations.

This is axiom 15 in [PDL:9.4],
and axiom `CLOSURE` in [impl].
-/
def axiomClosure : Term :=
  Term.and [callAcl2Numberp (.add [varX, varY]),
            callAcl2Numberp (.mul [varX, varY]),
            callAcl2Numberp (.neg varX),
            callAcl2Numberp (.inv varX)]

----------------------------------------

/--
Associativity of addition.

This is axiom 16 in [PDL:9.4],
and axiom `ASSOCIATIVITY-OF-+` in [impl].
-/
def axiomAssociativityOfPlus : Term :=
  callEqual (.add [.add [varX, varY], varZ]) (.add [varX, .add [varY, varZ]])

----------------------------------------

/--
Commutativity of addition.

This is axiom 17 in [PDL:9.4],
and axiom `COMMUTATIVITY-OF-+` in [impl].
-/
def axiomCommutativityOfPlus : Term :=
  callEqual (.add [varX, varY]) (.add [varY, varX])

----------------------------------------

/--
Additive identity.

This is axiom 19 in [PDL:9.4],
and axiom `UNICITY-OF-0` in [impl].
-/
def axiomUnicityOf0 : Term :=
  callEqual (.add [constZero, varX]) (callFix varX)

----------------------------------------

/--
Additive inverse.

This is axiom 20 in [PDL:9.4],
and axiom `INVERSE-OF-+` in [impl].
-/
def axiomInverseOfPlus : Term :=
  callEqual (.add [varX, .neg varX]) constZero

----------------------------------------

/--
Associativity of multiplication.

This is axiom 21 in [PDL:9.4],
and axiom `ASSOCIATIVITY-OF-*` in [impl].
-/
def axiomAssociativityOfTimes : Term :=
  callEqual (.mul [.mul [varX, varY], varZ]) (.mul [varX, .mul [varY, varZ]])

----------------------------------------

/--
Commutativity of multiplication.

This is axiom 22 in [PDL:9.4],
and axiom `COMMUTATIVITY-OF-*` in [impl].
-/
def axiomCommutativityOfTimes : Term :=
  callEqual (.mul [varX, varY]) (.mul [varY, varX])

----------------------------------------

/--
Multiplicative identity.

This is axiom 23 in [PDL:9.4],
and axiom `UNICITY-OF-1` in [impl].
-/
def axiomUnicityOf1 : Term :=
  callEqual (.mul [constOne, varX]) (callFix varX)

----------------------------------------

/--
Multiplicative inverse.

This is axiom 24 in [PDL:9.4],
and axiom `INVERSE-OF-*` in [impl].
-/
def axiomInverseOfTimes : Term :=
  callImplies (Term.and [callAcl2Numberp varX,
                         callNot (callEqual varX constZero)])
              (callEqual (.mul [varX, .inv varX]) constOne)

----------------------------------------

/--
Distributivity of multiplication over addition.

This is axiom 25 in [PDL:9.4],
and axiom `DISTRIBUTIVITY` in [impl].
-/
def axiomDistributivity : Term :=
  callEqual (.mul [varX, .add [varY, varZ]])
            (.add [.mul [varX, varY], .mul [varX, varZ]])

----------------------------------------

/--
Less-than as negativity of the difference.

This is axiom 26 in [PDL:9.4],
and axiom `<-ON-OTHERS` in [impl].
-/
def axiomLessThanOnOthers : Term :=
  callEqual (callLessThan varX varY)
            (callLessThan (.add [varX, .neg varY]) constZero)

----------------------------------------

/--
Irreflexivity of less-than at zero.

This is axiom 27 in [PDL:9.4],
and axiom `ZERO` in [impl].
-/
def axiomZero : Term :=
  callNot (callLessThan constZero constZero)

----------------------------------------

/--
Trichotomy.

This is axiom 28 in [PDL:9.4],
and axiom `TRICHOTOMY` in [impl].
-/
def axiomTrichotomy : Term :=
  Term.and [callImplies (callAcl2Numberp varX)
                        (Term.or [callLessThan constZero varX,
                                  callEqual varX constZero,
                                  callLessThan constZero (.neg varX)]),
            Term.or [callNot (callLessThan constZero varX),
                     callNot (callLessThan constZero (.neg varX))]]

----------------------------------------

/--
Positivity of sums of positive numbers
and of products of positive rationals.

This is axiom 29 in [PDL:9.4],
and essentially axiom `POSITIVE` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomPositive : Term :=
  Term.and [callImplies (Term.and [callLessThan constZero varX,
                                   callLessThan constZero varY])
                        (callLessThan constZero (.add [varX, varY])),
            callImplies (Term.and [callRationalp varX,
                                   callRationalp varY,
                                   callLessThan constZero varX,
                                   callLessThan constZero varY])
                        (callLessThan constZero (.mul [varX, varY]))]

----------------------------------------

/--
Integer numerators and positive integer denominators of rationals.

This is axiom 30 in [PDL:9.4],
and axiom `RATIONAL-IMPLIES1` in [impl].
-/
def axiomRationalImplies1 : Term :=
  callImplies (callRationalp varX)
              (Term.and [callIntegerp (callDenominator varX),
                         callIntegerp (callNumerator varX),
                         callLessThan constZero (callDenominator varX)])

----------------------------------------

/--
Rationals as quotients of their numerators and denominators.

This is axiom 31 in [PDL:9.4],
and essentially axiom `RATIONAL-IMPLIES2` in [impl]
(except that the latter swaps the two factors).
-/
def axiomRationalImplies2 : Term :=
  callImplies (callRationalp varX)
              (callEqual (.mul [callNumerator varX,
                                .inv (callDenominator varX)])
                         varX)

----------------------------------------

/--
Rationality of real and imaginary parts.

This is axiom 32 in [PDL:9.4],
and essentially axiom `COMPLEX-IMPLIES1` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomComplexImplies1 : Term :=
  Term.and [callRationalp (callRealpart varX),
            callRationalp (callImagpart varX)]

----------------------------------------

/--
Definition of `COMPLEX` on rationals.

This is axiom 33 in [PDL:9.4],
and essentially axiom `COMPLEX-DEFINITION` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomComplexDefinition : Term :=
  callImplies (Term.and [callRationalp varX,
                         callRationalp varY])
              (callEqual (callComplex varX varY)
                         (.add [varX, .mul [.complex 0 1, varY]]))

----------------------------------------

/--
Square of the imaginary unit.

This is axiom 34 in [PDL:9.4].
It has no corresponding axiom in [impl],
where this equality is built into evaluation.
-/
def axiomSquareOfI : Term :=
  callEqual (.mul [.complex 0 1, .complex 0 1]) (.int (-1))

----------------------------------------

/--
Non-zero imaginary parts of complex rationals.

This is axiom 35 in [PDL:9.4],
and essentially axiom `NONZERO-IMAGPART` in [impl]
(except that the latter uses
the macro `COMPLEX/COMPLEX-RATIONALP`,
which abbreviates `COMPLEX-RATIONALP` outside ACL2(r)).
-/
def axiomNonzeroImagpart : Term :=
  callImplies (callComplexRationalp varX)
              (callNot (callEqual constZero (callImagpart varX)))

----------------------------------------

/--
Reconstruction of numbers from their real and imaginary parts.

This is axiom 36 in [PDL:9.4],
and axiom `REALPART-IMAGPART-ELIM` in [impl].
-/
def axiomRealpartImagpartElim : Term :=
  callImplies (callAcl2Numberp varX)
              (callEqual (callComplex (callRealpart varX) (callImagpart varX))
                         varX)

----------------------------------------

/--
Real part of `COMPLEX` on rationals.

This is axiom 37 in [PDL:9.4],
and essentially axiom `REALPART-COMPLEX` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomRealpartComplex : Term :=
  callImplies (Term.and [callRationalp varX,
                         callRationalp varY])
              (callEqual (callRealpart (callComplex varX varY))
                         varX)

----------------------------------------

/--
Imaginary part of `COMPLEX` on rationals.

This is axiom 38 in [PDL:9.4],
and essentially axiom `IMAGPART-COMPLEX` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomImagpartComplex : Term :=
  callImplies (Term.and [callRationalp varX,
                         callRationalp varY])
              (callEqual (callImagpart (callComplex varX varY))
                         varY)

----------------------------------------

/--
Non-negativity of squares of rationals.

This is axiom 39 in [PDL:9.4],
while axiom `NONNEGATIVE-PRODUCT` in [impl]
also has the conjunct `(REAL/RATIONALP (* X X))` in the conclusion
(and uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomNonnegativeProduct : Term :=
  callImplies (callRationalp varX)
              (.leq constZero (.mul [varX, varX]))

----------------------------------------

/--
Integrality of zero.

This is axiom 40 in [PDL:9.4],
and axiom `INTEGER-0` in [impl].
-/
def axiomInteger0 : Term :=
  callIntegerp constZero

----------------------------------------

/--
Integrality of one.

This is axiom 41 in [PDL:9.4].
It has no corresponding axiom in [impl],
where `INTEGER-1` is a theorem.
-/
def axiomInteger1 : Term :=
  callIntegerp constOne

----------------------------------------

/--
Ordering of zero and one.

This is axiom 42 in [PDL:9.4].
It has no corresponding axiom in [impl],
where this inequality is built into type sets.
-/
def axiom0LessThan1 : Term :=
  callLessThan constZero constOne

----------------------------------------

/--
Closure of integers under successor and predecessor.

This is axiom 43 in [PDL:9.4],
and axiom `INTEGER-STEP` in [impl].
-/
def axiomIntegerStep : Term :=
  callImplies (callIntegerp varX)
              (Term.and [callIntegerp (.add [varX, constOne]),
                         callIntegerp (.add [varX, .int (-1)])])

----------------------------------------

/--
Numerators and denominators of rationals in lowest terms.

This is axiom 44 in [PDL:9.4],
and axiom `LOWEST-TERMS` in [impl].
-/
def axiomLowestTerms : Term :=
  callImplies (Term.and [callIntegerp varN,
                         callRationalp varX,
                         callIntegerp varR,
                         callIntegerp varQ,
                         callLessThan constZero varN,
                         callEqual (callNumerator varX) (.mul [varN, varR]),
                         callEqual (callDenominator varX) (.mul [varN, varQ])])
              (callEqual varN constOne)

----------------------------------------

/--
Type of `CONS`.

This is axiom 45 in [PDL:9.5],
and axiom `CONSP-CONS` in [impl].
-/
def axiomConspCons : Term :=
  callConsp (callCons varX varY)

----------------------------------------

/--
Reconstruction of pairs from their components.

This is axiom 46 in [PDL:9.5],
and axiom `CAR-CDR-ELIM` in [impl].
-/
def axiomCarCdrElim : Term :=
  callImplies (callConsp varX)
              (callEqual (callCons (callCar varX) (callCdr varX))
                         varX)

----------------------------------------

/--
First component of a pair.

This is axiom 47 in [PDL:9.5],
and axiom `CAR-CONS` in [impl].
-/
def axiomCarCons : Term :=
  callEqual (callCar (callCons varX varY)) varX

----------------------------------------

/--
Second component of a pair.

This is axiom 48 in [PDL:9.5],
and axiom `CDR-CONS` in [impl].
-/
def axiomCdrCons : Term :=
  callEqual (callCdr (callCons varX varY)) varY

----------------------------------------

/--
Type of `CHAR-CODE`.

This is axiom 49 in [PDL:9.6],
while [impl] has two axioms:
`NATP-CHAR-CODE`, which corresponds to the first two conjuncts;
and `CHAR-CODE-LINEAR`, which corresponds to the last conjunct.
-/
def axiomCharCodeType : Term :=
  Term.and [callIntegerp (callCharCode varX),
            .leq constZero (callCharCode varX),
            callLessThan (callCharCode varX) (.nat 256)]

----------------------------------------

/--
Type of `CODE-CHAR`.

This is axiom 50 in [PDL:9.6],
and axiom `CODE-CHAR-TYPE` in [impl].
-/
def axiomCodeCharType : Term :=
  callCharacterp (callCodeChar varN)

----------------------------------------

/--
Inversion of `CHAR-CODE` by `CODE-CHAR`.

This is axiom 51 in [PDL:9.6],
and axiom `CODE-CHAR-CHAR-CODE-IS-IDENTITY` in [impl].
-/
def axiomCodeCharCharCodeIsIdentity : Term :=
  callImplies (callCharacterp varC)
              (callEqual (callCodeChar (callCharCode varC)) varC)

----------------------------------------

/--
Inversion of `CODE-CHAR` by `CHAR-CODE`.

This is axiom 52 in [PDL:9.6],
and axiom `CHAR-CODE-CODE-CHAR-IS-IDENTITY` in [impl].
-/
def axiomCharCodeCodeCharIsIdentity : Term :=
  callImplies (Term.and [callIntegerp varN,
                         .leq constZero varN,
                         callLessThan varN (.nat 256)])
              (callEqual (callCharCode (callCodeChar varN)) varN)

----------------------------------------

/--
Conversion of character lists to strings and back.

This is axiom 54 in [PDL:9.6],
and axiom `COERCE-INVERSE-1` in [impl].
-/
def axiomCoerceInverse1 : Term :=
  callImplies (callCharacterListp varX)
              (callEqual (callCoerce (callCoerce varX constString) symList)
                         varX)

----------------------------------------

/--
Conversion of strings to character lists and back.

This is axiom 55 in [PDL:9.6],
and axiom `COERCE-INVERSE-2` in [impl].
-/
def axiomCoerceInverse2 : Term :=
  callImplies (callStringp varX)
              (callEqual (callCoerce (callCoerce varX symList) constString)
                         varX)

----------------------------------------

/--
Type of `COERCE` to strings.

This is axiom 56 in [PDL:9.6],
and axiom `STRINGP-COERCE-TO-STRING` in [impl].
-/
def axiomStringpCoerceToString : Term :=
  callStringp (callCoerce varX constString)

----------------------------------------

/--
Type of `COERCE` to lists.

This is axiom 57 in [PDL:9.6],
and essentially axiom `CHARACTER-LISTP-COERCE` in [impl]
(except that the latter uses the variable `STR` instead of `X`).
-/
def axiomCharacterListpCoerce : Term :=
  callCharacterListp (callCoerce varX symList)

----------------------------------------

/--
Package names of the package witnesses.

This corresponds to the even-numbered conjuncts of axiom 58 in [PDL:9.7],
which are about the witness constants of the built-in packages:
[impl] now has `PKG-WITNESS`;
it has evolved since [PDL] was written.
This is axiom `SYMBOL-PACKAGE-NAME-PKG-WITNESS-NAME` in [impl].
-/
def axiomSymbolPackageNamePkgWitnessName : Term :=
  callEqual (callSymbolPackageName (callPkgWitness varPkgName))
            (callIf (Term.and [callStringp varPkgName,
                               callNot (callEqual varPkgName
                                                  (.stringAscii ""))])
                    varPkgName
                    (.stringAscii "ACL2"))

----------------------------------------

/--
Names of the package witnesses.

This corresponds to the odd-numbered conjuncts of axiom 58 in [PDL:9.7],
which are about the witness constants of the built-in packages:
[impl] now has `PKG-WITNESS`;
it has evolved since [PDL] was written.
This is essentially axiom `SYMBOL-NAME-PKG-WITNESS` in [impl]
(except that the latter uses
the named constant `*PKG-WITNESS-NAME*`).
-/
def axiomSymbolNamePkgWitness : Term :=
  callEqual (callSymbolName (callPkgWitness varPkgName))
            (.stringAscii "ACL2-PKG-WITNESS")

----------------------------------------

/--
Link between the `NIL` logic constant
and the `NIL` quoted constant abbreviation.

This corresponds to the first conjunct of axiom 59 in [PDL:9.7],
which uses the witness constant of the `LISP` package:
[impl] now has `PKG-WITNESS` and the `COMMON-LISP` package;
it has evolved since [PDL] was written.
This axiom is related to axiom `NIL-IS-NOT-CIRCULAR` in [impl],
which uses the symbol `STRING` instead of the package witness.
-/
def axiomNilSymbol : Term :=
  callEqual constNil symNil

----------------------------------------

/--
Link between the `STRING` logic constant
and the `STRING` quoted constant abbreviation.

This corresponds to the second conjunct of axiom 59 in [PDL:9.7],
which uses the witness constant of the `LISP` package:
[impl] now has `PKG-WITNESS` and the `COMMON-LISP` package;
it has evolved since [PDL] was written.
This axiom is related to axiom `STRING-IS-NOT-CIRCULAR` in [impl],
which uses `(INTERN-IN-PACKAGE-OF-SYMBOL 0 0)`
instead of the package witness.
-/
def axiomStringSymbol : Term :=
  callEqual constString symString

----------------------------------------

/--
Type of `SYMBOL-NAME`.

This is the first conjunct of axiom 60 in [PDL:9.7],
and axiom `STRINGP-SYMBOL-NAME` in [impl].
-/
def axiomStringpSymbolName : Term :=
  callStringp (callSymbolName varX)

----------------------------------------

/--
Type of `SYMBOL-PACKAGE-NAME`.

This is the second conjunct of axiom 60 in [PDL:9.7],
and axiom `STRINGP-SYMBOL-PACKAGE-NAME` in [impl].
-/
def axiomStringpSymbolPackageName : Term :=
  callStringp (callSymbolPackageName varX)

----------------------------------------

/--
Type of `INTERN-IN-PACKAGE-OF-SYMBOL`.

This is axiom 61 in [PDL:9.7],
and axiom `SYMBOLP-INTERN-IN-PACKAGE-OF-SYMBOL` in [impl].
-/
def axiomSymbolpInternInPackageOfSymbol : Term :=
  callSymbolp (callInternInPackageOfSymbol varX varY)

----------------------------------------

/--
Reconstruction of symbols from their names and packages.

This is axiom 62 in [PDL:9.7],
and axiom `INTERN-IN-PACKAGE-OF-SYMBOL-SYMBOL-NAME` in [impl].
-/
def axiomInternInPackageOfSymbolSymbolName : Term :=
  callImplies (Term.and [callSymbolp varX,
                         callEqual (callSymbolPackageName varX)
                                   (callSymbolPackageName varY)])
              (callEqual (callInternInPackageOfSymbol (callSymbolName varX)
                                                      varY)
                         varX)

----------------------------------------

/--
Names of interned symbols.

This is axiom 63 in [PDL:9.7],
and essentially axiom `SYMBOL-NAME-INTERN-IN-PACKAGE-OF-SYMBOL`
in [impl]
(except that the latter uses the variables `S` and `ANY-SYMBOL`
instead of `X` and `Y`).
-/
def axiomSymbolNameInternInPackageOfSymbol : Term :=
  callImplies (Term.and [callStringp varX,
                         callSymbolp varY])
              (callEqual (callSymbolName
                          (callInternInPackageOfSymbol varX varY))
                         varX)

----------------------------------------

/--
Imports of the `COMMON-LISP` package.

This is not in [PDL].
It has no corresponding axiom in [impl],
where this equality is built into evaluation.
-/
def axiomLispPackage : Term :=
  callEqual (callPkgImports (.stringAscii "COMMON-LISP"))
            constNil

----------------------------------------

/--
Imports of the `KEYWORD` package.

This is not in [PDL];
it is axiom `KEYWORD-PACKAGE` in [impl].
-/
def axiomKeywordPackage : Term :=
  callEqual (callPkgImports (.stringAscii "KEYWORD"))
            constNil

----------------------------------------

/--
Imports of the `ACL2` package.

This is not in [PDL];
it is essentially axiom `ACL2-PACKAGE` in [impl]
(except that the latter uses the named constant
`*COMMON-LISP-SYMBOLS-FROM-MAIN-LISP-PACKAGE*`).
-/
def axiomAcl2Package : Term :=
  callEqual (callPkgImports (.stringAscii "ACL2"))
            (.list (commonLispSymbolsFromMainLispPackage.map .symbol))

----------------------------------------

/--
Imports of the `ACL2-INPUT-CHANNEL` package.

This is not in [PDL];
it is axiom `ACL2-INPUT-CHANNEL-PACKAGE` in [impl].
-/
def axiomAcl2InputChannelPackage : Term :=
  callEqual (callPkgImports (.stringAscii "ACL2-INPUT-CHANNEL"))
            constNil

----------------------------------------

/--
Imports of the `ACL2-OUTPUT-CHANNEL` package.

This is not in [PDL];
it is axiom `ACL2-OUTPUT-CHANNEL-PACKAGE` in [impl].
-/
def axiomAcl2OutputChannelPackage : Term :=
  callEqual (callPkgImports (.stringAscii "ACL2-OUTPUT-CHANNEL"))
            constNil

----------------------------------------

/--
Package names of interned symbols with names not among the imports.

This is not in [PDL];
it is axiom `SYMBOL-PACKAGE-NAME-INTERN-IN-PACKAGE-OF-SYMBOL`
in [impl].
Axioms 64, 65, 67, 69, and 70 in [PDL:9.7] follow from this axiom and,
respectively,
`axiomAcl2InputChannelPackage`,
`axiomAcl2OutputChannelPackage`,
`axiomAcl2Package`,
`axiomKeywordPackage`, and
`axiomLispPackage`
(the last one with `COMMON-LISP` instead of `LISP`).
-/
def axiomSymbolPackageNameInternInPackageOfSymbol : Term :=
  callImplies (Term.and [callStringp varX,
                         callSymbolp varY,
                         callNot (callMemberSymbolName
                                  varX
                                  (callPkgImports
                                   (callSymbolPackageName varY)))])
              (callEqual (callSymbolPackageName
                          (callInternInPackageOfSymbol varX varY))
                         (callSymbolPackageName varY))

----------------------------------------

/--
Interned symbols with names among the imports.

This is not in [PDL];
it is axiom `INTERN-IN-PACKAGE-OF-SYMBOL-IS-IDENTITY` in [impl].
Axiom 68 in [PDL:9.7] follows from this axiom and `axiomAcl2Package`
(with the list of imported symbols in [impl]
instead of the one in [PDL]).
-/
def axiomInternInPackageOfSymbolIsIdentity : Term :=
  callImplies (Term.and [callStringp varX,
                         callSymbolp varY,
                         callMemberSymbolName
                          varX
                          (callPkgImports (callSymbolPackageName varY))])
              (callEqual (callInternInPackageOfSymbol varX varY)
                         (callCar
                          (callMemberSymbolName
                           varX
                           (callPkgImports (callSymbolPackageName varY)))))

----------------------------------------

/--
Completion of addition.

This is axiom 71 in [PDL:9.8],
and axiom `COMPLETION-OF-+` in [impl].
-/
def axiomCompletionOfPlus : Term :=
  callEqual (.add [varX, varY])
            (callIf (callAcl2Numberp varX)
                    (callIf (callAcl2Numberp varY)
                            (.add [varX, varY])
                            varX)
                    (callIf (callAcl2Numberp varY)
                            varY
                            constZero))

----------------------------------------

/--
Completion of multiplication.

This is axiom 72 in [PDL:9.8],
and axiom `COMPLETION-OF-*` in [impl].
-/
def axiomCompletionOfTimes : Term :=
  callEqual (.mul [varX, varY])
            (callIf (callAcl2Numberp varX)
                    (callIf (callAcl2Numberp varY)
                            (.mul [varX, varY])
                            constZero)
                    constZero)

----------------------------------------

/--
Completion of arithmetic negation.

This is axiom 73 in [PDL:9.8],
and axiom `COMPLETION-OF-UNARY-MINUS` in [impl].
-/
def axiomCompletionOfUnaryMinus : Term :=
  callEqual (.neg varX)
            (callIf (callAcl2Numberp varX)
                    (.neg varX)
                    constZero)

----------------------------------------

/--
Completion of reciprocal.

This is axiom 74 in [PDL:9.8],
and axiom `COMPLETION-OF-UNARY- /` in [impl].
(The extra space is to avoid closing the doc comment prematurely.)
-/
def axiomCompletionOfUnarySlash : Term :=
  callEqual (.inv varX)
            (callIf (Term.and [callAcl2Numberp varX,
                               callNot (callEqual varX constZero)])
                    (.inv varX)
                    constZero)

----------------------------------------

/--
Completion of less-than.

This is axiom 75 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-<` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomCompletionOfLessThan : Term :=
  callEqual
   (callLessThan varX varY)
   (callIf (Term.and [callRationalp varX,
                      callRationalp varY])
           (callLessThan varX varY)
           (Term.let
            [(acl2Sym "X1",
              callIf (callAcl2Numberp varX) varX constZero),
             (acl2Sym "Y1",
              callIf (callAcl2Numberp varY) varY constZero)]
            (Term.or [callLessThan (callRealpart varX1)
                                   (callRealpart varY1),
                      Term.and [callEqual (callRealpart varX1)
                                          (callRealpart varY1),
                                callLessThan (callImagpart varX1)
                                             (callImagpart varY1)]])))

----------------------------------------

/--
Completion of `CAR`.

This is axiom 76 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-CAR` in [impl]
(except that the latter uses `COND` instead of `IF`).
-/
def axiomCompletionOfCar : Term :=
  callEqual (callCar varX)
            (callIf (callConsp varX)
                    (callCar varX)
                    constNil)

----------------------------------------

/--
Completion of `CDR`.

This is axiom 77 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-CDR` in [impl]
(except that the latter uses `COND` instead of `IF`).
-/
def axiomCompletionOfCdr : Term :=
  callEqual (callCdr varX)
            (callIf (callConsp varX)
                    (callCdr varX)
                    constNil)

----------------------------------------

/--
Completion of `CHAR-CODE`.

This is axiom 78 in [PDL:9.8],
and axiom `COMPLETION-OF-CHAR-CODE` in [impl].
-/
def axiomCompletionOfCharCode : Term :=
  callEqual (callCharCode varX)
            (callIf (callCharacterp varX)
                    (callCharCode varX)
                    constZero)

----------------------------------------

/--
Completion of `CODE-CHAR`.

This is axiom 79 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-CODE-CHAR` in [impl]
(except that the latter uses the named constant `*NULL-CHAR*`,
whose value is `(CODE-CHAR 0)`).
-/
def axiomCompletionOfCodeChar : Term :=
  callEqual (callCodeChar varX)
            (callIf (Term.and [callIntegerp varX,
                               .geq varX constZero,
                               callLessThan varX (.nat 256)])
                    (callCodeChar varX)
                    (callCodeChar constZero))

----------------------------------------

/--
Completion of `COMPLEX`.

This is axiom 80 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-COMPLEX` in [impl]
(except that the latter uses the macro `REAL/RATIONALP`,
which abbreviates `RATIONALP` outside ACL2(r)).
-/
def axiomCompletionOfComplex : Term :=
  callEqual (callComplex varX varY)
            (callComplex (callIf (callRationalp varX)
                                 varX
                                 constZero)
                         (callIf (callRationalp varY)
                                 varY
                                 constZero))

----------------------------------------

/--
Completion of `COERCE`.

This is axiom 81 in [PDL:9.8],
and essentially axiom `COMPLETION-OF-COERCE` in [impl]
(except that the latter uses `COND`
instead of the outer `IF`).
-/
def axiomCompletionOfCoerce : Term :=
  callEqual (callCoerce varX varY)
            (callIf (callEqual varY symList)
                    (callIf (callStringp varX)
                            (callCoerce varX symList)
                            constNil)
                    (callCoerce (callMakeCharacterList varX)
                                constString))

----------------------------------------

/--
Completion of `DENOMINATOR`.

This is axiom 82 in [PDL:9.8],
and axiom `COMPLETION-OF-DENOMINATOR` in [impl].
-/
def axiomCompletionOfDenominator : Term :=
  callEqual (callDenominator varX)
            (callIf (callRationalp varX)
                    (callDenominator varX)
                    constOne)

----------------------------------------

/--
Completion of `IMAGPART`.

This is axiom 83 in [PDL:9.8],
and axiom `COMPLETION-OF-IMAGPART` in [impl].
-/
def axiomCompletionOfImagpart : Term :=
  callEqual (callImagpart varX)
            (callIf (callAcl2Numberp varX)
                    (callImagpart varX)
                    constZero)

----------------------------------------

/--
Completion of `INTERN-IN-PACKAGE-OF-SYMBOL`.

This is axiom 84 in [PDL:9.8],
and axiom `COMPLETION-OF-INTERN-IN-PACKAGE-OF-SYMBOL` in [impl].
-/
def axiomCompletionOfInternInPackageOfSymbol : Term :=
  callEqual (callInternInPackageOfSymbol varX varY)
            (callIf (Term.and [callStringp varX,
                               callSymbolp varY])
                    (callInternInPackageOfSymbol varX varY)
                    constNil)

----------------------------------------

/--
Completion of `NUMERATOR`.

This is axiom 85 in [PDL:9.8],
and axiom `COMPLETION-OF-NUMERATOR` in [impl].
-/
def axiomCompletionOfNumerator : Term :=
  callEqual (callNumerator varX)
            (callIf (callRationalp varX)
                    (callNumerator varX)
                    constZero)

----------------------------------------

/--
Completion of `REALPART`.

This is axiom 86 in [PDL:9.8],
and axiom `COMPLETION-OF-REALPART` in [impl].
-/
def axiomCompletionOfRealpart : Term :=
  callEqual (callRealpart varX)
            (callIf (callAcl2Numberp varX)
                    (callRealpart varX)
                    constZero)

----------------------------------------

/--
Completion of `SYMBOL-NAME`.

This is axiom 87 in [PDL:9.8],
and axiom `COMPLETION-OF-SYMBOL-NAME` in [impl].
-/
def axiomCompletionOfSymbolName : Term :=
  callEqual (callSymbolName varX)
            (callIf (callSymbolp varX)
                    (callSymbolName varX)
                    (.stringAscii ""))

----------------------------------------

/--
Completion of `SYMBOL-PACKAGE-NAME`.

This is axiom 88 in [PDL:9.8],
and axiom `COMPLETION-OF-SYMBOL-PACKAGE-NAME` in [impl].
-/
def axiomCompletionOfSymbolPackageName : Term :=
  callEqual (callSymbolPackageName varX)
            (callIf (callSymbolp varX)
                    (callSymbolPackageName varX)
                    (.stringAscii ""))

----------------------------------------

/--
Type of `ACL2-COUNT`.

This is axiom 95 in [PDL:10.1].
It has no corresponding axiom in [impl],
where this fact is the type prescription of `ACL2-COUNT`.
-/
def axiomAcl2CountType : Term :=
  Term.and [callIntegerp (callAcl2Count varX),
            .leq constZero (callAcl2Count varX)]

----------------------------------------

/--
Completion of `PKG-IMPORTS`.

This is not in [PDL];
it is axiom `COMPLETION-OF-PKG-IMPORTS` in [impl].
-/
def axiomCompletionOfPkgImports : Term :=
  callEqual (callPkgImports varX)
            (callIf (callStringp varX)
                    (callPkgImports varX)
                    constNil)

----------------------------------------

/--
Type of `PKG-IMPORTS`.

This is not in [PDL];
it is axiom `SYMBOL-LISTP-PKG-IMPORTS` in [impl].
-/
def axiomSymbolListpPkgImports : Term :=
  callSymbolListp (callPkgImports varPkg)

----------------------------------------

/--
Absence of duplicates in the imports of packages.

This is not in [PDL];
it is essentially axiom `NO-DUPLICATESP-EQ-PKG-IMPORTS` in [impl]
(except that the latter uses the macro `NO-DUPLICATESP-EQ`,
which is logically `NO-DUPLICATESP-EQUAL`).
-/
def axiomNoDuplicatespEqPkgImports : Term :=
  callNoDuplicatespEqual (callPkgImports varPkg)

----------------------------------------

/--
Type of `PKG-WITNESS`.

This is not in [PDL];
it is axiom `SYMBOLP-PKG-WITNESS` in [impl].
-/
def axiomSymbolpPkgWitness : Term :=
  callSymbolp (callPkgWitness varX)

----------------------------------------

/--
Boolean-valuedness of `BAD-ATOM<=`.

This is not in [PDL];
it is axiom `BOOLEANP-BAD-ATOM<=` in [impl].
-/
def axiomBooleanpBadAtomLeq : Term :=
  Term.or [callEqual (callBadAtomLeq varX varY) symT,
           callEqual (callBadAtomLeq varX varY) constNil]

----------------------------------------

/--
Antisymmetry of `BAD-ATOM<=` on bad atoms.

This is not in [PDL];
it is axiom `BAD-ATOM<=-ANTISYMMETRIC` in [impl].
-/
def axiomBadAtomLeqAntisymmetric : Term :=
  callImplies (Term.and [callBadAtom varX,
                         callBadAtom varY,
                         callBadAtomLeq varX varY,
                         callBadAtomLeq varY varX])
              (callEqual varX varY)

----------------------------------------

/--
Transitivity of `BAD-ATOM<=` on bad atoms.

This is not in [PDL];
it is axiom `BAD-ATOM<=-TRANSITIVE` in [impl].
-/
def axiomBadAtomLeqTransitive : Term :=
  callImplies (Term.and [callBadAtomLeq varX varY,
                         callBadAtomLeq varY varZ,
                         callBadAtom varX,
                         callBadAtom varY,
                         callBadAtom varZ])
              (callBadAtomLeq varX varZ)

----------------------------------------

/--
Totality of `BAD-ATOM<=` on bad atoms.

This is not in [PDL];
it is axiom `BAD-ATOM<=-TOTAL` in [impl].
-/
def axiomBadAtomLeqTotal : Term :=
  callImplies (Term.and [callBadAtom varX,
                         callBadAtom varY])
              (Term.or [callBadAtomLeq varX varY,
                        callBadAtomLeq varY varX])

----------------------------------------

/--
Set of all the axioms expressed as terms.
-/
def termAxioms : Finset Term :=
  {axiomBooleanpComplexRationalp,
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
   axiomBadAtomLeqTotal}
