/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

/-!
# Syntax of the ACL2 Logic

We define an (abstract) syntax of the ACL2 logic.
This corresponds to
the formal terms in [PDL:4]
and the formulas in [PDL:5],
with the following modifications:

- We only consider the first four primitive formal constants in [PDL:T2],
  because [impl] now has a `pkg-witness` function [man:pkg-witness]
  that plays the role of the other constants.

- Those four constants are represented directly, without preceding `quote`s.
  The mapping from quoted constants to these logic terms
  will be defined elsewhere, as part of the ACL2 logical semantics,
  but not as part of the logic itself.
  As far as the definition of the logic is concerned,
  the `quote`s are unnecessary.

- We put no syntactic restrictions on function and variable symbols,
  because they are not needed to define the logic,
  and belong to the concrete syntax,
  which we plan to formalize as part of the ACL2 logical semantics,
  to connect the surface syntax to the logic.

- We define the syntax without reference to a history
  and thus to the arities of functions.
  In effect, as far as the definition of the ACL2 logic itself is concerned,
  all function symbols are overloaded,
  i.e. two functions with the same symbol but different arities
  are independent functions.
  Since the logic is first-order,
  functions are always applied,
  and so the arity is always explicit.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Symbols
-/

/--
Symbols [PDL:3.4].

A symbol consists of a package name and a name,
in ACL2's terminology [man:symbols] [man:symbol-package-name] [man:symbol-name].
Both names are ACL2 strings, which are isomorphic to lists of bytes
[man:strings] [man:characters].
Thus we use lists of 8-bit unsigned integers to represent
the strings that form the package and symbol names.
(Lean's strings are Unicode, so not quite isomorphic to lists of bytes.)
-/
structure Symbol where
  pkgName : List UInt8
  name : List UInt8
deriving DecidableEq

--------------------------------------------------------------------------------

/-!
## Constants
-/

/--
Constants [PDL:4].

These are called 'primitive formal constants' in [PDL:4],
but we use the shorter 'constants' in the context of the logic,
or 'logic constants' to distinguish them
from the quoted constant abbreviations.

We only include the first four in [PDL:T2],
because [impl] now has a `pkg-witness` function [man:pkg-witness]
that plays the role of the other constants in [PDL:T2].

We represent these constants directly, without the preceding quote,
because it is unnecessary in this context.
-/
inductive Constant where
  | zero
  | one
  | nil
  | string
deriving DecidableEq

--------------------------------------------------------------------------------

/-!
## Terms
-/

/--
Terms [PDL:4].

These are called 'formal terms' in [PDL:4],
but we use the shorter 'terms' in the context of the logic,
or 'logic terms' to distinguish them from
untranslated terms and translated terms [man:term].
-/
inductive Term where
  | var (name : Symbol)
  | const (const : Constant)
  | call (func : Symbol) (args : List Term)

mutual
  /-- Decidable equality for terms. -/
  def Term.decEq (t u : Term) : Decidable (t = u) :=
    match t, u with
    | var x, var y => decidable_of_iff (x = y) (by simp)
    | const c, const d => decidable_of_iff (c = d) (by simp)
    | call f ts, call g us =>
      have := Term.decEqList ts us
      decidable_of_iff (f = g ∧ ts = us) (by simp)
    | var _, const _
    | var _, call ..
    | const _, var _
    | const _, call ..
    | call .., var _
    | call .., const _ =>
      isFalse (by simp)
  /-- Decidable equality for lists of terms. -/
  def Term.decEqList (ts us : List Term) : Decidable (ts = us) :=
    match ts, us with
    | [], [] => isTrue rfl
    | t :: ts, u :: us =>
      have := Term.decEq t u
      have := Term.decEqList ts us
      decidable_of_iff (t = u ∧ ts = us) (by simp)
    | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end

instance : DecidableEq Term := Term.decEq

--------------------------------------------------------------------------------

/-!
## Formulas
-/

/--
Formulas [PDL:5].
-/
inductive Formula where
  | eq (lhs : Term) (rhs : Term)
  | not (arg : Formula)
  | or (arg1 : Formula) (arg2 : Formula)
deriving DecidableEq
