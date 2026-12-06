/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

namespace ACL2.Logic

structure Symbol where
  pack : List UInt8
  name : List UInt8
deriving DecidableEq

inductive Const where
  | zero
  | one
  | nil
  | string
deriving DecidableEq

inductive Term where
  | var (name : Symbol)
  | const (const : Const)
  | call (func : Symbol) (args : List Term)

mutual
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

inductive Formula where
  | eq (lhs : Term) (rhs : Term)
  | not (arg : Formula)
  | or (arg1 : Formula) (arg2 : Formula)
deriving DecidableEq
