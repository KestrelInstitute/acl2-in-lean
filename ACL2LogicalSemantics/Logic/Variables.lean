/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import Mathlib.Data.Finset.Basic
import ACL2LogicalSemantics.Logic.Syntax

--------------------------------------------------------------------------------

/-!
# Variables in the Logic Syntax

We define functions to return
the set of variable symbols that occur in terms and formulas.
All the variables are free, because the syntax has no binders.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-- Variables of a term. -/
def Term.variables (t : Term) : Finset Symbol :=
  match t with
  | var v => {v}
  | const _ => ∅
  | call _ args => args.foldr (fun arg vars => arg.variables ∪ vars) ∅

/-- Variables of a formula. -/
def Formula.variables (φ : Formula) : Finset Symbol :=
  match φ with
  | eq lhs rhs => lhs.variables ∪ rhs.variables
  | not arg => arg.variables
  | or arg1 arg2 => arg1.variables ∪ arg2.variables

----------------------------------------

/-- The only variable of a variable term is the variable itself. -/
@[simp]
theorem Term.variables_var (var : Symbol) :
    (Term.var var).variables = {var} := by simp [Term.variables]

/-- A constant term has no variables. -/
@[simp]
theorem Term.variables_const (const : Constant) :
    (Term.const const).variables = ∅ := by simp [Term.variables]

/-- The variables of a function call are the ones of its arguments. -/
@[simp]
theorem Term.mem_variables_call (var func : Symbol) (args : List Term) :
    var ∈ (Term.call func args).variables ↔
    ∃ arg ∈ args, var ∈ arg.variables := by
  simp only [Term.variables]
  induction args with
  | nil => simp
  | cons arg args ih => simp [ih]

/-- The variables of an equality are the ones of its two sides. -/
@[simp]
theorem Formula.variables_eq (lhs rhs : Term) :
    (Formula.eq lhs rhs).variables = lhs.variables ∪ rhs.variables :=
  rfl

/-- The variables of a negation are the ones of its argument. -/
@[simp]
theorem Formula.variables_not (arg : Formula) :
    (Formula.not arg).variables = arg.variables :=
  rfl

/-- The variables of a disjunction are the ones of its two arguments. -/
@[simp]
theorem Formula.variables_or (arg1 arg2 : Formula) :
    (Formula.or arg1 arg2).variables = arg1.variables ∪ arg2.variables :=
  rfl
