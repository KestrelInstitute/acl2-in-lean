/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

import Mathlib.Data.Finmap
import ACL2LogicalSemantics.Logic.Syntax

namespace ACL2.Logic

abbrev Subst := Finmap (fun _ : Symbol => Term)

def Term.subst (t : Term) (σ : Subst) : Term :=
  match t with
  | var v => match σ.lookup v with
              | some t' => t'
              | none => var v
  | const c => const c
  | call f args => call f (args.map (fun t => Term.subst t σ))

def Formula.subst (φ : Formula) (σ : Subst) : Formula :=
  match φ with
  | eq lhs rhs => eq (Term.subst lhs σ) (Term.subst rhs σ)
  | not arg => not (Formula.subst arg σ)
  | or arg1 arg2 => or (Formula.subst arg1 σ) (Formula.subst arg2 σ)
