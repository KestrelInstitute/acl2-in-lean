/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import Mathlib.Data.Finmap
import ACL2LogicalSemantics.Logic.Syntax

--------------------------------------------------------------------------------

/-!
# Substitutions in the Logic Syntax

Substitutions replace variables with terms in terms and formulas [PDL:4].
These are quite simple, because the logic syntax has no binders.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Substitutions
-/

/--
Substitutions [PDL:4].

These are defined in [PDL:4] as
finite sets of pairs with unique first components.
So we use finite maps from symbols to terms.
-/
abbrev Substitution := Finmap (fun _ : Symbol => Term)

--------------------------------------------------------------------------------

/-!
## Application of Substitutions
-/

/-- Apply a substitution to a term [PDL:4]. -/
def Term.subst (t : Term) (σ : Substitution) : Term :=
  match t with
  | var v => match σ.lookup v with
              | some t' => t'
              | none => var v
  | const c => const c
  | call f args => call f (args.map (fun t => Term.subst t σ))

/-- Apply a substitution to a formula [PDL:4]. -/
def Formula.subst (φ : Formula) (σ : Substitution) : Formula :=
  match φ with
  | eq lhs rhs => eq (Term.subst lhs σ) (Term.subst rhs σ)
  | not arg => not (Formula.subst arg σ)
  | or arg1 arg2 => or (Formula.subst arg1 σ) (Formula.subst arg2 σ)
