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
# Signatures in the ACL2 Logic

The notion of signature corresponds to that of arity table in [PDL:2]:
it says how many arguments each function has.

We formalize signatures,
and we define the conditions under which terms and formulas
are well-formed with respect to a signature.
We also define the signature for the built-in functions
mentioned in the axioms and inference rules.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Signatures
-/

/--
Signatures (i.e. arity tables [PDL:2]).

We use finite maps from symbols to natural numbers,
where the natural numbers are the arities.
-/
abbrev Sig := Finmap (fun _ : Symbol => Nat)

--------------------------------------------------------------------------------

/-!
## Well-formedness of Terms and Formulas
-/

/--
Well-formedness of a term with respect to a signature.

Variables and constants are always well-formed.

A function call is well-formed iff
the function is in the signature,
the number of arguments matches the arity,
and the arguments are recursively well-formed.
-/
def Term.wellFormed (t : Term) (sig : Sig) : Bool :=
  match t with
  | var _ => true
  | const _ => true
  | call f args =>
    match sig.lookup f with
    | some n => args.length = n ∧
                args.attach.all (fun ⟨arg, _⟩ => arg.wellFormed sig)
    | none => false

/--
Well-formedness of a formula with respect to a signature.

A formula is well-formed iff all its terms are well-formed.
-/
def Formula.wellFormed (φ : Formula) (sig : Sig) : Bool :=
  match φ with
  | eq lhs rhs => lhs.wellFormed sig ∧ rhs.wellFormed sig
  | not arg => arg.wellFormed sig
  | or arg1 arg2 => arg1.wellFormed sig ∧ arg2.wellFormed sig

--------------------------------------------------------------------------------

-- TODO: initial signature (for built-in functions)
