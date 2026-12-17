/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Syntax
import ACL2LogicalSemantics.Logic.ArityTables

--------------------------------------------------------------------------------

/-!
# Histories in the ACL2 Logic

A history is a finite sequence of events [PDL:2],
with respect to which the admissibility of new events is defined.
We start by formalizing one kind of event and its handling,
and then we will add more kinds of events.

A history determines an arity table (see `ArityTables.lean`):
starting with the initial arity table `initialArityTable`,
each event in the history may extend the arity table,
provided that the extension is compatible with the previous arity table.
This compatibility is ensured via the admissibility conditions on events.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Events
-/

/--
Events [PDL:2].

We start with only one kind of event, namely the addition of an axiom.

We will add more events later.
-/
inductive Event where
  | axiom (φ : Formula)
  -- TODO: add more
deriving DecidableEq

/--
Extend an arity table according to an event.

This returns `none` if the event provides an incompatible extension.

For now this just returns the same arity table,
because the only kind of event that we model is the addition of an axiom,
which does not extend the arity table.
-/
def Event.extendArityTable
    (e : Event) (arities : ArityTable) : Option ArityTable :=
  match e with
  | .axiom _ => some arities
  -- TODO: handle more events

--------------------------------------------------------------------------------

/-!
## Histories
-/

/--
Histories [PDL:2].

A history is a finite sequence of events, in chronological order.

Similarly to our definition of terms and formulas,
this definition of history does not include
any requirements on the admissibility of events,
which [PDL] includes;
these will be formalized separately.
-/
inductive History where
  | empty
  | extend (hist : History) (event : Event)
deriving DecidableEq

/--
Arity table determined by a history.

The empty history determines the initial arity table.
Each event may extend the arity table.
-/
def History.arityTable (hist : History) : Option ArityTable :=
  match hist with
  | empty => some initialArityTable
  | extend hist event => hist.arityTable.bind event.extendArityTable
