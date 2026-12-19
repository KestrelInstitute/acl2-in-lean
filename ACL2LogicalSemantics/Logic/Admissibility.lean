/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Histories

--------------------------------------------------------------------------------

/-!
# Admissibility in the ACL2 Logic

[PDL:2] introduces the notion of admissibility of logical events,
whose requirements for the different events are articulated
in [PDL:8] [PDL:12] [PDL:13] [PDL:14].

Here we formalize those requirements,
together with others that in [PDL] are part of certain definitions,
but which our formalized definitions do not include.
For example, the validity of arities and symbols
is part of the syntax definition in [PDL],
but not in our formalization, which states those conditions separately.

As explained in `Histories.lean`, not all events are modeled yet.
Correspondingly, here we only formalize
the admissibility of the events that are currently modeled.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

mutual

/--
Admissibility of an event in a history.

A new axiom, which consists of a formula,
must have valid arities and valid variable symbols
with respect to the arity table and the package system of the history.
As proved in `ArityTablesValidSymbols.lean`,
these two conditions also imply the validity of the function symbols,
provided that the function symbols in the arity table are also valid
(which will be part of the admissibility requirements for
events that introduce new functions,
and which is already proved for the initial arity table).

According to [PDL:2], an axiom is always admissible.
But, as discussed in the documentation of this module,
we add the requirements that [PDL] makes part of the syntax definition.

The definition of this predicate and the one on lists of events
are currently not mutually recursive,
but they will be once we formalize the admissibility
of ACL2's encapsulation events [STD] [man:encapsulate].
-/
inductive Event.IsAdmissible : Event → History → Prop where
  | newAxiom (hist : History) (φ : Formula) :
    φ.HasValidArities hist.arityTable →
    φ.HasValidVariableSymbols hist.packageSystem →
    Event.IsAdmissible (.newAxiom φ) hist
  -- TODO: add more

/--
Admissibility of a list of events in a history.

Each event must be admissible in the history
that results from the addition of the events that precede it.
-/
inductive Events.AreAdmissible : List Event → History → Prop where
  | nil (hist : History) :
    Events.AreAdmissible [] hist
  | cons (hist : History) (event : Event) (events : List Event) :
    event.IsAdmissible hist →
    Events.AreAdmissible events (.extend hist event) →
    Events.AreAdmissible (event :: events) hist

end

----------------------------------------

/--
Admissibility of a history.

We extend the notion of admissibility
from events and lists of events to histories.
[PDL] does not have this explicit notion,
but it essentially makes it part of the definition of a history.
In our formalization, it is this separate predicate.
-/
def History.IsAdmissible (hist : History) : Prop :=
  match hist with
  | empty => True
  | extend hist' event =>
    History.IsAdmissible hist' ∧ Event.IsAdmissible event hist'
