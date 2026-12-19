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

----------------------------------------

/--
A nonempty list of events is admissible in a history iff
the first event is admissible in the history
and the other events are admissible in
the history extended with the first event.
-/
@[simp]
theorem Events.areAdmissible_cons
    (event : Event) (events : List Event) (hist : History) :
    Events.AreAdmissible (event :: events) hist ↔
    event.IsAdmissible hist ∧
    Events.AreAdmissible events (.extend hist event) := by
  constructor
  · intro h
    cases h with
    | cons _ _ _ hevent hevents => exact ⟨hevent, hevents⟩
  · intro ⟨hevent, hevents⟩
    exact .cons hist event events hevent hevents

/--
The history obtained by adding a list of events to a history is admissible iff
the history is admissible and the events are admissible in it.
-/
theorem History.isAdmissible_foldl_extend
    (events : List Event) (hist : History) :
    (events.foldl History.extend hist).IsAdmissible ↔
    hist.IsAdmissible ∧ Events.AreAdmissible events hist := by
  induction events generalizing hist with
  | nil => exact ⟨fun h => ⟨h, .nil hist⟩, fun h => h.1⟩
  | cons event events ih =>
    rw [List.foldl_cons, ih, Events.areAdmissible_cons]
    simp only [History.IsAdmissible, and_assoc]

/--
A history is admissible iff
its list of events is admissible in the empty history.
-/
theorem History.isAdmissible_iff_areAdmissible_toList (hist : History) :
    hist.IsAdmissible ↔ Events.AreAdmissible hist.toList .empty := by
  have h := History.isAdmissible_foldl_extend hist.toList .empty
  rw [← History.ofList, History.ofList_toList] at h
  simpa [History.IsAdmissible] using h
