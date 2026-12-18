/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Syntax
import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.PackageSystems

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

A history also determines a package system (see `PackageSystems.lean`):
starting with the initial package system `initialPackageSystem`,
each event in the history may extend the package system,
provided that the extension is compatible with the previous package system.
This compatibility is ensured via the admissibility conditions on events.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Events

We formalize events,
and how they extend the arity table and the package system.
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
    (event : Event) (arities : ArityTable) : Option ArityTable :=
  match event with
  | .axiom _ => some arities
  -- TODO: handle more events

/--
Extend a package system according to an event.

This returns `none` if the event provides an incompatible extension.

For now this just returns the same package system,
because the only kind of event that we model is the addition of an axiom,
which does not extend the package system.
-/
def Event.extendPackageSystem
    (event : Event) (pkgsys : PackageSystem) : Option PackageSystem :=
  match event with
  | .axiom _ => some pkgsys
  -- TODO: handle more events

--------------------------------------------------------------------------------

/-!
## Histories
-/

----------------------------------------

/--
Histories [PDL:2].

A history is a finite sequence of events, in chronological order.
We define this as its own datatype to facilitate recursive definitions.

Similarly to our definition of terms and formulas,
this definition of history does not include
any requirements on the admissibility of events,
which [PDL] includes;
these will be formalized separately.
-/
inductive History where
  | empty
  | extend (history : History) (event : Event)
deriving DecidableEq

/-- Turn a history into a list of events. -/
def History.toList (hist' : History) : List Event :=
  match hist' with
  | empty => []
  | extend hist' event => hist'.toList ++ [event]

/-- Turn a list of events into a history. -/
def History.ofList (events : List Event) : History :=
  events.foldl History.extend History.empty

----------------------------------------

/--
Turning a list of events into a history and back
yields the same list.
-/
@[simp]
theorem History.toList_ofList (events : List Event) :
    (History.ofList events).toList = events := by
  induction events using List.reverseRecOn with
  | nil => rfl
  | append_singleton events event ih =>
    simp only [History.ofList, History.toList,
               List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

/--
Turning a history into a list of events and back
yields the same history.
-/
@[simp]
theorem History.ofList_toList (hist : History) :
    History.ofList hist.toList = hist := by
  induction hist with
  | empty => rfl
  | extend hist event ih =>
    simp only [History.toList, History.ofList,
               List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

----------------------------------------

/--
Arity table determined by a history.

The empty history determines the initial arity table.
Each event may extend the arity table.
-/
def History.arityTable (hist : History) : Option ArityTable :=
  match hist with
  | empty => some initialArityTable
  | extend hist' event => hist'.arityTable.bind event.extendArityTable

/--
Package system determined by a history.

The empty history determines the initial package system.
Each event may extend the package system.
-/
def History.packageSystem (hist : History) : Option PackageSystem :=
  match hist with
  | empty => some initialPackageSystem
  | extend hist' event => hist'.packageSystem.bind event.extendPackageSystem
