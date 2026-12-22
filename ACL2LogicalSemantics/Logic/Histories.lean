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
We start by formalizing some kinds of event and their handling,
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

We have the following kinds of events:
- The addition of an arbitrary formula as axiom.
- The addition of a package definition.
  In [PDL:12], the import list is given as a term
  that must evaluate to a list of symbols.
  We plan to formalize that at a higher layer,
  built on top of events and their admissibility;
  here we use a list of symbols directly, via the `Package` type.

We will add more events later.
-/
inductive Event where
  | newAxiom (φ : Formula)
  | newPackage (pkg : Package)
  -- TODO: add more
deriving DecidableEq

/--
Extend a package system according to an event.

The only kind of event that actually extends the package system
is the addition of a package definition.
There is no validity check here;
that is done as part of the notion of admissibility.
-/
def Event.extendPackageSystem
    (event : Event) (pkgsys : PackageSystem) : PackageSystem :=
  match event with
  | newAxiom _ => pkgsys
  | newPackage pkg => pkgsys.extend pkg
  -- TODO: handle more events

/--
Extend an arity table according to an event.

For now this just returns the same arity table,
because the kinds of events that we currently model
do not extend the arity table.
-/
def Event.extendArityTable
    (event : Event) (arities : ArityTable) : ArityTable :=
  match event with
  | newAxiom _ => arities
  | newPackage _ => arities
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
def History.toList (hist : History) : List Event :=
  match hist with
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
Package system determined by a history.

The empty history determines the initial package system.
Each event may extend the package system.
-/
def History.packageSystem (hist : History) : PackageSystem :=
  match hist with
  | empty => initialPackageSystem
  | extend hist' event => event.extendPackageSystem hist'.packageSystem

/--
Arity table determined by a history.

The empty history determines the initial arity table.
Each event may extend the arity table.
-/
def History.arityTable (hist : History) : ArityTable :=
  match hist with
  | empty => initialArityTable
  | extend hist' event => event.extendArityTable hist'.arityTable
