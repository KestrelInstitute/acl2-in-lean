/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Syntax

--------------------------------------------------------------------------------

/-!
# Histories in the ACL2 Logic

A history is a finite sequence of events [PDL:2],
with respect to which the admissibility of new events is defined.
We start by formalizing one kind of event and its handling,
and then we will add more kinds of events.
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
  | extend (h : History) (e : Event)
deriving DecidableEq
