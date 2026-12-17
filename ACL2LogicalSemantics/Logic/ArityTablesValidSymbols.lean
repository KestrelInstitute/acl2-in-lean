/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.PackageSystems

--------------------------------------------------------------------------------

/-!
# Symbol Validity in Arity Tables

Arity tables contain function symbols,
which must be valid according to the package system.
Here we define this symbol validity notion applied to arity tables.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-- Validity of the symbols in an arity table. -/
def ArityTable.HasValidSymbols
    (arities : ArityTable) (pkgsys : PackageSystem) : Prop :=
  ∀ f ∈ arities, f.IsValid pkgsys
