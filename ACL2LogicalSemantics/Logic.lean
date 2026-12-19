/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Syntax
import ACL2LogicalSemantics.Logic.Variables
import ACL2LogicalSemantics.Logic.Substitutions
import ACL2LogicalSemantics.Logic.Abbreviations
import ACL2LogicalSemantics.Logic.CommonLispSymbols
import ACL2LogicalSemantics.Logic.Axioms
import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.PackageSystems
import ACL2LogicalSemantics.Logic.ArityTables
import ACL2LogicalSemantics.Logic.ArityTablesValidSymbols
import ACL2LogicalSemantics.Logic.ProvabilityWithAritiesAndPackages
import ACL2LogicalSemantics.Logic.AbbreviationsValidArities
import ACL2LogicalSemantics.Logic.AxiomsValidArities
import ACL2LogicalSemantics.Logic.ProvabilityValidArities
import ACL2LogicalSemantics.Logic.AbbreviationsValidVariableSymbols
import ACL2LogicalSemantics.Logic.AxiomsValidSymbols
import ACL2LogicalSemantics.Logic.ProvabilityValidSymbols
import ACL2LogicalSemantics.Logic.Histories
import ACL2LogicalSemantics.Logic.Admissibility

--------------------------------------------------------------------------------

/-!
# A Definition of the Logic of ACL2

The logic is the core of the ACL2 logical semantics,
but the latter also includes
linking the logic to the ACL2 concrete syntax,
which we plan to do after we have formalized the logic,
which is currently work in progress.
-/
