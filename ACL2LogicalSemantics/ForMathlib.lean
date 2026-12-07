/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import Mathlib.Data.String.Defs

--------------------------------------------------------------------------------

/-!
# Mathlib Extensions

These are candidate additions to Mathlib.
-/

/-- A digit character is an ASCII character. -/
theorem Char.isAscii_of_isDigit {c : Char} (h : c.isDigit) : c.isAscii := by
  grind [Char.isDigit, Char.isAscii, Char.toNat]
