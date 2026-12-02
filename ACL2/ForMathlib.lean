/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

import Mathlib.Data.String.Defs

theorem Char.isAscii_of_isDigit {c : Char} (h : c.isDigit) : c.isAscii := by
  grind [Char.isDigit, Char.isAscii, Char.toNat]
