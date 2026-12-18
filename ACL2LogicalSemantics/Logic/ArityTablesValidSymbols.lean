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
Here we define this symbol validity notion applied to arity tables,
and we prove that the initial arity table has valid symbols
in the initial package system.

We also prove that, given an arity table with valid symbols,
terms, formulas, and substitutions with valid arities
have valid symbols if they have valid variable symbols.
That is, valid arities ensure valid function symbols,
so that only the variable symbols remain to be checked.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in Arity Tables
-/

/-- Validity of the symbols in an arity table. -/
def ArityTable.HasValidSymbols
    (arities : ArityTable) (pkgsys : PackageSystem) : Prop :=
  ∀ f ∈ arities, f.IsValid pkgsys

----------------------------------------

/--
The initial arity table has valid symbols in the initial package system.

The theorem is proved by evaluation in Lean's kernel,
which checks the validity of each function symbol in the table.
-/
theorem ArityTable.validSymbols_initialArityTable :
    initialArityTable.HasValidSymbols initialPackageSystem := by
  unfold ArityTable.HasValidSymbols
  decide +kernel

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in Terms, Formulas, and Substitutions
-/

/--
A term with valid arities, in an arity table with valid symbols,
has valid symbols if it has valid variable symbols.

The function symbols of the term are valid
because they are in the arity table.
-/
theorem Term.validSymbols_of_validArities
    {t : Term} {arities : ArityTable} {pkgsys : PackageSystem}
    (harities : arities.HasValidSymbols pkgsys)
    (ht : t.HasValidArities arities)
    (hvars : t.HasValidVariableSymbols pkgsys) :
    t.HasValidSymbols pkgsys := by
  induction t using Term.HasValidArities.induct with
  | case1 v =>
    simp only [Term.HasValidSymbols, Term.HasValidVariableSymbols] at hvars ⊢
    exact hvars
  | case2 c => simp [Term.HasValidSymbols]
  | case3 f args ih =>
    simp only [Term.HasValidArities] at ht
    simp only [Term.HasValidVariableSymbols] at hvars
    simp only [Term.HasValidSymbols]
    exact ⟨harities f (Finmap.mem_of_lookup_eq_some ht.1),
           fun arg harg => ih arg harg (ht.2 arg harg) (hvars arg harg)⟩

/--
A formula with valid arities, in an arity table with valid symbols,
has valid symbols if it has valid variable symbols.
-/
theorem Formula.validSymbols_of_validArities
    {φ : Formula} {arities : ArityTable} {pkgsys : PackageSystem}
    (harities : arities.HasValidSymbols pkgsys)
    (hφ : φ.HasValidArities arities)
    (hvars : φ.HasValidVariableSymbols pkgsys) :
    φ.HasValidSymbols pkgsys := by
  induction φ with
  | eq lhs rhs =>
    exact ⟨Term.validSymbols_of_validArities harities hφ.1 hvars.1,
           Term.validSymbols_of_validArities harities hφ.2 hvars.2⟩
  | not arg ih => exact ih hφ hvars
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 hφ.1 hvars.1, ih2 hφ.2 hvars.2⟩

/--
A substitution with valid arities, in an arity table with valid symbols,
has valid symbols if it has valid variable symbols.
-/
theorem Substitution.validSymbols_of_validArities
    {σ : Substitution} {arities : ArityTable} {pkgsys : PackageSystem}
    (harities : arities.HasValidSymbols pkgsys)
    (hσ : σ.HasValidArities arities)
    (hvars : σ.HasValidVariableSymbols pkgsys) :
    σ.HasValidSymbols pkgsys := by
  intro v t h
  exact ⟨(hvars v t h).1,
         Term.validSymbols_of_validArities harities (hσ v t h) (hvars v t h).2⟩
