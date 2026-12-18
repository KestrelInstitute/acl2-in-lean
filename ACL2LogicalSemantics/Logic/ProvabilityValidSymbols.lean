/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Provability
import ACL2LogicalSemantics.Logic.PackageSystems
import ACL2LogicalSemantics.Logic.ArityTablesValidSymbols
import ACL2LogicalSemantics.Logic.ProvabilityWithAritiesAndPackages
import ACL2LogicalSemantics.Logic.ProvabilityValidArities
import ACL2LogicalSemantics.Logic.AbbreviationsValidVariableSymbols
import ACL2LogicalSemantics.Logic.AxiomsValidSymbols

--------------------------------------------------------------------------------

/-!
# Symbol Validity and Provability in the ACL2 Logic

We prove that the theorems of the provability predicate `IsTheoremIn`,
defined in `ProvabilityWithAritiesAndPackages.lean`,
have valid variable symbols if the axioms have valid variable symbols
and the package system includes the initial package system.
Then we prove that they have valid symbols if, in addition,
the conditions for the validity of their arities hold
(see `ProvabilityValidArities.lean`)
and the arity table has valid symbols.

To support the main proof of variable symbol validity for theorems,
we also prove some variable symbol validity properties of
the equality and induction formulas used in the definition of provability.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Validity of Variable Symbols in the Formulas of Equality Axioms for Functions

The formula of an equality axiom for a function of arity `n`
has the variables `X1`, ..., `Xn`, `Y1`, ..., `Yn` in the `ACL2` package.
These are valid symbols in the initial package system,
because the `ACL2` package imports no symbol
whose name starts with `X` or `Y` followed by a digit.
-/

/--
No symbol imported by the `ACL2` package has a name
that starts with `X` or `Y` followed by a digit.

The names are the UTF-8 encodings of strings:
the theorem checks the first two bytes of each name.
The theorem is proved by evaluation in Lean's kernel.
-/
theorem acl2Package_imports_no_X_Y_digit :
    ∀ bytes ∈ acl2Package.imports.map (·.name),
      (bytes.take 1 = ['X'.toUInt8] ∨ bytes.take 1 = ['Y'.toUInt8]) →
      ∀ b ∈ (bytes.drop 1).take 1, ¬ ('0'.toUInt8 ≤ b ∧ b ≤ '9'.toUInt8) := by
  decide +kernel

/--
The variables `Xi` and `Yi` in the `ACL2` package, for every `i`,
have valid variable symbols in the initial package system.

The UTF-8 encoding of the name of the variable
starts with the code of `X` or `Y`, followed by the code of a digit,
so that `acl2Package_imports_no_X_Y_digit` applies.
-/
theorem Term.validVariableSymbols_varNameNum_X_Y
    (name : String) (i : Nat) (namePrf)
    (hname : name = "X" ∨ name = "Y") :
    (varNameNum name i namePrf).HasValidVariableSymbols
      initialPackageSystem := by
  -- The name consists of one byte, the code of `X` or `Y`.
  obtain ⟨c, hc, hnameBytes⟩ :
      ∃ c, (c = 'X' ∨ c = 'Y') ∧
           name.toByteArray.data.toList = [c.toUInt8] := by
    rcases hname with rfl | rfl
    · exact ⟨'X', by simp, by decide⟩
    · exact ⟨'Y', by simp, by decide⟩
  -- The decimal representation of `i` starts with a digit `d`,
  -- whose code is one byte.
  obtain ⟨d, ds, hdigits⟩ :=
    List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (b := 10) (n := i))
  have hdigit : d.isDigit :=
    Nat.isDigit_of_mem_toDigits (b := 10) (n := i) (by decide) (by decide)
      (by simp [hdigits])
  have hval : 48 ≤ d.val.toNat ∧ d.val.toNat ≤ 57 := by
    have h0 : '0'.val.toNat = 48 := rfl
    have h9 : '9'.val.toNat = 57 := rfl
    simpa [Char.isDigit, UInt32.le_iff_toNat_le, h0, h9] using hdigit
  have hsize : d.utf8Size = 1 := by
    rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
    exact Nat.le_trans hval.2 (by decide)
  have hbyte : '0'.toUInt8 ≤ d.toUInt8 ∧ d.toUInt8 ≤ '9'.toUInt8 := by
    have h : d.toUInt8.toNat = d.val.toNat % 256 := rfl
    have h0 : '0'.toUInt8.toNat = 48 := rfl
    have h9 : '9'.toUInt8.toNat = 57 := rfl
    simp only [UInt8.le_iff_toNat_le, h, h0, h9]
    omega
  -- So the name of the variable starts with
  -- the code of `X` or `Y` followed by the code of `d`.
  have hbytes :
      (name ++ i.repr).toUTF8.data.toList =
        c.toUInt8 :: d.toUInt8 :: ds.utf8Encode.data.toList := by
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_append,
        Nat.repr_eq_ofList_toDigits, String.toByteArray_ofList, hdigits,
        List.utf8Encode_cons, List.utf8Encode_singleton,
        String.utf8EncodeChar_eq_singleton hsize]
    simp [hnameBytes]
  simp only [varNameNum, Term.validVariableSymbols_var]
  refine ⟨acl2Package, by simp [initialPackageSystem], rfl, fun hmem => ?_⟩
  change (name ++ i.repr).toUTF8.data.toList ∈ _ at hmem
  rw [hbytes] at hmem
  refine acl2Package_imports_no_X_Y_digit _ hmem ?_ d.toUInt8 (by simp) hbyte
  rcases hc with rfl | rfl <;> simp

/--
The formula of an equality axiom for a function
has valid variable symbols in the initial package system,
for every function symbol and arity.
-/
theorem Formula.validVariableSymbols_axiomSchemaEqualityForFunctions
    (f : Symbol) (n : Nat) :
    (axiomSchemaEqualityForFunctions f n).HasValidVariableSymbols
      initialPackageSystem := by
  simp [axiomSchemaEqualityForFunctions, Term.HasValidVariableSymbols,
        Term.validVariableSymbols_varNameNum_X_Y]

--------------------------------------------------------------------------------

/-!
## Validity of Variable Symbols in the Induction Formulas

These theorems hold for every package system.
-/

/--
Validity of the variable symbols in
the formula for the base case of induction.
-/
@[simp]
theorem Formula.validVariableSymbols_inductionBase
    (p : Term) (qs : List Term) (pkgsys : PackageSystem) :
    (inductionBase p qs).HasValidVariableSymbols pkgsys ↔
    p.HasValidVariableSymbols pkgsys ∧
    ∀ q ∈ qs, q.HasValidVariableSymbols pkgsys := by
  simp [inductionBase, and_comm]

/--
If the formula for the base case of induction has valid variable symbols,
so does the term `p` that the induction rule derives,
because `p` is an argument of a function call in the formula.
-/
theorem Term.validVariableSymbols_of_validVariableSymbols_inductionBase
    {p : Term} {qs : List Term} {pkgsys : PackageSystem}
    (h : (inductionBase p qs).HasValidVariableSymbols pkgsys) :
    p.HasValidVariableSymbols pkgsys := by
  simp only [inductionBase,
             callImplies,
             Formula.validVariableSymbols_neq,
             Term.HasValidVariableSymbols] at h
  exact h.1 p (by simp)

/--
The formula for an induction step has valid variable symbols
if its terms and its substitutions have valid variable symbols.

The converse does not hold,
because a substitution may map to a term with invalid variable symbols
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validVariableSymbols_inductionStep
    {p q : Term} {σs : List Substitution} {pkgsys : PackageSystem}
    (hp : p.HasValidVariableSymbols pkgsys)
    (hq : q.HasValidVariableSymbols pkgsys)
    (hσs : ∀ σ ∈ σs, σ.HasValidVariableSymbols pkgsys) :
    (inductionStep p q σs).HasValidVariableSymbols pkgsys := by
  simp only [inductionStep, Formula.validVariableSymbols_neq,
             Term.validVariableSymbols_callImplies,
             Term.validVariableSymbols_and, Term.validVariableSymbols_const,
             and_true, List.forall_mem_cons, List.mem_map,
             forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨⟨hq, fun σ hσ => Term.validVariableSymbols_subst hp (hσs σ hσ)⟩, hp⟩

/--
The formulas for the induction steps have valid variable symbols
if their terms and their substitutions have valid variable symbols.
-/
theorem Formula.validVariableSymbols_of_mem_inductionSteps
    {p : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    {pkgsys : PackageSystem}
    (hp : p.HasValidVariableSymbols pkgsys)
    (hqs : ∀ q ∈ qs, q.HasValidVariableSymbols pkgsys)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, σ.HasValidVariableSymbols pkgsys)
    (h : φ ∈ inductionSteps p qs σss lenProof) :
    φ.HasValidVariableSymbols pkgsys := by
  simp only [inductionSteps,
             ← List.map_uncurry_zip_eq_zipWith,
             List.mem_map] at h
  obtain ⟨⟨q, σs⟩, hmem, rfl⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  exact Formula.validVariableSymbols_inductionStep hp (hqs q hq) (hσss σs hσs)

/--
Validity of the variable symbols in
the formula for the ordinal condition of induction.
-/
@[simp]
theorem Formula.validVariableSymbols_inductionOrdinal
    (m : Term) (pkgsys : PackageSystem) :
    (inductionOrdinal m).HasValidVariableSymbols pkgsys ↔
    m.HasValidVariableSymbols pkgsys := by
  simp [inductionOrdinal]

/--
The formula for a measure condition of induction has valid variable symbols
if its terms and its substitution have valid variable symbols.

The converse does not hold,
because the substitution may map to a term with invalid variable symbols
a variable that does not occur in the term to which it is applied.
-/
theorem Formula.validVariableSymbols_inductionMeasure
    {m q : Term} {σ : Substitution} {pkgsys : PackageSystem}
    (hm : m.HasValidVariableSymbols pkgsys)
    (hq : q.HasValidVariableSymbols pkgsys)
    (hσ : σ.HasValidVariableSymbols pkgsys) :
    (inductionMeasure m q σ).HasValidVariableSymbols pkgsys := by
  simp [inductionMeasure, hm, hq, Term.validVariableSymbols_subst hm hσ]

/--
The formulas for the measure conditions of induction
have valid variable symbols
if their terms and their substitutions have valid variable symbols.
-/
theorem Formula.validVariableSymbols_of_mem_inductionMeasures
    {m : Term}
    {qs : List Term}
    {σss : List (List Substitution)}
    {lenProof : qs.length = σss.length}
    {φ : Formula}
    {pkgsys : PackageSystem}
    (hm : m.HasValidVariableSymbols pkgsys)
    (hqs : ∀ q ∈ qs, q.HasValidVariableSymbols pkgsys)
    (hσss : ∀ σs ∈ σss, ∀ σ ∈ σs, σ.HasValidVariableSymbols pkgsys)
    (h : φ ∈ inductionMeasures m qs σss lenProof) :
    φ.HasValidVariableSymbols pkgsys := by
  simp only [inductionMeasures, ← List.map_uncurry_zip_eq_zipWith,
             List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨⟨q, σs⟩, hmem, rfl⟩, hφ⟩ := h
  have ⟨hq, hσs⟩ := List.of_mem_zip hmem
  simp only [Function.uncurry, List.mem_map] at hφ
  obtain ⟨σ, hσ, rfl⟩ := hφ
  exact Formula.validVariableSymbols_inductionMeasure
    hm (hqs q hq) (hσss σs hσs σ hσ)

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in Theorems
-/

/--
A theorem within an arity table and a package system
has valid variable symbols,
if the axioms have valid variable symbols
and the package system includes the initial package system.

The proof is by induction on the derivation of the theorem.
The built-in axioms and the formulas of the equality axioms for functions
have valid variable symbols in the initial package system,
and thus in every package system that includes it.
-/
theorem IsTheoremIn.validVariableSymbols
    {arities : ArityTable}
    {pkgsys : PackageSystem}
    {axioms : Finset Formula}
    {φ : Formula}
    (hpkgsys : initialPackageSystem.toList ⊆ pkgsys.toList)
    (haxioms : ∀ ψ ∈ axioms, ψ.HasValidVariableSymbols pkgsys)
    (h : IsTheoremIn arities pkgsys axioms φ) :
    φ.HasValidVariableSymbols pkgsys := by
  induction h with
  | fromAxiom φ hmem => exact haxioms φ hmem
  | fromBuiltinFormulaAxiom φ hmem =>
    apply Formula.validVariableSymbols_mono hpkgsys
    exact Formula.validVariableSymbols_of_mem_formulaAxioms hmem
  | fromBuiltinTermAxiom t hmem =>
    apply Formula.validVariableSymbols_mono hpkgsys
    exact Formula.validVariableSymbols_neq_constNil_of_mem_termAxioms hmem
  | propositional φ _ hφ => exact ⟨hφ, hφ⟩
  | expansion φ1 φ2 _ hφ1 _ ih => exact ⟨hφ1, ih⟩
  | contraction φ _ ih => exact ih.1
  | associativity φ1 φ2 φ3 _ ih => exact ⟨⟨ih.1, ih.2.1⟩, ih.2.2⟩
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact ⟨ih1.2, ih2.2⟩
  | instantiation φ σ _ hσ _ ih =>
    exact Formula.validVariableSymbols_subst ih hσ
  | equalityFunc f n _ =>
    apply Formula.validVariableSymbols_mono hpkgsys
    exact Formula.validVariableSymbols_axiomSchemaEqualityForFunctions f n
  | induction p qs σss m lenProof _ _ _ _ ihBase _ _ _ =>
    refine ⟨?_, Term.validVariableSymbols_const _ _⟩
    exact Term.validVariableSymbols_of_validVariableSymbols_inductionBase ihBase

/--
A theorem within an arity table and a package system has valid symbols,
if the axioms have valid arities and valid variable symbols,
the arity table includes the initial arity table and has valid symbols,
and the package system includes the initial package system.

The theorem has valid arities (see `IsTheoremIn.validArities`)
and valid variable symbols (see `IsTheoremIn.validVariableSymbols`);
its function symbols are valid because they are in the arity table,
whose symbols are valid.
-/
theorem IsTheoremIn.validSymbols
    {arities : ArityTable}
    {pkgsys : PackageSystem}
    {axioms : Finset Formula}
    {φ : Formula}
    (harities : initialArityTable.entries ⊆ arities.entries)
    (hpkgsys : initialPackageSystem.toList ⊆ pkgsys.toList)
    (haritiesSymbols : arities.HasValidSymbols pkgsys)
    (haxiomsArities : ∀ ψ ∈ axioms, ψ.HasValidArities arities)
    (haxiomsVariableSymbols : ∀ ψ ∈ axioms, ψ.HasValidVariableSymbols pkgsys)
    (h : IsTheoremIn arities pkgsys axioms φ) :
    φ.HasValidSymbols pkgsys :=
  Formula.validSymbols_of_validArities haritiesSymbols
    (IsTheoremIn.validArities harities haxiomsArities h)
    (IsTheoremIn.validVariableSymbols hpkgsys haxiomsVariableSymbols h)
