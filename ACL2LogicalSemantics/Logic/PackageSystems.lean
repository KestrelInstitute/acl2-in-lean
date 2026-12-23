/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic.Variables
import ACL2LogicalSemantics.Logic.Substitutions
import ACL2LogicalSemantics.Logic.CommonLispSymbols

--------------------------------------------------------------------------------

/-!
# Package Systems in the ACL2 Logic

Our syntax defines symbols as unconstrained pairs of names (see `Symbol`),
which is adequate to define provability (see `Provability.lean`).
The package system associated to the history [PDL:2]
causes, in effect, some of those symbols to be non-existent.
For instance, there exists no symbol with package name `ACL2` and name `CONS`,
because the `ACL2` package imports `CONS` from the `COMMON-LISP` package,
and thus there is only a symbol with package name `COMMON-LISP` and name `CONS`.
See [PDL:3.4].

Separately we will formalize how the same symbol can be written differently,
e.g. the symbol exemplified above can be equally written as
`COMMON-LISP::CONS` and `ACL2::CONS`.
Here we just formalize
which symbols are valid given a package system,
i.e. which symbols the package system determines to exist
(e.g. the symbol with package name `COMMON-LISP` and name `CONS` is valid
but the symbol with package name `ACL2` and name `CONS` is not),
extending that notion to (the symbols in) terms, formulas, and substitutions.
The valid symbols should be exactly the ones
that can be written in the `::` notation [PDL:3.4];
we plan to prove that once that notation is formalized.

We also formalize the related notion of valid package system,
which involves the validity of symbols in the import lists,
along with additional conditions.
We define the initial package system and we prove its validity.
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Packages and Package Systems
-/

----------------------------------------

/--
Packages [PDL:3.4].

A package consists of a package name and a list of imported symbols
[PDL:2] [man:defpkg].
The name is an ACL2 string, isomorphic to a list of bytes, as in `Symbol`.
-/
structure Package where
  name : List UInt8
  imports : List Symbol
deriving DecidableEq

/--
Package systems [PDL:2].

A package system is a finite sequence of packages, in chronological order.
We define this as its own datatype to facilitate recursive definitions.
-/
inductive PackageSystem where
  | empty
  | extend (system : PackageSystem) (package : Package)
deriving DecidableEq

/-- Turn a package system into a list of packages. -/
def PackageSystem.toList (pkgsys : PackageSystem) : List Package :=
  match pkgsys with
  | empty => []
  | extend pkgsys' pkg => pkgsys'.toList ++ [pkg]

/-- Turn a list of packages into a package system. -/
def PackageSystem.ofList (pkgs : List Package) : PackageSystem :=
  pkgs.foldl PackageSystem.extend PackageSystem.empty

----------------------------------------

/--
Turning a list of packages into a package system and back
yields the same list.
-/
@[simp]
theorem PackageSystem.toList_ofList (pkgs : List Package) :
    (PackageSystem.ofList pkgs).toList = pkgs := by
  induction pkgs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pkgs pkg ih =>
    simp only [PackageSystem.ofList, PackageSystem.toList,
               List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

/--
Turning a package system into a list of packages and back
yields the same package system.
-/
@[simp]
theorem PackageSystem.ofList_toList (pkgsys : PackageSystem) :
    PackageSystem.ofList pkgsys.toList = pkgsys := by
  induction pkgsys with
  | empty => rfl
  | extend pkgsys pkg ih =>
    simp only [PackageSystem.toList, PackageSystem.ofList,
               List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

--------------------------------------------------------------------------------

/-!
## Validity of Symbols
-/

/--
Validity of symbols.

A symbol consisting of a package name `P` and a name `N` is valid iff
`P` names a package whose import list does not contain a symbol with name `N`.
If `P` does not name a package, the symbol is not valid,
because the package system does not determine whether it exists:
a package named `P`, added later, may import a symbol with name `N`.
(The logic does have symbols whose package name is `P`,
e.g. `(PKG-WITNESS P)` if `P` is a non-empty string,
according to `axiomSymbolpPkgWitness`
and `axiomSymbolPackageNamePkgWitnessName`.)
If `P` names a package whose import list contains a symbol with name `N`,
it means that that symbol, whose package name is say `Q`,
is imported into package `P`:
thus writing `P::N` refers to the same symbol as `Q::N`,
and there is no symbol consisting of package name `P` and name `N`.
The fact that `Q` is different from `P` is expressed in `Package.IsValid`.
-/
def Symbol.IsValid (sym : Symbol) (pkgsys : PackageSystem) : Prop :=
  ∃ pkg ∈ pkgsys.toList,
    pkg.name = sym.pkgName ∧
    sym.name ∉ pkg.imports.map (·.name)

/-- The validity of symbols is decidable. -/
instance (sym : Symbol) (pkgsys : PackageSystem) :
    Decidable (sym.IsValid pkgsys) := by
  unfold Symbol.IsValid
  infer_instance

----------------------------------------

/--
Monotonicity of the validity of symbols with respect to package systems.

A valid symbol remains valid when the package system is extended:
if the packages of `pkgsys1` are also packages of `pkgsys2`,
every symbol that is valid in `pkgsys1` is also valid in `pkgsys2`.
-/
theorem Symbol.isValid_mono {sym : Symbol} {pkgsys1 pkgsys2 : PackageSystem}
    (hsub : pkgsys1.toList ⊆ pkgsys2.toList)
    (h : sym.IsValid pkgsys1) :
    sym.IsValid pkgsys2 := by
  obtain ⟨pkg, hmem, hname, himports⟩ := h
  exact ⟨pkg, hsub hmem, hname, himports⟩

--------------------------------------------------------------------------------

/-!
## Validity of Packages and Package Systems
-/

----------------------------------------

/--
Validity of a package.

A package with the same name must not be already in the system,
and the import list must consist of valid symbols in the system
(prior to adding the package)
with no duplicate names among the symbols [PDL:12].
(In the example in the documentation of `Symbol.IsValid`,
this ensures that `Q` and `P` differ.)

The name of the package must not be empty [man:defpkg].
This is not stated in [PDL],
but it is actually needed there to avoid a logical inconsistency.
In [impl], the restriction is also needed to avoid logical inconsistency,
due to evaluation being used in formal proofs.
Our formalization of the logic
should not actually need this restriction for consistency
(but we have not proved that):
it would be simply the case that
a package whose name is the empty string has no symbols,
i.e. we cannot construct any term that is provably a symbol
and such that the application of `SYMBOL-PACKAGE-NAME` to the term
is provably equal to `""`.
Nonetheless, we include the restriction here,
which should let us prove that
for every symbol `s` valid in an admissible history,
`Term.symbol s` provably has the package name and the name of `s`.

None of the imported symbols can have the name `"ACL2-PKG-WITNESS"`.
This is not in [PDL], where it is not needed.
But it is in [impl] (though not in [man:defpkg]),
where it is needed because `PKG-WITNESS` must return a symbol
with `"ACL2-PKG-WITNESS"` as name
and with the argument of `PKG-WITNESS` as the package name
(assuming a non-empty package name, as required by the previous restriction):
if a symbol with that name were imported by a package,
these properties of `PKG-WITNESS` would fail for that package.
This restriction seems needed in our formalization of the logic too,
which follows [impl] in regard to `PKG-WITNESS`.
-/
def Package.IsValid (pkg : Package) (pkgsys : PackageSystem) : Prop :=
  pkg.name ≠ [] ∧
  pkg.name ∉ pkgsys.toList.map (·.name) ∧
  (pkg.imports.map (·.name)).Nodup ∧
  "ACL2-PKG-WITNESS".toUTF8.data.toList ∉ pkg.imports.map (·.name) ∧
  ∀ sym ∈ pkg.imports, sym.IsValid pkgsys

/--
Validity of a package system.

A package system is valid iff
it is empty
or it can be obtained by extending a valid package system with a valid package.
-/
def PackageSystem.IsValid (pkgsys : PackageSystem) : Prop :=
  match pkgsys with
  | empty => True
  | extend pkgsys' pkg => pkgsys'.IsValid ∧ pkg.IsValid pkgsys'

----------------------------------------

/-- A package without imports is valid if its name is non-empty and new. -/
theorem Package.isValid_of_imports_eq_nil
    {pkg : Package} {pkgsys : PackageSystem}
    (hne : pkg.name ≠ [])
    (hname : pkg.name ∉ pkgsys.toList.map (·.name))
    (himports : pkg.imports = []) :
    pkg.IsValid pkgsys := by
  simp [Package.IsValid, hne, hname, himports]

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in Terms, Formulas, and Substitutions

Besides the notion that all (i.e. both variable and function) symbols are valid,
we also introduce the notion that just the variable symbols are valid.
The reason is that the validity of the function symbols
follows from the validity of the arities
with respect to an arity table with valid symbols,
as proved in `ArityTablesValidSymbols.lean`.
-/

----------------------------------------

/--
Validity of the symbols in a term.

Every variable and function symbol must be valid.
-/
def Term.HasValidSymbols (t : Term) (pkgsys : PackageSystem) : Prop :=
  match t with
  | var v => v.IsValid pkgsys
  | const _ => True
  | call f args =>
    f.IsValid pkgsys ∧
    ∀ arg ∈ args, arg.HasValidSymbols pkgsys

/--
Validity of the symbols in a formula.

Every term must have valid symbols.
-/
def Formula.HasValidSymbols (φ : Formula) (pkgsys : PackageSystem) : Prop :=
  match φ with
  | eq lhs rhs => lhs.HasValidSymbols pkgsys ∧ rhs.HasValidSymbols pkgsys
  | not φ' => φ'.HasValidSymbols pkgsys
  | or φ1 φ2 => φ1.HasValidSymbols pkgsys ∧ φ2.HasValidSymbols pkgsys

/--
Validity of the symbols in a substitution.

Every variable in the domain must be a valid symbol,
and the terms associated with them must have valid symbols.
-/
def Substitution.HasValidSymbols
    (σ : Substitution) (pkgsys : PackageSystem) : Prop :=
  ∀ v t, σ.lookup v = some t → v.IsValid pkgsys ∧ t.HasValidSymbols pkgsys

----------------------------------------

/--
Validity of the variable symbols in a term.

Every variable symbol must be valid.
-/
def Term.HasValidVariableSymbols (t : Term) (pkgsys : PackageSystem) : Prop :=
  match t with
  | var v => v.IsValid pkgsys
  | const _ => True
  | call _ args => ∀ arg ∈ args, arg.HasValidVariableSymbols pkgsys

/--
Validity of the variable symbols in a formula.

Every term must have valid variable symbols.
-/
def Formula.HasValidVariableSymbols
    (φ : Formula) (pkgsys : PackageSystem) : Prop :=
  match φ with
  | eq lhs rhs =>
    lhs.HasValidVariableSymbols pkgsys ∧ rhs.HasValidVariableSymbols pkgsys
  | not φ' => φ'.HasValidVariableSymbols pkgsys
  | or φ1 φ2 =>
    φ1.HasValidVariableSymbols pkgsys ∧ φ2.HasValidVariableSymbols pkgsys

/--
Validity of the variable symbols in a substitution.

Every variable in the domain must be a valid symbol,
and the terms associated with them must have valid variable symbols.
-/
def Substitution.HasValidVariableSymbols
    (σ : Substitution) (pkgsys : PackageSystem) : Prop :=
  ∀ v t,
    σ.lookup v = some t → v.IsValid pkgsys ∧ t.HasValidVariableSymbols pkgsys

----------------------------------------

/-- Validity of the variable symbols in a variable. -/
@[simp]
theorem Term.validVariableSymbols_var (var : Symbol) (pkgsys : PackageSystem) :
    (Term.var var).HasValidVariableSymbols pkgsys ↔ var.IsValid pkgsys := by
  simp [Term.HasValidVariableSymbols]

/-- A constant always has valid variable symbols. -/
@[simp]
theorem Term.validVariableSymbols_const
    (const : Constant) (pkgsys : PackageSystem) :
    (Term.const const).HasValidVariableSymbols pkgsys := by
  simp [Term.HasValidVariableSymbols]

/-- Validity of the variable symbols in an equality. -/
@[simp]
theorem Formula.validVariableSymbols_eq
    (lhs rhs : Term) (pkgsys : PackageSystem) :
    (Formula.eq lhs rhs).HasValidVariableSymbols pkgsys ↔
    lhs.HasValidVariableSymbols pkgsys ∧ rhs.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/-- Validity of the variable symbols in a negation. -/
@[simp]
theorem Formula.validVariableSymbols_not
    (arg : Formula) (pkgsys : PackageSystem) :
    (Formula.not arg).HasValidVariableSymbols pkgsys ↔
    arg.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/-- Validity of the variable symbols in a disjunction. -/
@[simp]
theorem Formula.validVariableSymbols_or
    (arg1 arg2 : Formula) (pkgsys : PackageSystem) :
    (Formula.or arg1 arg2).HasValidVariableSymbols pkgsys ↔
    arg1.HasValidVariableSymbols pkgsys ∧ arg2.HasValidVariableSymbols pkgsys :=
  Iff.rfl

/--
Substitution preserves the validity of the variable symbols in terms,
if the substitution has valid variable symbols.
-/
theorem Term.validVariableSymbols_subst
    {t : Term} {pkgsys : PackageSystem} {σ : Substitution}
    (ht : t.HasValidVariableSymbols pkgsys)
    (hσ : σ.HasValidVariableSymbols pkgsys) :
    (t.subst σ).HasValidVariableSymbols pkgsys := by
  induction t using Term.HasValidVariableSymbols.induct with
  | case1 v =>
    simp only [Term.subst]
    split
    · next t' h => exact (hσ v t' h).2
    · exact ht
  | case2 c => simp [Term.subst]
  | case3 f args ih =>
    simp only [Term.HasValidVariableSymbols] at ht
    simp only [Term.subst, Term.HasValidVariableSymbols, List.mem_map,
               forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun arg harg => ih arg harg (ht arg harg)

/--
Substitution preserves the validity of the variable symbols in formulas,
if the substitution has valid variable symbols.
-/
theorem Formula.validVariableSymbols_subst
    {φ : Formula} {pkgsys : PackageSystem} {σ : Substitution}
    (hφ : φ.HasValidVariableSymbols pkgsys)
    (hσ : σ.HasValidVariableSymbols pkgsys) :
    (φ.subst σ).HasValidVariableSymbols pkgsys := by
  induction φ with
  | eq lhs rhs =>
    exact ⟨Term.validVariableSymbols_subst hφ.1 hσ,
           Term.validVariableSymbols_subst hφ.2 hσ⟩
  | not arg ih => exact ih hφ
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩

/--
Monotonicity of the validity of the variable symbols in terms
with respect to package systems.

A term with valid variable symbols remains valid
when the package system is extended:
if the packages of `pkgsys1` are also packages of `pkgsys2`,
every term that is valid in `pkgsys1` is also valid in `pkgsys2`.
-/
theorem Term.validVariableSymbols_mono
    {t : Term} {pkgsys1 pkgsys2 : PackageSystem}
    (hsub : pkgsys1.toList ⊆ pkgsys2.toList)
    (h : t.HasValidVariableSymbols pkgsys1) :
    t.HasValidVariableSymbols pkgsys2 := by
  induction t using Term.HasValidVariableSymbols.induct with
  | case1 v =>
    simp only [Term.HasValidVariableSymbols] at h ⊢
    exact Symbol.isValid_mono hsub h
  | case2 c => simp
  | case3 f args ih =>
    simp only [Term.HasValidVariableSymbols] at h ⊢
    exact fun arg harg => ih arg harg (h arg harg)

/--
Monotonicity of the validity of the variable symbols in formulas
with respect to package systems.

A formula with valid variable symbols remains valid
when the package system is extended,
in the same sense as for terms.
-/
theorem Formula.validVariableSymbols_mono
    {φ : Formula} {pkgsys1 pkgsys2 : PackageSystem}
    (hsub : pkgsys1.toList ⊆ pkgsys2.toList)
    (h : φ.HasValidVariableSymbols pkgsys1) :
    φ.HasValidVariableSymbols pkgsys2 := by
  induction φ with
  | eq lhs rhs => exact ⟨Term.validVariableSymbols_mono hsub h.1,
                         Term.validVariableSymbols_mono hsub h.2⟩
  | not arg ih => exact ih h
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

----------------------------------------

/-- A term with valid symbols has valid variable symbols. -/
theorem Term.validVariableSymbols_of_validSymbols
    {t : Term} {pkgsys : PackageSystem}
    (ht : t.HasValidSymbols pkgsys) :
    t.HasValidVariableSymbols pkgsys := by
  induction t using Term.HasValidVariableSymbols.induct with
  | case1 v =>
    simp only [Term.HasValidSymbols, Term.HasValidVariableSymbols] at ht ⊢
    exact ht
  | case2 c => simp
  | case3 f args ih =>
    simp only [Term.HasValidSymbols] at ht
    simp only [Term.HasValidVariableSymbols]
    exact fun arg harg => ih arg harg (ht.2 arg harg)

/-- A formula with valid symbols has valid variable symbols. -/
theorem Formula.validVariableSymbols_of_validSymbols
    {φ : Formula} {pkgsys : PackageSystem}
    (hφ : φ.HasValidSymbols pkgsys) :
    φ.HasValidVariableSymbols pkgsys := by
  induction φ with
  | eq lhs rhs =>
    exact ⟨Term.validVariableSymbols_of_validSymbols hφ.1,
           Term.validVariableSymbols_of_validSymbols hφ.2⟩
  | not arg ih => exact ih hφ
  | or arg1 arg2 ih1 ih2 => exact ⟨ih1 hφ.1, ih2 hφ.2⟩

/-- A substitution with valid symbols has valid variable symbols. -/
theorem Substitution.validVariableSymbols_of_validSymbols
    {σ : Substitution} {pkgsys : PackageSystem}
    (hσ : σ.HasValidSymbols pkgsys) :
    σ.HasValidVariableSymbols pkgsys := by
  intro v t h
  exact ⟨(hσ v t h).1,
         Term.validVariableSymbols_of_validSymbols (hσ v t h).2⟩

----------------------------------------

/-- A term has valid variable symbols iff all its variables are valid. -/
theorem Term.validVariableSymbols_iff_forall_mem_variables
    (t : Term) (pkgsys : PackageSystem) :
    t.HasValidVariableSymbols pkgsys ↔ ∀ v ∈ t.variables, v.IsValid pkgsys := by
  induction t using Term.HasValidVariableSymbols.induct with
  | case1 v => simp
  | case2 c => simp
  | case3 f args ih =>
    simp only [Term.HasValidVariableSymbols, Term.mem_variables_call]
    constructor
    · rintro h v ⟨arg, harg, hv⟩
      exact (ih arg harg).mp (h arg harg) v hv
    · intro h arg harg
      exact (ih arg harg).mpr (fun v hv => h v ⟨arg, harg, hv⟩)

/-- A formula has valid variable symbols iff all its variables are valid. -/
theorem Formula.validVariableSymbols_iff_forall_mem_variables
    (φ : Formula) (pkgsys : PackageSystem) :
    φ.HasValidVariableSymbols pkgsys ↔ ∀ v ∈ φ.variables, v.IsValid pkgsys := by
  induction φ with
  | eq lhs rhs =>
    simp only [Formula.validVariableSymbols_eq, Formula.variables_eq,
               Term.validVariableSymbols_iff_forall_mem_variables,
               Finset.forall_mem_union]
  | not arg ih => exact ih
  | or arg1 arg2 ih1 ih2 =>
    simp only [Formula.validVariableSymbols_or, Formula.variables_or, ih1, ih2,
               Finset.forall_mem_union]

--------------------------------------------------------------------------------

/-!
## Initial Package System

This is the package system associated to the empty history.
-/

/-- The `KEYWORD` package [PDL:A] [impl]. -/
def keywordPackage : Package :=
  { name := "KEYWORD".toUTF8.data.toList, imports := [] }

/-- The `COMMON-LISP` package [PDL:A] [impl] (called `LISP` in [PDL]). -/
def lispPackage : Package :=
  { name := "COMMON-LISP".toUTF8.data.toList, imports := [] }

/-- The `ACL2` package [PDL:A] [impl]. -/
def acl2Package : Package :=
  { name := "ACL2".toUTF8.data.toList,
    imports := commonLispSymbolsFromMainLispPackage }

/-- The `ACL2-INPUT-CHANNEL` package [PDL:A] [impl]. -/
def acl2InputChannelPackage : Package :=
  { name := "ACL2-INPUT-CHANNEL".toUTF8.data.toList, imports := [] }

/-- The `ACL2-OUTPUT-CHANNEL` package [PDL:A] [impl]. -/
def acl2OutputChannelPackage : Package :=
  { name := "ACL2-OUTPUT-CHANNEL".toUTF8.data.toList, imports := [] }

/--
The initial package system.

We only include the packages for which we have corresponding axioms
(see `Axioms.lean`).
[PDL:A] shows two more, and [impl] shows a few more;
we may revise this definition, or perhaps make it parameterized
over a choice of additional initial packages.
-/
def initialPackageSystem : PackageSystem :=
  PackageSystem.ofList [
    keywordPackage,
    lispPackage,
    acl2Package,
    acl2InputChannelPackage,
    acl2OutputChannelPackage
  ]

----------------------------------------

/--
The initial package system is valid.

The four packages without imports are valid
because their names are non-empty
and differ from the ones of the preceding packages.
So is the `ACL2` package, because in addition
its imports have distinct names,
none of which is `ACL2-PKG-WITNESS`,
and they are symbols of the `COMMON-LISP` package, which has no imports.
-/
theorem PackageSystem.isValid_initialPackageSystem :
    initialPackageSystem.IsValid := by
  have h : initialPackageSystem =
      ((((PackageSystem.empty.extend keywordPackage).extend
        lispPackage).extend acl2Package).extend
        acl2InputChannelPackage).extend acl2OutputChannelPackage := rfl
  simp only [h, PackageSystem.IsValid, true_and]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact Package.isValid_of_imports_eq_nil (by decide) (by decide) rfl
  · exact Package.isValid_of_imports_eq_nil (by decide) (by decide) rfl
  · refine ⟨by decide, by decide,
            nodup_map_name_commonLispSymbolsFromMainLispPackage,
            by decide +kernel,
            fun sym hsym => ?_⟩
    simp only [acl2Package, commonLispSymbolsFromMainLispPackage,
               List.mem_map] at hsym
    obtain ⟨name, -, rfl⟩ := hsym
    exact ⟨lispPackage, by simp [PackageSystem.toList], rfl,
           by simp [lispPackage]⟩
  · exact Package.isValid_of_imports_eq_nil (by decide) (by decide) rfl
  · exact Package.isValid_of_imports_eq_nil (by decide) (by decide) rfl
