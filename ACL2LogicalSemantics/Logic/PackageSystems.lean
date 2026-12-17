/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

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
-/

--------------------------------------------------------------------------------

namespace ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Packages and Package Systems
-/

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
def PackageSystem.fromList (pkgs : List Package) : PackageSystem :=
  pkgs.foldl PackageSystem.extend PackageSystem.empty

----------------------------------------

/--
Turning a list of packages into a package system and back
yields the same list.
-/
@[simp]
theorem PackageSystem.toList_fromList (pkgs : List Package) :
    (PackageSystem.fromList pkgs).toList = pkgs := by
  induction pkgs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pkgs pkg ih =>
    simp only [PackageSystem.fromList, PackageSystem.toList,
               List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

/--
Turning a package system into a list of packages and back
yields the same package system.
-/
@[simp]
theorem PackageSystem.fromList_toList (pkgsys : PackageSystem) :
    PackageSystem.fromList pkgsys.toList = pkgsys := by
  induction pkgsys with
  | empty => rfl
  | extend pkgsys pkg ih =>
    simp only [PackageSystem.toList, PackageSystem.fromList,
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

--------------------------------------------------------------------------------

/-!
## Validity of Packages and Package Systems
-/

/--
Validity of a package.

A package with the same name must not be already in the system,
and the import list must consist of valid symbols in the system
(prior to adding the package)
with no duplicate names among the symbols.
(In the example in the documentation of `Symbol.IsValid`,
this ensures that `Q` and `P` differ.)
-/
def Package.IsValid (pkg : Package) (pkgsys : PackageSystem) : Prop :=
  pkg.name ∉ pkgsys.toList.map (·.name) ∧
  (pkg.imports.map (·.name)).Nodup ∧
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

/-- A package without imports is valid if its name is new. -/
theorem Package.isValid_of_imports_eq_nil
    {pkg : Package} {pkgsys : PackageSystem}
    (hname : pkg.name ∉ pkgsys.toList.map (·.name))
    (himports : pkg.imports = []) :
    pkg.IsValid pkgsys := by
  simp [Package.IsValid, hname, himports]

--------------------------------------------------------------------------------

/-!
## Validity of Symbols in Terms, Formulas, and Substitutions
-/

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
  PackageSystem.fromList [
    keywordPackage,
    lispPackage,
    acl2Package,
    acl2InputChannelPackage,
    acl2OutputChannelPackage
  ]

----------------------------------------

/--
Number denoted by a list of bytes, in base 256.

We only use this to prove that lists of bytes are distinct,
via numbers, with which Lean's kernel calculates efficiently.
-/
def bytesToNat (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/--
Check that the numbers in a list are distinct,
and distinct from the numbers already seen,
which are recorded as the bits set in the first argument.

The number of steps of this check is linear in the length of the list,
unlike a pairwise comparison of the elements of the list.
-/
def nodupFrom (seen : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !seen.testBit k && nodupFrom (seen ||| 1 <<< k) ks

/--
If the check `nodupFrom` succeeds,
the numbers in the list are distinct, and none of them was already seen.
-/
theorem nodup_of_nodupFrom {seen : Nat} {ks : List Nat}
    (h : nodupFrom seen ks = true) :
    ks.Nodup ∧ ∀ k ∈ ks, seen.testBit k = false := by
  induction ks generalizing seen with
  | nil => simp
  | cons k ks ih =>
    simp only [nodupFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnodup, hbits⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnodup⟩, ?_⟩
    · have := hbits k hmem
      simp [Nat.testBit_or, Nat.one_shiftLeft] at this
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := hbits x hx
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

----------------------------------------

/--
No two imports of the `ACL2` package have the same name.

The proof is by evaluation in Lean's kernel.
A pairwise comparison of the 973 names takes about a minute there.
So we turn each name into a number with `bytesToNat`,
we reduce the numbers modulo 49485,
and we check that the results are distinct with `nodupFrom`,
which takes about two seconds;
distinct results imply distinct names.
The modulus keeps small the numbers whose bits record the results:
we found it by search, as the smallest one that keeps the results distinct.
The proof does not rely on how we found it,
because a modulus that did not keep the results distinct
would make the check fail.
-/
theorem nodup_map_name_imports_acl2Package :
    (acl2Package.imports.map (·.name)).Nodup := by
  have h : nodupFrom 0
      (((acl2Package.imports.map (·.name)).map bytesToNat).map
        (· % 49485)) = true := by
    decide +kernel
  exact ((nodup_of_nodupFrom h).1.of_map _).of_map _

/--
The initial package system is valid.

The four packages without imports are valid
because their names differ from the ones of the preceding packages.
So is the `ACL2` package, because in addition
its imports have distinct names,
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
  · exact Package.isValid_of_imports_eq_nil (by decide) rfl
  · exact Package.isValid_of_imports_eq_nil (by decide) rfl
  · refine ⟨by decide, nodup_map_name_imports_acl2Package, fun sym hsym => ?_⟩
    simp only [acl2Package, commonLispSymbolsFromMainLispPackage,
               List.mem_map] at hsym
    obtain ⟨name, -, rfl⟩ := hsym
    exact ⟨lispPackage, by simp [PackageSystem.toList], rfl,
           by simp [lispPackage]⟩
  · exact Package.isValid_of_imports_eq_nil (by decide) rfl
  · exact Package.isValid_of_imports_eq_nil (by decide) rfl
