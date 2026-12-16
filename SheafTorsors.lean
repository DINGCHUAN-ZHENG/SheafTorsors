/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SheafTorsors.Classification
public import SheafTorsors.Connecting
public import SheafTorsors.Example
public import SheafTorsors.Refinement
public import SheafTorsors.SheafCohomology

/-!
# Torsors under a sheaf of groups and first cohomology

For a site `(C, J)`, a sheaf of groups `G` and a family `U` of objects which covers the terminal
object, the library proves that the set `H1 G U` of Mathlib classifies the `G`-torsors which have
sections over the members of `U` (`h1Equiv`). For a sheaf `F` of abelian groups it attaches to a
cocycle its class in Mathlib's sheaf cohomology `Sheaf.H F 1`, and proves that this defines an
injective map from `H1` to `Sheaf.H F 1` (`h1ToSheafH_injective`). Restriction along a refinement
is injective on `H1` (`h1Refine_injective`). With enough injectives, every class of `Sheaf.H F 1`
comes from a cocycle on some covering family (`exists_extensionClass_eq`).

This file combines the two parts: the class in `Sheaf.H F 1` decides whether two torsors are
isomorphic, and whether a torsor has a global section.
-/

@[expose] public section

universe t w' w v u

open CategoryTheory PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F : Sheaf J AddCommGrpCat.{w}} {I : Type w'} {U : I → C} (hU : J.CoversTop U)
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]

/-- Let `F` be a sheaf of abelian groups. The sheaves twisted by two cocycles are isomorphic as
torsors if and only if the cocycles have the same class in the sheaf cohomology group
`Sheaf.H F 1`. -/
theorem nonempty_iso_iff_extensionClass_eq (γ γ' : OneCocycle (multiplicative F) U) :
    Nonempty (twist (isSheaf_multiplicative F) hU γ ≅ twist (isSheaf_multiplicative F) hU γ') ↔
      extensionClass.{t} hU γ = extensionClass hU γ' := by
  rw [← isCohomologous_iff_nonempty_iso, extensionClass_eq_iff]

/-- Let `F` be a sheaf of abelian groups. The sheaf twisted by a cocycle has a global section if and
only if the class of the cocycle in the sheaf cohomology group `Sheaf.H F 1` is zero. -/
theorem sections_nonempty_iff_extensionClass_eq_zero (γ : OneCocycle (multiplicative F) U) :
    (twist (isSheaf_multiplicative F) hU γ).presheaf.sections.Nonempty ↔
      extensionClass.{t} hU γ = 0 := by
  rw [← class_eq_one_iff, extensionClass_eq_zero_iff]

end SheafTorsors
