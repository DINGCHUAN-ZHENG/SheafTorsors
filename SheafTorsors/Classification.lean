/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import SheafTorsors.Twist

/-!
# Torsors and nonabelian first Čech cohomology

Let `(C, J)` be a site, `G : Cᵒᵖ ⥤ GrpCat` a presheaf of groups whose underlying presheaf of sets is
a sheaf, and `U : I → C` a family of objects which covers the terminal object in the sense of
`CategoryTheory.GrothendieckTopology.CoversTop`. Mathlib defines 1-cocycles of `G` with respect to
`U` and the set `CategoryTheory.PresheafOfGroups.H1 G U` of their cohomology classes. This file
proves that `H1 G U` classifies the `G`-torsors which have sections over all `U i`.

## Main results

* `isCohomologous_iff_nonempty_iso`: two cocycles are cohomologous if and only if the twisted
  sheaves are isomorphic as torsors.
* `nonempty_iso_twist_iff`: a torsor `P` with sections `s i` over the `U i` is isomorphic to the
  sheaf twisted by `γ` if and only if its cocycle is cohomologous to `γ`.
* `h1Equiv`: the bijection between `H1 G U` and the set of isomorphism classes of torsors which are
  trivialized by `U`.
* `class_eq_one_iff`: the class of a cocycle is trivial if and only if the twisted sheaf has a global
  section.
* `exists_coversTop_iso_twist`: every torsor arises from a cocycle for a suitable family `U`.
-/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
variable {I : Type w'} {U : I → C}
variable (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (hU : J.CoversTop U)

/-- **The torsors isomorphic to a twisted sheaf.** Let `P` be a torsor with sections `s i` over the
members of a family `U` which covers the terminal object. Then `P` is isomorphic to the sheaf
twisted by `γ` if and only if the cocycle of `P` is cohomologous to `γ`. -/
theorem nonempty_iso_twist_iff (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i)))
    (γ : OneCocycle G U) : Nonempty (P ≅ twist hG hU γ) ↔ (P.cocycle s).IsCohomologous γ := by
  constructor
  · rintro ⟨e⟩
    have h := Torsor.isCohomologous_of_hom e.hom s (twistCanonical hG hU γ)
    rwa [cocycle_twist] at h
  · intro h
    obtain ⟨t, rfl⟩ := (P.exists_cocycle_eq_iff s γ).2 h
    exact ⟨asIso (P.toTwist hG hU t)⟩

/-- **Two cocycles are cohomologous if and only if the twisted sheaves are isomorphic** as
torsors. -/
theorem isCohomologous_iff_nonempty_iso (γ₁ γ₂ : OneCocycle G U) :
    γ₁.IsCohomologous γ₂ ↔ Nonempty (twist hG hU γ₁ ≅ twist hG hU γ₂) := by
  rw [nonempty_iso_twist_iff hG hU _ (twistCanonical hG hU γ₁), cocycle_twist]

/-- Every torsor which has sections over the members of a covering family `U` is isomorphic to the
sheaf twisted by a cocycle with respect to `U`. -/
theorem exists_iso_twist (P : Torsor J G) (hP : P.IsTrivializedBy U) :
    ∃ γ : OneCocycle G U, Nonempty (P ≅ twist hG hU γ) :=
  ⟨_, ⟨asIso (P.toTwist hG hU fun i ↦ (hP i).some)⟩⟩

/-- **Every torsor comes from a cocycle** for some family of objects which covers the terminal
object. -/
theorem exists_coversTop_iso_twist (P : Torsor J G) :
    ∃ (I : Type u) (U : I → C) (hU : J.CoversTop U) (γ : OneCocycle G U),
      Nonempty (P ≅ twist hG hU γ) := by
  obtain ⟨I, U, hU, hP⟩ := P.exists_coversTop_isTrivializedBy
  exact ⟨I, U, hU, exists_iso_twist hG hU P hP⟩

/-! ### The classification -/

variable (J G U) in
/-- The category of `G`-torsors which have sections over each `U i`, as a full subcategory of the
category of all torsors. -/
abbrev TrivializedTorsor : Type _ :=
  ObjectProperty.FullSubcategory fun P : Torsor J G ↦ P.IsTrivializedBy U

/-- Two objects of `TrivializedTorsor J G U` are isomorphic if and only if the torsors are. -/
theorem trivializedTorsor_isIsomorphic_iff (P Q : TrivializedTorsor J G U) :
    IsIsomorphic P Q ↔ Nonempty (P.obj ≅ Q.obj) :=
  ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ e⟩⟩

/-- **Classification of torsors.** Let `G` be a sheaf of groups and let `U` be a family of objects
which covers the terminal object. The first cohomology set `H1 G U` of Mathlib is in bijection with
the set of isomorphism classes of `G`-torsors which have sections over each `U i`. The bijection
sends the class of a cocycle to the class of the twisted sheaf, see `h1Equiv_class`. Its inverse
sends the class of a torsor to the class of its cocycle with respect to any choice of sections, see
`h1Equiv_symm_mk`. -/
def h1Equiv : H1 G U ≃ Quotient (isIsomorphicSetoid (TrivializedTorsor J G U)) where
  toFun := Quot.lift (fun γ ↦ ⟦⟨twist hG hU γ, twist_isTrivializedBy hG hU γ⟩⟧) fun γ₁ γ₂ h ↦
    Quotient.sound <| (trivializedTorsor_isIsomorphic_iff _ _).2 <|
      (isCohomologous_iff_nonempty_iso hG hU γ₁ γ₂).1 h
  invFun := Quotient.lift (fun P ↦ (P.obj.cocycle fun i ↦ (P.property i).some).class) fun P Q h ↦
    have ⟨e⟩ := (trivializedTorsor_isIsomorphic_iff P Q).1 h
    (Torsor.isCohomologous_of_hom e.hom _ _).class_eq
  left_inv := by
    rintro ⟨γ⟩
    have h := Torsor.isCohomologous_of_hom (𝟙 (twist hG hU γ))
      (fun i ↦ (twist_isTrivializedBy hG hU γ i).some) (twistCanonical hG hU γ)
    rw [cocycle_twist] at h
    exact h.class_eq
  right_inv := by
    rintro ⟨P⟩
    exact Quotient.sound <| (trivializedTorsor_isIsomorphic_iff _ _).2
      ⟨(asIso (P.obj.toTwist hG hU _)).symm⟩

/-- The classification sends the class of a cocycle to the class of the twisted sheaf. -/
@[simp]
theorem h1Equiv_class (γ : OneCocycle G U) :
    h1Equiv hG hU γ.class = ⟦⟨twist hG hU γ, twist_isTrivializedBy hG hU γ⟩⟧ := rfl

/-- The inverse of the classification sends the class of a torsor to the class of its cocycle with
respect to any sections over the `U i`. -/
theorem h1Equiv_symm_mk (P : Torsor J G) (hP : P.IsTrivializedBy U)
    (s : ∀ i, P.presheaf.obj (op (U i))) :
    (h1Equiv hG hU).symm ⟦⟨P, hP⟩⟧ = (P.cocycle s).class :=
  (Torsor.isCohomologous_of_hom (𝟙 P) _ s).class_eq

/-! ### The trivial class -/

/-- The cocycle of the trivial torsor with respect to the unit sections is trivial. -/
theorem cocycle_trivial :
    (Torsor.trivial hG).cocycle (fun i ↦ Torsor.trivialOne hG (op (U i))) = 1 := by
  refine ((Torsor.trivial hG).cocycle_eq_iff _ _).2 fun i j T a b ↦ ?_
  rw [Torsor.map_trivialOne, Torsor.map_trivialOne]
  exact one_smul _ _

/-- The sheaf twisted by the trivial cocycle is isomorphic to the trivial torsor. -/
theorem nonempty_twist_one_iso_trivial :
    Nonempty (twist hG hU (1 : OneCocycle G U) ≅ Torsor.trivial hG) := by
  have h := (nonempty_iso_twist_iff hG hU (Torsor.trivial hG)
    (fun i ↦ Torsor.trivialOne hG (op (U i))) 1).2
  rw [cocycle_trivial] at h
  obtain ⟨e⟩ := h ((OneCocycle.equivalence_isCohomologous G U).refl 1)
  exact ⟨e.symm⟩

/-- The classification sends the distinguished element of `H1 G U` to the class of the trivial
torsor. -/
theorem h1Equiv_one : h1Equiv hG hU (1 : H1 G U) =
    ⟦⟨Torsor.trivial hG, Torsor.trivial_isTrivializedBy hG U⟩⟧ :=
  Quotient.sound <| (trivializedTorsor_isIsomorphic_iff _ _).2 (nonempty_twist_one_iso_trivial hG hU)

/-- **The class of a cocycle is trivial if and only if the twisted sheaf has a global section.** -/
theorem class_eq_one_iff (γ : OneCocycle G U) :
    γ.class = 1 ↔ (twist hG hU γ).presheaf.sections.Nonempty := by
  rw [← Torsor.nonempty_iso_trivial_iff hG, ← (h1Equiv hG hU).injective.eq_iff, h1Equiv_one,
    h1Equiv_class, Quotient.eq]
  exact trivializedTorsor_isIsomorphic_iff _ _

end SheafTorsors
