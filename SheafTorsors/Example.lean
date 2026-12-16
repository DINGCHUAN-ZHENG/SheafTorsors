/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import SheafTorsors.Classification

/-!
# Example: torsors on the classifying site of a group

Let `Γ` and `A` be groups. Take the category `SingleObj Γ` with one object and the trivial
topology, the constant sheaf of groups `A` and the family `U` which consists of the only object. A
homomorphism `χ : Γ →* A` defines a cocycle `characterCocycle χ`, whose value at two endomorphisms
`a`, `b` is `χ a * (χ b)⁻¹`. The corresponding torsor is the set `A` with a twisted action of `Γ`. It
is trivial if and only if `χ` is trivial (`characterCocycle_class_eq_one_iff`). In particular
torsors need not have global sections (`sections_twist_characterCocycle_eq_empty`).
-/

@[expose] public section

noncomputable section

universe w u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors.Example

variable {Γ : Type u} {A : Type w} [Group Γ] [Group A]

variable (Γ A) in
/-- The constant presheaf of groups `A` on the category with one object attached to `Γ`. -/
abbrev constantGroup : (SingleObj Γ)ᵒᵖ ⥤ GrpCat.{w} := (Functor.const _).obj (GrpCat.of A)

variable (Γ) in
/-- The family which consists of the only object of `SingleObj Γ`. -/
abbrev point : Unit → SingleObj Γ := fun _ ↦ SingleObj.star Γ

/-- The constant presheaf is a sheaf for the trivial topology, like every presheaf. -/
theorem isSheaf_constantGroup :
    Presheaf.IsSheaf (⊥ : GrothendieckTopology (SingleObj Γ))
      (constantGroup Γ A ⋙ forget GrpCat.{w}) := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_bot

/-- The only object of `SingleObj Γ` covers the terminal object. -/
theorem coversTop_point : (⊥ : GrothendieckTopology (SingleObj Γ)).CoversTop (point Γ) := by
  intro X
  have h : Sieve.ofObjects (point Γ) X = ⊤ := by
    ext Y f
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(), ⟨f⟩⟩⟩
  rw [h]
  exact GrothendieckTopology.top_mem _ _

/-- The cocycle attached to a homomorphism `χ : Γ →* A`. Its value at `a`, `b` is
`χ a * (χ b)⁻¹`. -/
def characterCocycle (χ : Γ →* A) : OneCocycle (constantGroup Γ A) (point Γ) where
  ev _ _ _ a b := χ (show Γ from a) * (χ (show Γ from b))⁻¹
  ev_precomp _ _ _ _ φ a b := by
    change χ (show Γ from a) * (χ (show Γ from b))⁻¹ =
      χ ((show Γ from a) * (show Γ from φ)) * (χ ((show Γ from b) * (show Γ from φ)))⁻¹
    rw [map_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  ev_trans _ _ _ _ a b c := by
    change χ (show Γ from a) * (χ (show Γ from b))⁻¹ * (χ (show Γ from b) * (χ (show Γ from c))⁻¹) =
      χ (show Γ from a) * (χ (show Γ from c))⁻¹
    rw [mul_assoc, inv_mul_cancel_left]

/-- **The class attached to a homomorphism is trivial if and only if the homomorphism is
trivial.** -/
theorem characterCocycle_class_eq_one_iff (χ : Γ →* A) : (characterCocycle χ).class = 1 ↔ χ = 1 := by
  rw [class_eq_one_iff_exists]
  constructor
  · rintro ⟨α, hα⟩
    ext g
    have h : χ g * (χ 1)⁻¹ = (show A from α ()) * (show A from α ())⁻¹ :=
      hα () () (T := SingleObj.star Γ) g (1 : Γ)
    simpa using h
  · rintro rfl
    refine ⟨fun _ ↦ (1 : A), fun _ _ _ a b ↦ ?_⟩
    change (1 : A) * 1⁻¹ = 1 * 1⁻¹
    rfl

/-- A nontrivial homomorphism defines a torsor without global sections. -/
theorem sections_twist_characterCocycle_eq_empty {χ : Γ →* A} (hχ : χ ≠ 1) :
    (twist isSheaf_constantGroup coversTop_point (characterCocycle χ)).presheaf.sections = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← class_eq_one_iff, characterCocycle_class_eq_one_iff]
  exact hχ

end SheafTorsors.Example
