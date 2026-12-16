/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
public import SheafTorsors.Basic

/-!
# The cocycle of a torsor with chosen sections

Let `P` be a `G`-torsor with a section `s i` over each member of a family `U : I → C`. For
`a : T ⟶ U i` and `b : T ⟶ U j` there is a unique section `γ` of `G` over `T` which moves the
restriction of `s j` along `b` to the restriction of `s i` along `a`. These sections form a 1-cocycle
`P.cocycle s` in the sense of Mathlib's `CategoryTheory.PresheafOfGroups.OneCocycle`. Neither the
sheaf condition for `G` nor any covering property of `U` is needed here.

## Main results

* `Torsor.cocycle_smul`: the defining property `γ i j a b • s j|_b = s i|_a`.
* `Torsor.isCohomologous_of_hom`: if there is a morphism `P ⟶ Q`, then the cocycles of `P` and `Q`
  with respect to arbitrary sections are cohomologous.
* `Torsor.exists_cocycle_eq_iff`: changing the sections of `P` gives exactly the cocycles in one
  cohomology class.
-/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
variable {I : Type w'} {U : I → C}

/-- Two cocycles with the same values are equal. -/
theorem cocycle_ext {γ γ' : OneCocycle G U}
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j), γ.ev i j a b = γ'.ev i j a b) :
    γ = γ' := by
  have h' : γ.toOneCochain = γ'.toOneCochain := OneCochain.ext <| by
    funext i j T a b
    exact h i j a b
  cases γ
  cases γ'
  cases h'
  rfl

/-- A cocycle of a presheaf of groups is cohomologous to the trivial cocycle if and only if it is the coboundary of a family
of sections `α i` of `G` over the `U i`. -/
theorem class_eq_one_iff_exists (γ : OneCocycle G U) :
    γ.class = 1 ↔ ∃ α : ∀ i, G.obj (op (U i)), ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j),
      γ.ev i j a b = G.map a.op (α i) * (G.map b.op (α j))⁻¹ := by
  rw [eq_comm]
  refine (OneCocycle.class_eq_iff 1 γ).trans (exists_congr fun α ↦ ?_)
  refine forall₅_congr fun i j T a b ↦ ?_
  rw [eq_mul_inv_iff_mul_eq, eq_comm]
  simp

namespace Torsor

/-- The section of `G` which moves `x` to `y`, for two sections `x`, `y` of a torsor over the same
object. -/
def diff (P : Torsor J G) {T : Cᵒᵖ} (x y : P.presheaf.obj T) : G.obj T :=
  (P.existsUnique_smul_eq x y).choose

/-- The defining property of `diff`. -/
@[simp]
theorem diff_smul (P : Torsor J G) {T : Cᵒᵖ} (x y : P.presheaf.obj T) : P.diff x y • x = y :=
  (P.existsUnique_smul_eq x y).choose_spec.1

/-- `P.diff x y` is the only section of `G` which moves `x` to `y`. -/
theorem diff_eq_iff (P : Torsor J G) {T : Cᵒᵖ} {x y : P.presheaf.obj T} {g : G.obj T} :
    P.diff x y = g ↔ g • x = y := by
  rw [← P.smul_eq_smul_iff _ _ x, diff_smul, eq_comm]

/-- The formation of `diff` commutes with restriction. -/
theorem map_diff (P : Torsor J G) {T V : Cᵒᵖ} (f : T ⟶ V) (x y : P.presheaf.obj T) :
    G.map f (P.diff x y) = P.diff (P.presheaf.map f x) (P.presheaf.map f y) := by
  rw [eq_comm, diff_eq_iff, ← P.map_smul, diff_smul]

/-- The relation `diff y z * diff x y = diff x z`. -/
theorem diff_mul_diff (P : Torsor J G) {T : Cᵒᵖ} (x y z : P.presheaf.obj T) :
    P.diff y z * P.diff x y = P.diff x z := by
  rw [eq_comm, diff_eq_iff, mul_smul, diff_smul, diff_smul]

/-- **The cocycle of a torsor with sections** `s i` over the members `U i` of a family. Its value at
`a : T ⟶ U i` and `b : T ⟶ U j` is the section of `G` over `T` which moves the restriction of `s j`
along `b` to the restriction of `s i` along `a`. -/
def cocycle (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) : OneCocycle G U where
  ev i j T a b := P.diff (P.presheaf.map b.op (s j)) (P.presheaf.map a.op (s i))
  ev_precomp i j T T' φ a b := by rw [map_diff, map_map, map_map]
  ev_trans _ _ _ _ _ _ _ := P.diff_mul_diff _ _ _

/-- The defining property of the cocycle of a torsor with sections. -/
@[simp]
theorem cocycle_smul (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) (i j : I) {T : C}
    (a : T ⟶ U i) (b : T ⟶ U j) :
    (P.cocycle s).ev i j a b • P.presheaf.map b.op (s j) = P.presheaf.map a.op (s i) :=
  P.diff_smul _ _

/-- A cocycle is the cocycle of `P` with respect to `s` if and only if it has the defining
property. -/
theorem cocycle_eq_iff (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) (γ : OneCocycle G U) :
    P.cocycle s = γ ↔ ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j),
      γ.ev i j a b • P.presheaf.map b.op (s j) = P.presheaf.map a.op (s i) := by
  refine ⟨fun h i j T a b ↦ h ▸ P.cocycle_smul s i j a b, fun h ↦ ?_⟩
  exact cocycle_ext fun i j T a b ↦ P.diff_eq_iff.2 (h i j a b)

/-- If there is a morphism of torsors `P ⟶ Q`, then the cocycles of `P` and `Q` with respect to any
choice of sections are cohomologous. For `P = Q` this says that the cohomology class does not depend
on the sections. -/
theorem isCohomologous_of_hom {P Q : Torsor J G} (f : P ⟶ Q) (s : ∀ i, P.presheaf.obj (op (U i)))
    (t : ∀ i, Q.presheaf.obj (op (U i))) : (P.cocycle s).IsCohomologous (Q.cocycle t) := by
  refine ⟨fun i ↦ Q.diff (f.hom.app _ (s i)) (t i), fun i j T a b ↦ ?_⟩
  rw [← Q.smul_eq_smul_iff _ _ (f.hom.app _ (P.presheaf.map b.op (s j))), mul_smul, mul_smul,
    ← f.map_smul, cocycle_smul, f.naturality_apply, f.naturality_apply, map_diff, map_diff,
    diff_smul, diff_smul, cocycle_smul]

/-- **Changing the sections.** The cocycles of `P` with respect to all choices of sections over the
`U i` form exactly one cohomology class. -/
theorem exists_cocycle_eq_iff (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i)))
    (γ : OneCocycle G U) : (∃ t, P.cocycle t = γ) ↔ (P.cocycle s).IsCohomologous γ := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ isCohomologous_of_hom (𝟙 P) s t, fun ⟨α, hα⟩ ↦ ?_⟩
  refine ⟨fun i ↦ α i • s i, (P.cocycle_eq_iff _ _).2 fun i j T a b ↦ ?_⟩
  rw [P.map_smul, P.map_smul, ← mul_smul, ← hα i j a b, mul_smul, cocycle_smul]

end Torsor

end SheafTorsors
