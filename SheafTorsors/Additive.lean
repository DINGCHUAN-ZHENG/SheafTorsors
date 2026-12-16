/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Tactic.Abel
public import SheafTorsors.Cocycle

/-!
# Cocycles with values in a sheaf of abelian groups

Mathlib's 1-cocycles take values in presheaves of multiplicative groups. Let `F` be a sheaf of
abelian groups on a site `(C, J)`, with values in `AddCommGrpCat`. This file defines

* `multiplicative F`: the presheaf of groups `F`, written multiplicatively;
* `addEv γ i j a b`: the value of a cocycle `γ` of `multiplicative F`, written additively;
* the abelian group structure on the set of cocycles of `multiplicative F`;
* `mapCocycle φ`: the image of a cocycle under a morphism `φ : F ⟶ F'` of sheaves.

The underlying presheaf of sets of `multiplicative F` is a sheaf (`isSheaf_multiplicative`), so that
the classification of torsors applies to it.
-/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F F' F'' : Sheaf J AddCommGrpCat.{w}} {I : Type w'} {U : I → C}

/-- A sheaf of abelian groups, written multiplicatively, as a presheaf of groups. -/
abbrev multiplicative (F : Sheaf J AddCommGrpCat.{w}) : Cᵒᵖ ⥤ GrpCat.{w} :=
  F.obj ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat

/-- The underlying presheaf of sets of a sheaf of abelian groups is a sheaf. Sections over `T`
correspond to homomorphisms from `ℤ` to `F(T)`. -/
theorem isSheaf_forget (F : Sheaf J AddCommGrpCat.{w}) :
    Presheaf.IsSheaf J (F.obj ⋙ forget AddCommGrpCat.{w}) := by
  rw [isSheaf_iff_isSheaf_of_type]
  refine Presieve.isSheaf_of_nat_equiv
    (P₁ := F.obj ⋙ coyoneda.obj (op (AddCommGrpCat.of (ULift.{w} ℤ))))
    (fun X ↦ (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op X))).toEquiv) ?_
    (F.property (AddCommGrpCat.of (ULift.{w} ℤ)))
  intro X Y f x
  rfl

/-- The underlying presheaf of sets of `multiplicative F` is a sheaf. -/
theorem isSheaf_multiplicative (F : Sheaf J AddCommGrpCat.{w}) :
    Presheaf.IsSheaf J (multiplicative F ⋙ forget GrpCat.{w}) :=
  isSheaf_forget F

/-- The value of a cocycle of a sheaf of abelian groups, written additively. -/
def addEv (γ : OneCocycle (multiplicative F) U) (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    F.obj.obj (op T) :=
  Multiplicative.toAdd (show Multiplicative (F.obj.obj (op T)) from γ.ev i j a b)

/-- Two cocycles with the same additive values are equal. -/
theorem cocycle_ext_addEv {γ γ' : OneCocycle (multiplicative F) U}
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j), addEv γ i j a b = addEv γ' i j a b) :
    γ = γ' :=
  cocycle_ext h

/-- The values of a cocycle are compatible with restriction. -/
theorem map_addEv (γ : OneCocycle (multiplicative F) U) (i j : I) {T V : C} (f : V ⟶ T)
    (a : T ⟶ U i) (b : T ⟶ U j) :
    F.obj.map f.op (addEv γ i j a b) = addEv γ i j (f ≫ a) (f ≫ b) :=
  γ.ev_precomp i j f a b

/-- The cocycle condition, written additively. -/
theorem addEv_add_addEv (γ : OneCocycle (multiplicative F) U) (i j k : I) {T : C} (a : T ⟶ U i)
    (b : T ⟶ U j) (c : T ⟶ U k) : addEv γ i j a b + addEv γ j k b c = addEv γ i k a c :=
  γ.ev_trans i j k a b c

/-- The abelian group structure on the cocycles of a sheaf of abelian groups. -/
instance : CommGroup (OneCocycle (multiplicative F) U) where
  mul γ γ' :=
    { toOneCochain := γ.toOneCochain * γ'.toOneCochain
      ev_trans i j k T a b c := by
        change addEv γ i j a b + addEv γ' i j a b + (addEv γ j k b c + addEv γ' j k b c) =
          addEv γ i k a c + addEv γ' i k a c
        rw [← addEv_add_addEv γ i j k a b c, ← addEv_add_addEv γ' i j k a b c]
        abel }
  inv γ :=
    { toOneCochain := γ.toOneCochain⁻¹
      ev_trans i j k T a b c := by
        change -addEv γ i j a b + -addEv γ j k b c = -addEv γ i k a c
        rw [← addEv_add_addEv γ i j k a b c]
        abel }
  mul_assoc γ₁ γ₂ γ₃ := cocycle_ext fun i j _ a b ↦
    mul_assoc (γ₁.ev i j a b) (γ₂.ev i j a b) (γ₃.ev i j a b)
  one_mul γ := cocycle_ext fun i j _ a b ↦ one_mul (γ.ev i j a b)
  mul_one γ := cocycle_ext fun i j _ a b ↦ mul_one (γ.ev i j a b)
  inv_mul_cancel γ := cocycle_ext fun i j _ a b ↦ inv_mul_cancel (γ.ev i j a b)
  mul_comm γ γ' := cocycle_ext_addEv fun i j _ a b ↦ add_comm (addEv γ i j a b) (addEv γ' i j a b)

/-- The trivial cocycle has the value `0`. -/
@[simp]
theorem addEv_one (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    addEv (1 : OneCocycle (multiplicative F) U) i j a b = 0 := rfl

/-- The values of a product of cocycles are the sums of the values. -/
@[simp]
theorem addEv_mul (γ γ' : OneCocycle (multiplicative F) U) (i j : I) {T : C} (a : T ⟶ U i)
    (b : T ⟶ U j) : addEv (γ * γ') i j a b = addEv γ i j a b + addEv γ' i j a b := rfl

/-- The values of the inverse of a cocycle. -/
@[simp]
theorem addEv_inv (γ : OneCocycle (multiplicative F) U) (i j : I) {T : C} (a : T ⟶ U i)
    (b : T ⟶ U j) : addEv γ⁻¹ i j a b = -addEv γ i j a b := rfl

/-- Two cocycles of a sheaf of abelian groups are cohomologous if and only if their quotient is
cohomologous to the trivial cocycle. -/
theorem isCohomologous_iff_div (γ γ' : OneCocycle (multiplicative F) U) :
    γ.IsCohomologous γ' ↔ OneCocycle.IsCohomologous 1 (γ' / γ) := by
  refine exists_congr fun α ↦ forall₅_congr fun i j T a b ↦ ?_
  let x : F.obj.obj (op T) := F.obj.map a.op (show F.obj.obj (op (U i)) from α i)
  let y : F.obj.obj (op T) := F.obj.map b.op (show F.obj.obj (op (U j)) from α j)
  change x + addEv γ i j a b = addEv γ' i j a b + y ↔
    x + 0 = addEv (γ' / γ) i j a b + y
  rw [div_eq_mul_inv, addEv_mul, addEv_inv, add_zero, ← eq_sub_iff_add_eq]
  constructor <;> rintro h <;> rw [h] <;> abel

/-- The image of a cocycle under a morphism of sheaves of abelian groups. -/
def mapCocycle (φ : F ⟶ F') (γ : OneCocycle (multiplicative F) U) :
    OneCocycle (multiplicative F') U where
  ev i j T a b := Multiplicative.ofAdd (φ.hom.app (op T) (addEv γ i j a b))
  ev_precomp i j T T' f a b := by
    change F'.obj.map f.op (φ.hom.app _ (addEv γ i j a b)) = φ.hom.app _ (addEv γ i j _ _)
    rw [← map_addEv]
    exact (ConcreteCategory.congr_hom (φ.hom.naturality f.op) _).symm
  ev_trans i j k T a b c := by
    change φ.hom.app _ (addEv γ i j a b) + φ.hom.app _ (addEv γ j k b c) =
      φ.hom.app _ (addEv γ i k a c)
    rw [← map_add, addEv_add_addEv]

/-- The values of the image of a cocycle. -/
@[simp]
theorem addEv_mapCocycle (φ : F ⟶ F') (γ : OneCocycle (multiplicative F) U) (i j : I) {T : C}
    (a : T ⟶ U i) (b : T ⟶ U j) :
    addEv (mapCocycle φ γ) i j a b = φ.hom.app (op T) (addEv γ i j a b) := rfl

/-- The identity morphism does not change a cocycle. -/
@[simp]
theorem mapCocycle_id (γ : OneCocycle (multiplicative F) U) : mapCocycle (𝟙 F) γ = γ := rfl

/-- The image of a cocycle under a composition. -/
theorem mapCocycle_comp (φ : F ⟶ F') (ψ : F' ⟶ F'') (γ : OneCocycle (multiplicative F) U) :
    mapCocycle (φ ≫ ψ) γ = mapCocycle ψ (mapCocycle φ γ) := rfl

/-- The image of a product of cocycles. -/
theorem mapCocycle_mul (φ : F ⟶ F') (γ γ' : OneCocycle (multiplicative F) U) :
    mapCocycle φ (γ * γ') = mapCocycle φ γ * mapCocycle φ γ' :=
  cocycle_ext_addEv fun i j T a b ↦ by simp

/-- The zero morphism sends every cocycle to the trivial one. -/
@[simp]
theorem mapCocycle_zero (γ : OneCocycle (multiplicative F) U) :
    mapCocycle (0 : F ⟶ F') γ = 1 := rfl

/-- The image of a cocycle under a sum of morphisms. -/
theorem mapCocycle_add (φ ψ : F ⟶ F') (γ : OneCocycle (multiplicative F) U) :
    mapCocycle (φ + ψ) γ = mapCocycle φ γ * mapCocycle ψ γ := rfl

end SheafTorsors
