/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import SheafTorsors.Classification

/-!
# Refinement of the covering family

Let `U : I → C` and `U' : I' → C` be families of objects. A refinement from `U` to `U'` consists of a
map `r : I' → I` and morphisms `f i : U' i ⟶ U (r i)`. Cocycles with respect to `U` can be restricted
along a refinement to cocycles with respect to `U'`.

## Main results

* `nonempty_iso_twist_refineCocycle`: restriction of a cocycle does not change the twisted sheaf.
* `h1Refine_injective`: if `G` is a sheaf and both families cover the terminal object, the induced
  map `H1 G U → H1 G U'` is injective.
* `h1Refine_eq`: the induced map does not depend on the choice of `r` and `f`.
-/

@[expose] public section

noncomputable section

universe w'' w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
variable {I : Type w'} {U : I → C} {I' : Type w''} {U' : I' → C}
variable (r : I' → I) (f : ∀ i, U' i ⟶ U (r i))

/-- The restriction of a cocycle along a refinement of the family of objects. -/
def refineCocycle (γ : OneCocycle G U) : OneCocycle G U' where
  ev i j _ a b := γ.ev (r i) (r j) (a ≫ f i) (b ≫ f j)
  ev_precomp i j _ _ φ a b := by rw [γ.ev_precomp, Category.assoc, Category.assoc]
  ev_trans i j k _ a b c := γ.ev_trans _ _ _ _ _ _

/-- The values of the restriction of a cocycle. -/
@[simp]
theorem refineCocycle_ev (γ : OneCocycle G U) (i j : I') {T : C} (a : T ⟶ U' i) (b : T ⟶ U' j) :
    (refineCocycle r f γ).ev i j a b = γ.ev (r i) (r j) (a ≫ f i) (b ≫ f j) := rfl

/-- The restriction of the cocycle of a torsor with sections is the cocycle of the same torsor with
the restricted sections. -/
theorem cocycle_map (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) :
    P.cocycle (fun i ↦ P.presheaf.map (f i).op (s (r i))) = refineCocycle r f (P.cocycle s) := by
  refine (P.cocycle_eq_iff _ _).2 fun i j T a b ↦ ?_
  rw [map_map, map_map, refineCocycle_ev, P.cocycle_smul]

/-- Restrictions of cohomologous cocycles are cohomologous. -/
theorem isCohomologous_refineCocycle {γ γ' : OneCocycle G U} (h : γ.IsCohomologous γ') :
    (refineCocycle r f γ).IsCohomologous (refineCocycle r f γ') := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun i ↦ G.map (f i).op (α (r i)), fun i j T a b ↦ ?_⟩
  rw [map_map_grp, map_map_grp]
  exact hα _ _ _ _

/-- The map on cohomology sets which is induced by a refinement. -/
def h1Refine (x : H1 G U) : H1 G U' :=
  Quot.lift (fun γ ↦ (refineCocycle r f γ).class)
    (fun _ _ h ↦ (isCohomologous_refineCocycle r f h).class_eq) x

/-- The map `h1Refine` on the class of a cocycle. -/
@[simp]
theorem h1Refine_class (γ : OneCocycle G U) : h1Refine r f γ.class = (refineCocycle r f γ).class :=
  rfl

variable (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (hU : J.CoversTop U)
  (hU' : J.CoversTop U')

/-- **Refinement does not change the twisted sheaf**, up to isomorphism of torsors. -/
theorem nonempty_iso_twist_refineCocycle (γ : OneCocycle G U) :
    Nonempty (twist hG hU γ ≅ twist hG hU' (refineCocycle r f γ)) := by
  rw [nonempty_iso_twist_iff hG hU' _
      (fun i ↦ (twist hG hU γ).presheaf.map (f i).op (twistCanonical hG hU γ (r i))),
    cocycle_map, cocycle_twist]
  exact (OneCocycle.equivalence_isCohomologous G U').refl _

include hG hU hU' in
/-- Two cocycles of a sheaf of groups with respect to a covering family are cohomologous if their
restrictions to a finer covering family are. -/
theorem isCohomologous_refineCocycle_iff (γ γ' : OneCocycle G U) :
    (refineCocycle r f γ).IsCohomologous (refineCocycle r f γ') ↔ γ.IsCohomologous γ' := by
  refine ⟨fun h ↦ ?_, isCohomologous_refineCocycle r f⟩
  rw [isCohomologous_iff_nonempty_iso hG hU'] at h
  rw [isCohomologous_iff_nonempty_iso hG hU]
  obtain ⟨e⟩ := nonempty_iso_twist_refineCocycle r f hG hU hU' γ
  obtain ⟨e'⟩ := nonempty_iso_twist_refineCocycle r f hG hU hU' γ'
  exact h.map fun h ↦ e ≪≫ h ≪≫ e'.symm

include hG hU hU' in
/-- **Restriction to a finer covering family is injective on `H1`.** -/
theorem h1Refine_injective : Function.Injective (h1Refine r f : H1 G U → H1 G U') := by
  rintro ⟨γ⟩ ⟨γ'⟩ h
  exact ((isCohomologous_refineCocycle_iff r f hG hU hU' γ γ').1
    ((OneCocycle.class_eq_iff _ _).1 h)).class_eq

/-- The map on cohomology sets does not depend on the choice of the refinement. Here `G` need not be
a sheaf, and the families need not cover the terminal object. -/
theorem h1Refine_eq (r' : I' → I) (f' : ∀ i, U' i ⟶ U (r' i)) :
    (h1Refine r f : H1 G U → H1 G U') = h1Refine r' f' := by
  funext x
  obtain ⟨γ⟩ := x
  refine OneCocycle.IsCohomologous.class_eq
    ⟨fun i ↦ γ.ev (r' i) (r i) (f' i) (f i), fun i j T a b ↦ ?_⟩
  rw [refineCocycle_ev, refineCocycle_ev, γ.ev_precomp, γ.ev_precomp, γ.ev_trans, γ.ev_trans]

end SheafTorsors
