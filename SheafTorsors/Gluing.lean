/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Gluing sections of a sheaf of sets

Two convenient forms of the sheaf condition for a presheaf `F` of sets on a site `(C, J)`:

* `exists_map_eq_of_sieve`: gluing over a covering sieve;
* `exists_map_eq_of_coversTop`: gluing over the objects which map to a member of a family `U`, where
  `U` covers the terminal object. The local sections are indexed by the morphisms `b : V ⟶ U i` and
  must not depend on them.

The uniqueness statements are `eq_of_sieve` and `eq_of_coversTop`.
-/

@[expose] public section

universe w' w v u

open CategoryTheory Opposite

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type w}

/-- Two sections of a sheaf which agree on a covering sieve are equal. -/
theorem eq_of_sieve (hF : Presheaf.IsSheaf J F) {T : C} {S : Sieve T} (hS : S ∈ J T)
    {x y : F.obj (op T)} (h : ∀ ⦃V : C⦄ (a : V ⟶ T), S a → F.map a.op x = F.map a.op y) : x = y :=
  ((isSheaf_iff_isSheaf_of_type J F).1 hF S hS).isSeparatedFor.ext fun _ a ha ↦ h a ha

/-- Compatible sections over the members of a covering sieve can be glued. -/
theorem exists_map_eq_of_sieve (hF : Presheaf.IsSheaf J F) {T : C} {S : Sieve T} (hS : S ∈ J T)
    (x : ∀ ⦃V : C⦄ (a : V ⟶ T), S a → F.obj (op V))
    (hx : ∀ ⦃V W : C⦄ (a : V ⟶ T) (b : W ⟶ V) (ha : S a),
      F.map b.op (x a ha) = x (b ≫ a) (S.downward_closed ha b)) :
    ∃ t : F.obj (op T), ∀ ⦃V : C⦄ (a : V ⟶ T) (ha : S a), F.map a.op t = x a ha := by
  have hF' := (isSheaf_iff_isSheaf_of_type J F).1 hF S hS
  let x' : Presieve.FamilyOfElements F S.arrows := fun V a ha ↦ x a ha
  have hx' : x'.Compatible :=
    (Presieve.compatible_iff_sieveCompatible x').2 fun V W a b ha ↦ (hx a b ha).symm
  exact ⟨hF'.amalgamate x' hx', fun V a ha ↦ hF'.valid_glue hx' a ha⟩

variable {I : Type w'} {U : I → C}

/-- Two sections of a sheaf over `T` are equal if their restrictions to all objects `V` over `T`
which map to a member of `U` agree. Here `U` covers the terminal object. -/
theorem eq_of_coversTop (hF : Presheaf.IsSheaf J F) (hU : J.CoversTop U) {T : C}
    {x y : F.obj (op T)}
    (h : ∀ ⦃V : C⦄ (a : V ⟶ T) (i : I), (V ⟶ U i) → F.map a.op x = F.map a.op y) : x = y :=
  eq_of_sieve hF (hU T) fun _ a ⟨i, ⟨b⟩⟩ ↦ h a i b

/-- Let `U` cover the terminal object. Sections `x a i b` of a sheaf over `V`, given for all
`a : V ⟶ T` and `b : V ⟶ U i`, come from one section over `T` if they are compatible with
restriction and do not depend on `i` and `b`. -/
theorem exists_map_eq_of_coversTop (hF : Presheaf.IsSheaf J F) (hU : J.CoversTop U) {T : C}
    (x : ∀ ⦃V : C⦄ (_ : V ⟶ T) (i : I) (_ : V ⟶ U i), F.obj (op V))
    (hx : ∀ ⦃V W : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i) (f : W ⟶ V),
      F.map f.op (x a i b) = x (f ≫ a) i (f ≫ b))
    (hx' : ∀ ⦃V : C⦄ (a : V ⟶ T) (i j : I) (b : V ⟶ U i) (c : V ⟶ U j), x a i b = x a j c) :
    ∃ t : F.obj (op T), ∀ ⦃V : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i), F.map a.op t = x a i b := by
  obtain ⟨t, ht⟩ := exists_map_eq_of_sieve hF (hU T)
    (fun V a ha ↦ x a ha.choose ha.choose_spec.some)
    (fun V W a b ha ↦ (hx a _ _ b).trans (hx' _ _ _ _ _))
  exact ⟨t, fun V a i b ↦ (ht a ⟨i, ⟨b⟩⟩).trans (hx' _ _ _ _ _)⟩

end SheafTorsors
