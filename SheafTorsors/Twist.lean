/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Logic.Small.Basic
public import SheafTorsors.Cocycle
public import SheafTorsors.Gluing

/-!
# The torsor attached to a cocycle

Let `γ` be a 1-cocycle of a sheaf of groups `G` with respect to a family `U : I → C` which covers the
terminal object. The twisted sheaf has as sections over `T` the families `x i b`, indexed by the
objects `V` over `T` and the morphisms `b : V ⟶ U i`, of sections of `G` over `V` which are
compatible with restriction and satisfy `x i b * γ i j b c = x j c`. The sheaf `G` acts by
multiplication on the left.

## Main definitions and results

* `TwistSection γ T`: the set of these families. It does not depend on `J`.
* `TwistSection.equivOfHom`: a morphism `T ⟶ U i` identifies `TwistSection γ T` with `G(T)`.
* `TwistSection.existsUnique_smul_eq`: the action of `G(T)` is simply transitive.
* `twist`: the torsor attached to a cocycle. A priori `TwistSection γ T` lives in the universe
  `max u v w w'`. By simple transitivity it has at most as many elements as `G(T)`, so that the
  torsor can be defined with values in the universe `Type w` of `G`.
* `twist_isTrivializedBy`: the twisted sheaf has sections over each `U i`.
* `cocycle_twist`: the cocycle of the twisted sheaf with its canonical sections is `γ`.
* `Torsor.toTwist`: the isomorphism from a torsor with sections to the twisted sheaf of its cocycle.
-/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}
variable {I : Type w'} {U : I → C}

/-- Restriction along a composition, for sections of a presheaf of groups. -/
theorem map_map_grp {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (x : G.obj (op X)) :
    G.map g.op (G.map f.op x) = G.map (g ≫ f).op x := by
  simp

/-- A section over `T` of the sheaf twisted by a cocycle `γ`: sections `val a i b` of `G` over `V`
for all `a : V ⟶ T` and `b : V ⟶ U i`, compatible with restriction, such that multiplication by the
cocycle on the right changes the index. -/
@[ext]
structure TwistSection (γ : OneCocycle G U) (T : C) where
  /-- The component at `a : V ⟶ T` and `b : V ⟶ U i`. -/
  val ⦃V : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i) : G.obj (op V)
  /-- The components are compatible with restriction. -/
  map_val ⦃V W : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i) (f : W ⟶ V) :
    G.map f.op (val a i b) = val (f ≫ a) i (f ≫ b)
  /-- The cocycle relates the components for different indices. -/
  val_mul ⦃V : C⦄ (a : V ⟶ T) (i j : I) (b : V ⟶ U i) (c : V ⟶ U j) :
    val a i b * γ.ev i j b c = val a j c

namespace TwistSection

variable {γ : OneCocycle G U} {T : C}

/-- Restriction of a section of the twisted sheaf. -/
@[simps]
def pull {V : C} (f : V ⟶ T) (x : TwistSection γ T) : TwistSection γ V where
  val _ a i b := x.val (a ≫ f) i b
  map_val _ _ a i b g := by simpa only [Category.assoc] using x.map_val (a ≫ f) i b g
  val_mul _ a i j b c := x.val_mul (a ≫ f) i j b c

/-- The action of `G` on the twisted sheaf by left multiplication. -/
instance : MulAction (G.obj (op T)) (TwistSection γ T) where
  smul g x :=
    { val _ a i b := G.map a.op g * x.val a i b
      map_val _ _ a i b f := by rw [map_mul, map_map_grp, x.map_val]
      val_mul _ a i j b c := by rw [mul_assoc, x.val_mul] }
  one_smul x := by
    ext V a i b
    exact (congrArg (· * x.val a i b) (map_one (G.map a.op).hom)).trans (one_mul _)
  mul_smul g h x := by
    ext V a i b
    exact (congrArg (· * x.val a i b) (map_mul (G.map a.op).hom g h)).trans (mul_assoc _ _ _)

/-- The components of `g • x`. -/
@[simp]
theorem smul_val (g : G.obj (op T)) (x : TwistSection γ T) {V : C} (a : V ⟶ T) (i : I)
    (b : V ⟶ U i) : (g • x).val a i b = G.map a.op g * x.val a i b := rfl

/-- The action is compatible with restriction. -/
theorem pull_smul {V : C} (f : V ⟶ T) (g : G.obj (op T)) (x : TwistSection γ T) :
    (g • x).pull f = G.map f.op g • x.pull f := by
  ext W a i b
  simp only [pull_val, smul_val, map_map_grp]

/-- **Local trivialization.** A morphism `a : T ⟶ U i` identifies the sections over `T` of the
twisted sheaf with the sections of `G`. A section `g` corresponds to the family with components
`g|_V * γ i j a|_V c`. -/
def equivOfHom (γ : OneCocycle G U) (i : I) (a : T ⟶ U i) : TwistSection γ T ≃ G.obj (op T) where
  toFun x := x.val (𝟙 T) i a
  invFun g :=
    { val _ b j c := G.map b.op g * γ.ev i j (b ≫ a) c
      map_val _ _ b j c f := by
        rw [map_mul, map_map_grp, γ.ev_precomp, Category.assoc]
      val_mul _ b j k c d := by rw [mul_assoc, γ.ev_trans] }
  left_inv x := by
    ext V b j c
    change G.map b.op (x.val (𝟙 T) i a) * _ = _
    rw [x.map_val, Category.comp_id, x.val_mul]
  right_inv g := by simp

/-- The components of the section which corresponds to `g : G(T)` under a morphism `T ⟶ U i`. -/
@[simp]
theorem equivOfHom_symm_val (γ : OneCocycle G U) (i : I) (a : T ⟶ U i) (g : G.obj (op T)) {V : C}
    (b : V ⟶ T) (j : I) (c : V ⟶ U j) :
    ((equivOfHom γ i a).symm g).val b j c = G.map b.op g * γ.ev i j (b ≫ a) c := rfl

/-- The local trivializations are equivariant. -/
theorem equivOfHom_smul (i : I) (a : T ⟶ U i) (g : G.obj (op T)) (x : TwistSection γ T) :
    equivOfHom γ i a (g • x) = g * equivOfHom γ i a x := by
  simp [equivOfHom]

/-- The local trivializations are compatible with restriction. -/
theorem equivOfHom_pull (i : I) (a : T ⟶ U i) {V : C} (f : V ⟶ T) (x : TwistSection γ T) :
    equivOfHom γ i (f ≫ a) (x.pull f) = G.map f.op (equivOfHom γ i a x) := by
  simp [equivOfHom, x.map_val]

/-- The action of `G` on the twisted sheaf is simply transitive on the sections over each object.
Locally the section which moves `x` to `y` is `y i b * (x i b)⁻¹`. -/
theorem existsUnique_smul_eq (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (hU : J.CoversTop U)
    (x y : TwistSection γ T) : ∃! g : G.obj (op T), g • x = y := by
  obtain ⟨g, hg⟩ : ∃ g : G.obj (op T), ∀ ⦃V : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i),
      G.map a.op g = y.val a i b * (x.val a i b)⁻¹ := by
    refine exists_map_eq_of_coversTop hG hU
      (fun V a i b ↦ (y.val a i b * (x.val a i b)⁻¹ : G.obj (op V))) (fun V W a i b f ↦ ?_)
      (fun V a i j b c ↦ ?_)
    · change G.map f.op (y.val a i b * (x.val a i b)⁻¹) = _
      rw [map_mul, map_inv, x.map_val, y.map_val]
    · rw [← x.val_mul a i j b c, ← y.val_mul a i j b c, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
  refine ⟨g, ?_, fun h hh ↦ ?_⟩
  · ext V a i b
    rw [smul_val, hg, inv_mul_cancel_right]
  · refine eq_of_coversTop hG hU fun V a i b ↦ ?_
    change G.map a.op h = G.map a.op g
    rw [hg a i b, ← hh, smul_val, mul_inv_cancel_right]

/-- The set of sections over `T` of the twisted sheaf is empty or in bijection with `G(T)`. -/
theorem small (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (hU : J.CoversTop U)
    (γ : OneCocycle G U) (T : C) : Small.{w} (TwistSection γ T) := by
  by_cases h : Nonempty (TwistSection γ T)
  · obtain ⟨x⟩ := h
    exact small_of_surjective (f := fun g : G.obj (op T) ↦ g • x)
      fun y ↦ (existsUnique_smul_eq hG hU x y).exists
  · rw [not_nonempty_iff] at h
    infer_instance

/-- Two sections of the twisted sheaf which agree on a covering sieve are equal. -/
theorem eq_of_pull_eq (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) {S : Sieve T} (hS : S ∈ J T)
    {x y : TwistSection γ T} (h : ∀ ⦃V : C⦄ (f : V ⟶ T), S f → x.pull f = y.pull f) : x = y := by
  ext V a i b
  refine eq_of_sieve hG (J.pullback_stable a hS) fun W f hf ↦ ?_
  change G.map f.op (x.val a i b) = G.map f.op (y.val a i b)
  simpa [x.map_val, y.map_val] using congr(($(h (f ≫ a) hf)).val (𝟙 W) i (f ≫ b))

/-- Compatible sections of the twisted sheaf over the members of a covering sieve can be glued. -/
theorem exists_pull_eq (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) {S : Sieve T} (hS : S ∈ J T)
    (y : ∀ ⦃V : C⦄ (f : V ⟶ T), S f → TwistSection γ V)
    (hy : ∀ ⦃V W : C⦄ (f : V ⟶ T) (g : W ⟶ V) (hf : S f),
      (y f hf).pull g = y (g ≫ f) (S.downward_closed hf g)) :
    ∃ x : TwistSection γ T, ∀ ⦃V : C⦄ (f : V ⟶ T) (hf : S f), x.pull f = y f hf := by
  -- glue the components separately over the pullbacks of the sieve
  have hval ⦃V : C⦄ (a : V ⟶ T) (i : I) (b : V ⟶ U i) : ∃ t : G.obj (op V),
      ∀ ⦃W : C⦄ (f : W ⟶ V) (hf : S (f ≫ a)),
        G.map f.op t = (y (f ≫ a) hf).val (𝟙 W) i (f ≫ b) := by
    refine exists_map_eq_of_sieve hG (J.pullback_stable a hS)
      (fun W f hf ↦ ((y (f ≫ a) hf).val (𝟙 W) i (f ≫ b) : G.obj (op W))) fun W W' f g hf ↦ ?_
    refine ((y (f ≫ a) hf).map_val _ _ _ _).trans ?_
    have h := congr(($(hy (f ≫ a) g hf)).val (𝟙 W') i (g ≫ f ≫ b))
    simpa using h
  choose t ht using hval
  refine ⟨⟨t, fun V W a i b f ↦ ?_, fun V a i j b c ↦ ?_⟩, fun V f hf ↦ ?_⟩
  · refine eq_of_sieve hG (J.pullback_stable (f ≫ a) hS) fun W' g hg ↦ ?_
    change G.map g.op (G.map f.op (t a i b)) = G.map g.op (t (f ≫ a) i (f ≫ b))
    have hg' : S ((g ≫ f) ≫ a) := by rwa [Category.assoc]
    rw [map_map_grp, ht a i b _ hg', ht _ _ _ g hg]
    simp
  · refine eq_of_sieve hG (J.pullback_stable a hS) fun W f hf ↦ ?_
    change G.map f.op (t a i b * γ.ev i j b c) = G.map f.op (t a j c)
    rw [map_mul, ht a i b f hf, ht a j c f hf, γ.ev_precomp, val_mul]
  · ext W a i b
    have h := ht (a ≫ f) i b (𝟙 W) (by simpa using S.downward_closed hf a)
    have h' := congr(($(hy f a hf)).val (𝟙 W) i b)
    simp at h h'
    exact h.trans h'.symm

/-- The canonical section over `U i` of the twisted sheaf, which corresponds to `1 : G(U i)` under
the local trivialization. Its components are `γ i j b c`. -/
def canonical (γ : OneCocycle G U) (i : I) : TwistSection γ (U i) :=
  (equivOfHom γ i (𝟙 (U i))).symm 1

/-- The components of the canonical section over `U i`. -/
@[simp]
theorem canonical_val (γ : OneCocycle G U) (i : I) {V : C} (b : V ⟶ U i) (j : I) (c : V ⟶ U j) :
    (canonical γ i).val b j c = γ.ev i j b c := by
  simp [canonical]

end TwistSection

/-! ### The twisted sheaf as a torsor -/

variable (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (hU : J.CoversTop U)

/-- **The torsor attached to a cocycle** `γ` of a sheaf of groups `G` with respect to a family `U`
which covers the terminal object. Its set of sections over `T` is in bijection with
`TwistSection γ T`, see `twistEquiv`. -/
def twist (γ : OneCocycle G U) : Torsor J G :=
  have := TwistSection.small hG hU γ
  let e (T : C) : Shrink.{w} (TwistSection γ T) ≃ TwistSection γ T := (equivShrink _).symm
  { presheaf :=
      { obj T := Shrink.{w} (TwistSection γ T.unop)
        map f := TypeCat.ofHom fun x ↦ (e _).symm ((e _ x).pull f.unop)
        map_id T := ConcreteCategory.hom_ext _ _ fun x ↦ (e _).injective <| by
          change e _ ((e _).symm _) = _
          rw [Equiv.apply_symm_apply]
          ext V a i b
          simp
        map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ (e _).injective <| by
          change e _ ((e _).symm _) = e _ ((e _).symm (TwistSection.pull _ (e _ ((e _).symm _))))
          simp only [Equiv.apply_symm_apply]
          ext V a i b
          simp }
    isSheaf := by
      rw [isSheaf_iff_isSheaf_of_type]
      intro T S hS y hy
      obtain ⟨x, hx⟩ := TwistSection.exists_pull_eq hG hS (fun V f hf ↦ e V (y f hf))
        (fun V W f g hf ↦ (e W).symm.injective <|
          ((Presieve.compatible_iff_sieveCompatible y).1 hy f g hf).symm.trans
            ((e W).symm_apply_apply _).symm)
      refine ⟨(e T).symm x, fun V f hf ↦ (e V).injective ?_, fun z hz ↦ (e T).injective ?_⟩
      · change e V ((e V).symm (TwistSection.pull f (e T ((e T).symm x)))) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx f hf]
      · rw [Equiv.apply_symm_apply]
        refine TwistSection.eq_of_pull_eq hG hS fun V f hf ↦ ?_
        rw [hx f hf, ← hz f hf]
        exact ((e V).apply_symm_apply _).symm
    mulAction T := (e T.unop).mulAction (G.obj (op T.unop))
    map_smul := by
      rintro ⟨T⟩ ⟨V⟩ f g x
      apply (e V).injective
      change e V ((e V).symm (TwistSection.pull f.unop (e T ((e T).symm (g • e T x))))) =
        e V ((e V).symm (G.map f g • e V ((e V).symm (TwistSection.pull f.unop (e T x)))))
      simp only [Equiv.apply_symm_apply]
      exact TwistSection.pull_smul f.unop g (e T x)
    existsUnique_smul_eq := by
      rintro ⟨T⟩ x y
      refine (existsUnique_congr fun g ↦ ?_).1
        (TwistSection.existsUnique_smul_eq hG hU (e T x) (e T y))
      exact (Equiv.symm_apply_eq _).symm
    locally_nonempty T :=
      ⟨Sieve.ofObjects U T, hU T, fun V _ ⟨i, ⟨b⟩⟩ ↦
        ⟨(e V).symm ((TwistSection.equivOfHom γ i b).symm 1)⟩⟩ }

/-- The sections of the twisted sheaf over `T` are the compatible families `TwistSection γ T`. -/
def twistEquiv (γ : OneCocycle G U) (T : C) :
    (twist hG hU γ).presheaf.obj (op T) ≃ TwistSection γ T :=
  have := TwistSection.small hG hU γ
  (equivShrink.{w} (TwistSection γ T)).symm

/-- The identification `twistEquiv` is compatible with restriction. -/
theorem twistEquiv_map (γ : OneCocycle G U) {T V : C} (f : V ⟶ T)
    (x : (twist hG hU γ).presheaf.obj (op T)) :
    twistEquiv hG hU γ V ((twist hG hU γ).presheaf.map f.op x) = (twistEquiv hG hU γ T x).pull f :=
  Equiv.apply_symm_apply (twistEquiv hG hU γ V) _

/-- The identification `twistEquiv` is equivariant. -/
theorem twistEquiv_smul (γ : OneCocycle G U) {T : C} (g : G.obj (op T))
    (x : (twist hG hU γ).presheaf.obj (op T)) :
    twistEquiv hG hU γ T (g • x) = g • twistEquiv hG hU γ T x :=
  Equiv.apply_symm_apply (twistEquiv hG hU γ T) _

/-- The canonical section over `U i` of the torsor attached to a cocycle. -/
def twistCanonical (γ : OneCocycle G U) (i : I) : (twist hG hU γ).presheaf.obj (op (U i)) :=
  (twistEquiv hG hU γ (U i)).symm (TwistSection.canonical γ i)

/-- The torsor attached to a cocycle with respect to `U` is trivialized by `U`. -/
theorem twist_isTrivializedBy (γ : OneCocycle G U) : (twist hG hU γ).IsTrivializedBy U :=
  fun i ↦ ⟨twistCanonical hG hU γ i⟩

/-- **The cocycle of the twisted sheaf** with respect to its canonical sections is the cocycle one
started with. -/
theorem cocycle_twist (γ : OneCocycle G U) :
    (twist hG hU γ).cocycle (twistCanonical hG hU γ) = γ := by
  refine ((twist hG hU γ).cocycle_eq_iff _ _).2 fun i j T a b ↦ ?_
  apply (twistEquiv hG hU γ T).injective
  rw [twistEquiv_smul, twistEquiv_map, twistEquiv_map, twistCanonical, twistCanonical,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext V c k d
  simp only [TwistSection.smul_val, TwistSection.pull_val, TwistSection.canonical_val,
    γ.ev_precomp, γ.ev_trans]

/-- The section of the twisted sheaf attached to a section `x` of a torsor `P` with sections `s i`
over the `U i`. Its components at `a : V ⟶ T` and `b : V ⟶ U i` move the restriction of `s i` to the
restriction of `x`. -/
@[simps]
def Torsor.toTwistSection (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) {T : C}
    (x : P.presheaf.obj (op T)) : TwistSection (P.cocycle s) T where
  val _ a i b := P.diff (P.presheaf.map b.op (s i)) (P.presheaf.map a.op x)
  map_val _ _ a i b f := by rw [P.map_diff, map_map, map_map]
  val_mul _ a i j b c := P.diff_mul_diff _ _ _

/-- The map `Torsor.toTwistSection` is compatible with restriction. -/
theorem Torsor.toTwistSection_map (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) {T V : C}
    (f : V ⟶ T) (x : P.presheaf.obj (op T)) :
    P.toTwistSection s (P.presheaf.map f.op x) = (P.toTwistSection s x).pull f := by
  ext W a i b
  simp only [toTwistSection_val, TwistSection.pull_val, map_map]

/-- The map `Torsor.toTwistSection` is equivariant. -/
theorem Torsor.toTwistSection_smul (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) {T : C}
    (g : G.obj (op T)) (x : P.presheaf.obj (op T)) :
    P.toTwistSection s (g • x) = g • P.toTwistSection s x := by
  ext V a i b
  simp only [toTwistSection_val, TwistSection.smul_val]
  rw [P.diff_eq_iff, mul_smul, P.diff_smul, P.map_smul]

/-- **Every torsor is a twisted sheaf.** A torsor with sections `s i` over the members of a covering
family maps to the twisted sheaf of its cocycle, by `Torsor.toTwistSection`. Like every morphism of
torsors this is an isomorphism. -/
def Torsor.toTwist (P : Torsor J G) (s : ∀ i, P.presheaf.obj (op (U i))) :
    P ⟶ twist hG hU (P.cocycle s) where
  hom :=
    { app T := TypeCat.ofHom fun x ↦ (twistEquiv hG hU _ T.unop).symm (P.toTwistSection s x)
      naturality := by
        rintro ⟨T⟩ ⟨V⟩ f
        refine ConcreteCategory.hom_ext _ _ fun x ↦ (twistEquiv hG hU _ V).injective ?_
        refine (Equiv.apply_symm_apply _ _).trans (.trans ?_ (twistEquiv_map hG hU _ f.unop _).symm)
        refine .trans ?_ (congrArg _ (Equiv.apply_symm_apply (twistEquiv hG hU _ T) _).symm)
        exact P.toTwistSection_map s f.unop x }
  map_smul := by
    rintro ⟨T⟩ g x
    refine (twistEquiv hG hU _ T).injective ?_
    refine (Equiv.apply_symm_apply _ _).trans (.trans ?_ (twistEquiv_smul hG hU _ g _).symm)
    refine .trans ?_ (congrArg _ (Equiv.apply_symm_apply (twistEquiv hG hU _ T) _).symm)
    exact P.toTwistSection_smul s g x

end SheafTorsors
