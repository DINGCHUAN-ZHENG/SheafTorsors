/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Abel
public import SheafTorsors.Additive
public import SheafTorsors.Gluing
public import SheafTorsors.Twist

/-!
# The extension of `ℤ` attached to a cocycle of a sheaf of abelian groups

Let `F` be a sheaf of abelian groups on a site `(C, J)` and let `γ` be a 1-cocycle of `F` with
respect to a family `U : I → C`. For an object `T` consider the pairs `(n, x)` of an integer `n` and
a family `x i b` of sections of `F`, indexed by the objects `V` over `T` and the morphisms
`b : V ⟶ U i`, which are compatible with restriction and satisfy `x i b + n • γ i j b c = x j c`.
They form an abelian group `extensionSections γ T`. The families with `n = 1` are the sections of the
twisted sheaf (`fiberOneEquiv`), and the families with `n = 0` are the sections of `F` if `U` covers
the terminal object (`exists_incl_eq`).

Given a cover `hU : J.CoversTop U`, the groups `extensionSections γ T` are small relative to
the universe of `F`. The presheaf `extensionPresheaf hU γ` takes values in this universe.
-/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory Opposite PresheafOfGroups

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F F' : Sheaf J AddCommGrpCat.{w}} {I : Type w'} {U : I → C}

/-- The sections over `T` of the extension attached to a cocycle `γ`: pairs `(n, x)` of an integer
and a compatible family of sections such that `x i b + n • γ i j b c = x j c`. -/
def extensionSections (γ : OneCocycle (multiplicative F) U) (T : C) :
    AddSubgroup (ℤ × ((V : C) → (V ⟶ T) → (i : I) → (V ⟶ U i) → F.obj.obj (op V))) where
  carrier := {x |
    (∀ (V W : C) (a : V ⟶ T) (i : I) (b : V ⟶ U i) (f : W ⟶ V),
      F.obj.map f.op (x.2 V a i b) = x.2 W (f ≫ a) i (f ≫ b)) ∧
    ∀ (V : C) (a : V ⟶ T) (i j : I) (b : V ⟶ U i) (c : V ⟶ U j),
      x.2 V a i b + x.1 • addEv γ i j b c = x.2 V a j c}
  zero_mem' := ⟨fun _ _ _ _ _ _ ↦ map_zero _, fun _ _ _ _ _ _ ↦ by simp⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun V W a i b f ↦ ?_, fun V a i j b c ↦ ?_⟩
    · change F.obj.map f.op (x.2 V a i b + y.2 V a i b) = x.2 _ _ _ _ + y.2 _ _ _ _
      rw [map_add, hx.1, hy.1]
    · change x.2 V a i b + y.2 V a i b + (x.1 + y.1) • addEv γ i j b c = x.2 _ _ _ _ + y.2 _ _ _ _
      rw [← hx.2 V a i j b c, ← hy.2 V a i j b c, add_zsmul]
      abel
  neg_mem' {x} hx := by
    refine ⟨fun V W a i b f ↦ ?_, fun V a i j b c ↦ ?_⟩
    · change F.obj.map f.op (-x.2 V a i b) = -x.2 _ _ _ _
      rw [map_neg, hx.1]
    · change -x.2 V a i b + (-x.1) • addEv γ i j b c = -x.2 _ _ _ _
      rw [← hx.2 V a i j b c, neg_zsmul]
      abel

namespace ExtensionSections

variable {γ : OneCocycle (multiplicative F) U} {T : C}

/-- Two sections of the extension with equal degree and equal components are equal. -/
theorem ext {x y : extensionSections γ T} (h : x.1.1 = y.1.1)
    (h' : ∀ (V : C) (a : V ⟶ T) (i : I) (b : V ⟶ U i), x.1.2 V a i b = y.1.2 V a i b) : x = y :=
  Subtype.ext <| Prod.ext h <| by
    funext V a i b
    exact h' V a i b

variable (γ) in
/-- Restriction of sections of the extension. -/
def pull {V : C} (f : V ⟶ T) : extensionSections γ T →+ extensionSections γ V where
  toFun x := ⟨(x.1.1, fun W a i b ↦ x.1.2 W (a ≫ f) i b),
    fun V W a i b g ↦ by simpa only [Category.assoc] using x.2.1 V W (a ≫ f) i b g,
    fun V a i j b c ↦ x.2.2 V (a ≫ f) i j b c⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction along the identity does nothing. -/
theorem pull_id (x : extensionSections γ T) : pull γ (𝟙 T) x = x :=
  ext rfl fun V a i b ↦ congrArg (fun c ↦ x.1.2 V c i b) (Category.comp_id a)

/-- Restriction along a composition. -/
theorem pull_pull {V W : C} (f : V ⟶ T) (g : W ⟶ V) (x : extensionSections γ T) :
    pull γ g (pull γ f x) = pull γ (g ≫ f) x :=
  ext rfl fun V' a i b ↦ congrArg (fun c ↦ x.1.2 V' c i b) (Category.assoc a g f)

variable (γ T) in
/-- The degree of a section `(n, x)` of the extension is `n`. -/
def degree : extensionSections γ T →+ ℤ :=
  (AddMonoidHom.fst _ _).comp (extensionSections γ T).subtype

variable (γ T) in
/-- A section of `F` over `T` defines a section of degree `0` of the extension. Its components are
the restrictions. -/
def incl : F.obj.obj (op T) →+ extensionSections γ T where
  toFun t := ⟨(0, fun _ a _ _ ↦ F.obj.map a.op t), fun V W a i b f ↦ by simp,
    fun V a i j b c ↦ by simp⟩
  map_zero' := ext rfl fun _ _ _ _ ↦ map_zero _
  map_add' x y := ext rfl fun _ _ _ _ ↦ map_add _ _ _

/-- The homomorphism `incl` is compatible with restriction. -/
theorem pull_incl {V : C} (f : V ⟶ T) (t : F.obj.obj (op T)) :
    pull γ f (incl γ T t) = incl γ V (F.obj.map f.op t) :=
  ext rfl fun W a i b ↦ by
    change F.obj.map (a ≫ f).op t = F.obj.map a.op (F.obj.map f.op t)
    simp

variable (γ) in
/-- A morphism `T ⟶ U i` defines a section over `T` of every degree `n`, with components
`n • γ i j`. -/
def lift (i : I) (a : T ⟶ U i) (n : ℤ) : extensionSections γ T :=
  ⟨(n, fun _ b j c ↦ n • addEv γ i j (b ≫ a) c), fun V W b j c f ↦ by
    change F.obj.map f.op (n • _) = n • _
    rw [map_zsmul, map_addEv, Category.assoc], fun V b j k c d ↦ by
    change n • _ + n • _ = n • _
    rw [← zsmul_add, addEv_add_addEv]⟩

/-- The sections `lift` are compatible with restriction. -/
theorem pull_lift (i : I) (a : T ⟶ U i) (n : ℤ) {V : C} (f : V ⟶ T) :
    pull γ f (lift γ i a n) = lift γ i (f ≫ a) n :=
  ext rfl fun W b j c ↦ by
    change n • addEv γ i j ((b ≫ f) ≫ a) c = n • addEv γ i j (b ≫ f ≫ a) c
    rw [Category.assoc]

/-- The sections `lift` of degree `1` for two indices differ by the value of the cocycle. -/
theorem lift_sub_lift (i j : I) (a : T ⟶ U i) (b : T ⟶ U j) :
    lift γ i a 1 - lift γ j b 1 = incl γ T (addEv γ i j a b) :=
  ext (sub_self _) fun V c k d ↦ by
    change (1 : ℤ) • addEv γ i k (c ≫ a) d - (1 : ℤ) • addEv γ j k (c ≫ b) d =
      F.obj.map c.op (addEv γ i j a b)
    rw [map_addEv, one_zsmul, one_zsmul, sub_eq_iff_eq_add, addEv_add_addEv]

/-- The homomorphism `incl` is injective if `U` covers the terminal object. -/
theorem incl_injective (hU : J.CoversTop U) : Function.Injective (incl γ T) := fun _ _ h ↦
  eq_of_coversTop (isSheaf_forget F) hU fun V a i b ↦
    congrArg (fun z : extensionSections γ T ↦ z.1.2 V a i b) h

/-- A section of degree `0` of the extension comes from `F` if `U` covers the terminal object. -/
theorem exists_incl_eq (hU : J.CoversTop U) (x : extensionSections γ T) (hx : degree γ T x = 0) :
    ∃ t, incl γ T t = x := by
  obtain ⟨t, ht⟩ := exists_map_eq_of_coversTop (isSheaf_forget F) hU (T := T)
    (fun V a i b ↦ x.1.2 V a i b) (fun V W a i b f ↦ x.2.1 V W a i b f) (fun V a i j b c ↦ by
      have h := x.2.2 V a i j b c
      have hx' : x.1.1 = 0 := hx
      rwa [hx', zero_zsmul, add_zero] at h)
  exact ⟨t, ext hx.symm fun V a i b ↦ ht a i b⟩

/-- For a covering family, the group of sections over `T` is an extension of a subgroup of `ℤ`
by `F(T)`, so it is small relative to the universe of `F`. -/
theorem small (hU : J.CoversTop U) (γ : OneCocycle (multiplicative F) U) (T : C) :
    Small.{w} (extensionSections γ T) := by
  classical
  let s (n : ℤ) : extensionSections γ T := if h : ∃ x, degree γ T x = n then h.choose else 0
  refine small_of_surjective (α := F.obj.obj (op T) × ℤ) (f := fun p ↦ incl γ T p.1 + s p.2) ?_
  intro x
  have h : ∃ y, degree γ T y = degree γ T x := ⟨x, rfl⟩
  have hs : degree γ T (s (degree γ T x)) = degree γ T x := by
    rw [show s (degree γ T x) = h.choose from dite_eq_left h]
    exact h.choose_spec
  obtain ⟨t, ht⟩ := exists_incl_eq hU (x - s (degree γ T x)) (by rw [map_sub, hs, sub_self])
  exact ⟨(t, degree γ T x), by simp [ht]⟩

/-- A morphism of sheaves maps the extension attached to `γ` to the extension attached to the image
of `γ`. -/
def map (φ : F ⟶ F') : extensionSections γ T →+ extensionSections (mapCocycle φ γ) T where
  toFun x := ⟨(x.1.1, fun V a i b ↦ φ.hom.app (op V) (x.1.2 V a i b)), fun V W a i b f ↦ by
    change F'.obj.map f.op (φ.hom.app _ _) = φ.hom.app _ _
    rw [← x.2.1]
    exact (ConcreteCategory.congr_hom (φ.hom.naturality f.op) _).symm, fun V a i j b c ↦ by
    change φ.hom.app _ _ + x.1.1 • φ.hom.app _ _ = φ.hom.app _ _
    rw [← map_zsmul, ← map_add, x.2.2]⟩
  map_zero' := ext rfl fun _ _ _ _ ↦ map_zero _
  map_add' x y := ext rfl fun _ _ _ _ ↦ map_add _ _ _

variable (γ T) in
/-- If `γ i j a b = α i|_a - α j|_b` for sections `α i` of `F` over the `U i`, then the families
`-n • α i|_b` define a homomorphism from `ℤ` to the sections of the extension. -/
def ofCoboundary (α : ∀ i, F.obj.obj (op (U i)))
    (h : ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j),
      addEv γ i j a b = F.obj.map a.op (α i) - F.obj.map b.op (α j)) :
    ℤ →+ extensionSections γ T where
  toFun n := ⟨(n, fun _ _ i b ↦ -(n • F.obj.map b.op (α i))), fun V W a i b f ↦ by simp,
    fun V a i j b c ↦ by
      change -(n • _) + n • addEv γ i j b c = -(n • _)
      rw [h, zsmul_sub]
      abel⟩
  map_zero' := ext rfl fun V _ i b ↦ by
    change -((0 : ℤ) • _) = 0
    rw [zero_zsmul, neg_zero]
  map_add' m n := ext rfl fun V _ i b ↦ by
    change -((m + n) • F.obj.map b.op (α i)) =
      -(m • F.obj.map b.op (α i)) + -(n • F.obj.map b.op (α i))
    rw [add_zsmul, neg_add]

variable (γ T) in
/-- **The twisted sheaf inside the extension.** The sections of degree `1` of the extension are the
sections of the twisted sheaf. -/
def fiberOneEquiv : {x : extensionSections γ T // degree γ T x = 1} ≃ TwistSection γ T where
  toFun x :=
    { val V a i b := Multiplicative.ofAdd (x.1.1.2 V a i b)
      map_val V W a i b f := x.1.2.1 V W a i b f
      val_mul V a i j b c := by
        have h := x.1.2.2 V a i j b c
        have hx : x.1.1.1 = 1 := x.2
        rwa [hx, one_zsmul] at h }
  invFun y := ⟨⟨(1, fun V a i b ↦
      Multiplicative.toAdd (show Multiplicative (F.obj.obj (op V)) from y.val a i b)),
    fun _ _ a i b f ↦ y.map_val a i b f, fun V a i j b c ↦ by
      rw [one_zsmul]
      exact y.val_mul a i j b c⟩, rfl⟩
  left_inv x := Subtype.ext (ext x.2.symm fun _ _ _ _ ↦ rfl)
  right_inv y := rfl

end ExtensionSections

open ExtensionSections

/-! ### The extension as a presheaf -/

variable (hU : J.CoversTop U) (γ : OneCocycle (multiplicative F) U)

/-- The presheaf of abelian groups whose sections over `T` are the pairs `(n, x)` described in
`extensionSections`, in the universe of `F`; see `extensionEquiv`. -/
def extensionPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  have := small hU γ
  let e (T : Cᵒᵖ) : Shrink.{w} (extensionSections γ T.unop) ≃+ extensionSections γ T.unop :=
    Shrink.addEquiv
  { obj T := AddCommGrpCat.of (Shrink.{w} (extensionSections γ T.unop))
    map {T V} f := AddCommGrpCat.ofHom <|
      (e V).symm.toAddMonoidHom.comp <| (pull γ f.unop).comp (e T).toAddMonoidHom
    map_id T := ConcreteCategory.hom_ext _ _ fun x ↦ (e T).injective <|
      ((e T).apply_symm_apply _).trans (pull_id (e T x))
    map_comp {T V W} f g := ConcreteCategory.hom_ext _ _ fun x ↦ (e W).injective <| by
      refine ((e W).apply_symm_apply _).trans (.trans ?_ ((e W).apply_symm_apply _).symm)
      change pull γ (g.unop ≫ f.unop) (e T x) =
        pull γ g.unop (e V ((e V).symm (pull γ f.unop (e T x))))
      rw [AddEquiv.apply_symm_apply, pull_pull] }

/-- The sections of `extensionPresheaf hU γ` over `T` are the pairs `(n, x)` described in
`extensionSections`. -/
def extensionEquiv (T : Cᵒᵖ) :
    (extensionPresheaf hU γ).obj T ≃+ extensionSections γ T.unop :=
  have := small hU γ
  Shrink.addEquiv

/-- The identification `extensionEquiv` is compatible with restriction. -/
theorem extensionEquiv_map {T V : Cᵒᵖ} (f : T ⟶ V) (x : (extensionPresheaf hU γ).obj T) :
    extensionEquiv hU γ V ((extensionPresheaf hU γ).map f x) =
      pull γ f.unop (extensionEquiv hU γ T x) :=
  (extensionEquiv hU γ V).apply_symm_apply _

/-- The inclusion of `F` in the extension, as a morphism of presheaves. -/
def extensionIncl : F.obj ⟶ extensionPresheaf hU γ where
  app T := AddCommGrpCat.ofHom <|
    (extensionEquiv hU γ T).symm.toAddMonoidHom.comp (incl γ T.unop)
  naturality T V f := ConcreteCategory.hom_ext _ _ fun t ↦ (extensionEquiv hU γ V).injective <| by
    refine ((extensionEquiv hU γ V).apply_symm_apply _).trans
      (.trans ?_ (extensionEquiv_map hU γ f _).symm)
    change incl γ V.unop (F.obj.map f t) =
      pull γ f.unop (extensionEquiv hU γ T ((extensionEquiv hU γ T).symm (incl γ T.unop t)))
    rw [AddEquiv.apply_symm_apply, pull_incl]
    rfl

/-- The degree as a morphism from the extension to the constant presheaf `ℤ`. -/
def extensionDegree :
    extensionPresheaf hU γ ⟶ (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)) where
  app T := AddCommGrpCat.ofHom <| AddEquiv.ulift.symm.toAddMonoidHom.comp <|
    (degree γ T.unop).comp (extensionEquiv hU γ T).toAddMonoidHom
  naturality _ V f := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun y ↦ ULift.up (degree γ V.unop y)) (extensionEquiv_map hU γ f x)

/-- The components of `extensionIncl`. -/
@[simp]
theorem extensionEquiv_incl {T : Cᵒᵖ} (t : F.obj.obj T) :
    extensionEquiv hU γ T ((extensionIncl hU γ).app T t) = incl γ T.unop t :=
  (extensionEquiv hU γ T).apply_symm_apply _

/-- The components of `extensionDegree`. -/
@[simp]
theorem extensionDegree_apply {T : Cᵒᵖ} (x : (extensionPresheaf hU γ).obj T) :
    ((extensionDegree hU γ).app T x : ULift ℤ) =
      ULift.up (degree γ T.unop (extensionEquiv hU γ T x)) := rfl

/-- A morphism of sheaves `φ : F ⟶ F'` maps the extension attached to `γ` to the extension attached
to the image of `γ`. -/
def extensionMap (φ : F ⟶ F') : extensionPresheaf hU γ ⟶ extensionPresheaf hU (mapCocycle φ γ) where
  app T := AddCommGrpCat.ofHom <| (extensionEquiv hU _ T).symm.toAddMonoidHom.comp <|
    (map φ).comp (extensionEquiv hU γ T).toAddMonoidHom
  naturality T V f := ConcreteCategory.hom_ext _ _ fun x ↦ (extensionEquiv hU _ V).injective <| by
    refine ((extensionEquiv hU _ V).apply_symm_apply _).trans
      (.trans ?_ (extensionEquiv_map hU _ f _).symm)
    change map φ (extensionEquiv hU γ V ((extensionPresheaf hU γ).map f x)) =
      pull _ f.unop (extensionEquiv hU _ T ((extensionEquiv hU _ T).symm
        (map φ (extensionEquiv hU γ T x))))
    rw [AddEquiv.apply_symm_apply, extensionEquiv_map]
    rfl

/-- The components of `extensionMap`. -/
@[simp]
theorem extensionEquiv_extensionMap (φ : F ⟶ F') {T : Cᵒᵖ} (x : (extensionPresheaf hU γ).obj T) :
    extensionEquiv hU _ T ((extensionMap hU γ φ).app T x) = map φ (extensionEquiv hU γ T x) :=
  (extensionEquiv hU _ T).apply_symm_apply _

end SheafTorsors
