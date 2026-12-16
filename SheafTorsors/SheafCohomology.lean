/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SheafTorsors.Extension

/-!
# From Čech 1-cocycles to sheaf cohomology

Let `F` be a sheaf of abelian groups on a site `(C, J)` and let `U` be a family of objects which
covers the terminal object. Mathlib's `CategoryTheory.Sheaf.H F 1` is the group of extensions of the
constant sheaf `ℤ` by `F`. A 1-cocycle `γ` of `F` with respect to `U` defines such an extension
`0 ⟶ F ⟶ E ⟶ ℤ ⟶ 0`, where `E` is the sheafification of `extensionPresheaf hU γ`. Its class is
`extensionClass hU γ`.

## Main results

* `extension_shortExact`: the sequence `0 ⟶ F ⟶ E ⟶ ℤ ⟶ 0` is exact.
* `extensionClass_eq_zero_iff`: the class vanishes if and only if `γ` is a coboundary.
* `map_extensionClass`: the class is natural in `F`.
* `extensionClass_mul`: the class is additive in `γ`.
* `h1ToSheafH`, `h1ToSheafH_injective`: the induced map from Mathlib's `PresheafOfGroups.H1` to
  Mathlib's `Sheaf.H F 1` is injective.

The hypotheses on the site are those under which Mathlib defines `Sheaf.H` and compares local and
global properties of morphisms: sheafification exists for presheaves of abelian groups in the
universe of `F` and is compatible with locally bijective morphisms. They hold, for example, if the
category `C` is small relative to this universe.
-/

@[expose] public section

noncomputable section

universe t w' w v u

open CategoryTheory Limits Opposite PresheafOfGroups Abelian

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F F' : Sheaf J AddCommGrpCat.{w}} {I : Type w'} {U : I → C}
variable (hU : J.CoversTop U) (γ : OneCocycle (multiplicative F) U)

/-! ### Exactness for presheaves -/

/-- The composition of the inclusion of `F` and the degree is zero. -/
@[reassoc (attr := simp)]
theorem extensionIncl_comp_extensionDegree :
    extensionIncl hU γ ≫ extensionDegree hU γ = 0 := by
  ext T t
  exact congrArg (fun x ↦ ULift.up (ExtensionSections.degree γ T.unop x))
    (extensionEquiv_incl hU γ t)

/-- The sequence `0 ⟶ F ⟶ E ⟶ ℤ` of presheaves of abelian groups. -/
def presheafExtension : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk _ _ (extensionIncl_comp_extensionDegree hU γ)

/-- Over each object, `F` is the kernel of the degree. -/
def isLimitPresheafExtension :
    IsLimit (KernelFork.ofι (presheafExtension hU γ).f (presheafExtension hU γ).zero) := by
  apply evaluationJointlyReflectsLimits
  intro T
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj T
  refine (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (presheafExtension hU γ).f (presheafExtension hU γ).zero) E).symm ?_
  have hexact : ((presheafExtension hU γ).map E).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    obtain ⟨t, ht⟩ := ExtensionSections.exists_incl_eq hU (extensionEquiv hU γ T x)
      (congrArg ULift.down hx)
    exact ⟨t, (extensionEquiv hU γ T).injective ((extensionEquiv_incl hU γ t).trans ht)⟩
  have : Mono ((presheafExtension hU γ).map E).f := by
    refine (AddCommGrpCat.mono_iff_injective _).2 fun x y h ↦ ?_
    apply ExtensionSections.incl_injective (γ := γ) hU
    rw [← extensionEquiv_incl hU γ x, ← extensionEquiv_incl hU γ y]
    exact congrArg (extensionEquiv hU γ T) h
  exact hexact.fIsKernel

/-- Locally there are sections of the extension of every degree. -/
theorem isLocallySurjective_extensionDegree :
    Presheaf.IsLocallySurjective J (extensionDegree hU γ) where
  imageSieve_mem {T} n := by
    refine J.superset_covering ?_ (hU T)
    rintro V f ⟨i, ⟨b⟩⟩
    refine ⟨(extensionEquiv hU γ (op V)).symm (ExtensionSections.lift γ i b n.down), ?_⟩
    exact congrArg (fun x ↦ ULift.up (ExtensionSections.degree γ V x))
      ((extensionEquiv hU γ (op V)).apply_symm_apply _)

/-! ### The extension of sheaves -/

variable [HasSheafify J AddCommGrpCat.{w}]

/-- **The extension of sheaves attached to a cocycle** `γ`: the sequence `F ⟶ E ⟶ ℤ`, where `E` is
the sheafification of `extensionPresheaf hU γ` and `ℤ` is the constant sheaf. -/
def extension : ShortComplex (Sheaf J AddCommGrpCat.{w}) where
  X₁ := F
  X₂ := (presheafToSheaf J _).obj (extensionPresheaf hU γ)
  X₃ := (constantSheaf J _).obj (AddCommGrpCat.of (ULift.{w} ℤ))
  f := ⟨extensionIncl hU γ ≫ toSheafify J _⟩
  g := (presheafToSheaf J _).map (extensionDegree hU γ)
  zero := by
    apply Sheaf.hom_ext
    change (_ ≫ _) ≫ sheafifyMap J _ = 0
    rw [Category.assoc, ← toSheafify_naturality, ← Category.assoc,
      extensionIncl_comp_extensionDegree, zero_comp]

/-- A sheaf of abelian groups is isomorphic to its sheafification. -/
def sheafifyIso (F : Sheaf J AddCommGrpCat.{w}) : (presheafToSheaf J _).obj F.obj ≅ F :=
  asIso ((sheafificationAdjunction J AddCommGrpCat.{w}).counit.app F)

/-- The sheafification of the sequence of presheaves is isomorphic to `extension hU γ`. -/
def presheafExtensionIso :
    (presheafExtension hU γ).map (presheafToSheaf J _) ≅ extension hU γ :=
  ShortComplex.isoMk (sheafifyIso F) (Iso.refl _) (Iso.refl _)
    (by
      apply Sheaf.hom_ext
      apply sheafify_hom_ext J _ _ ((presheafToSheaf J _).obj (extensionPresheaf hU γ)).property
      change toSheafify J F.obj ≫
          ((sheafificationAdjunction J AddCommGrpCat.{w}).counit.app F).hom ≫
            extensionIncl hU γ ≫ toSheafify J _ =
        toSheafify J F.obj ≫ sheafifyMap J (extensionIncl hU γ) ≫ 𝟙 _
      rw [sheafificationAdjunction_counit_app_val, toSheafify_sheafifyLift_assoc, Category.id_comp,
        Category.comp_id, toSheafify_naturality]
      rfl)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **The sequence `0 ⟶ F ⟶ E ⟶ ℤ ⟶ 0` attached to a cocycle is exact.** -/
theorem extension_shortExact : (extension hU γ).ShortExact := by
  refine ShortComplex.shortExact_of_iso (presheafExtensionIso hU γ) ?_
  have hker := KernelFork.mapIsLimit _ (isLimitPresheafExtension hU γ)
    (presheafToSheaf J AddCommGrpCat.{w})
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := by
        change Epi ((presheafToSheaf J AddCommGrpCat.{w}).map (extensionDegree hU γ))
        have : Sheaf.IsLocallySurjective
            ((presheafToSheaf J AddCommGrpCat.{w}).map (extensionDegree hU γ)) :=
          (Presheaf.isLocallySurjective_presheafToSheaf_map_iff _ _).2
            (isLocallySurjective_extensionDegree hU γ)
        exact Sheaf.epi_of_isLocallySurjective _ }

/-! ### The class in sheaf cohomology -/

variable [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]

/-- **The class in Mathlib's sheaf cohomology of a 1-cocycle** `γ` of a sheaf `F` of abelian groups:
the class of the extension `0 ⟶ F ⟶ E ⟶ ℤ ⟶ 0` attached to `γ`. -/
def extensionClass : Sheaf.H.{t} F 1 := (extension_shortExact hU γ).extClass

/-- If the cocycle is a coboundary, the extension splits. -/
theorem extensionClass_eq_zero_of_class_eq_one (h : γ.class = 1) :
    extensionClass.{t} hU γ = 0 := by
  obtain ⟨α, hα⟩ := (class_eq_one_iff_exists γ).1 h
  let α' (i : I) : F.obj.obj (op (U i)) := α i
  have hα' (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j) :
      addEv γ i j a b = F.obj.map a.op (α' i) - F.obj.map b.op (α' j) :=
    (hα i j a b).trans (sub_eq_add_neg (F.obj.map a.op (α' i)) _).symm
  -- the splitting of the degree on the level of presheaves
  let s : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ extensionPresheaf hU γ :=
    { app T := AddCommGrpCat.ofHom <| (extensionEquiv hU γ T).symm.toAddMonoidHom.comp <|
        (ExtensionSections.ofCoboundary γ T.unop α' hα').comp AddEquiv.ulift.toAddMonoidHom
      naturality T V f := ConcreteCategory.hom_ext _ _ fun n ↦
        (extensionEquiv hU γ V).injective <| by
          refine ((extensionEquiv hU γ V).apply_symm_apply _).trans
            (.trans ?_ (extensionEquiv_map hU γ f _).symm)
          change ExtensionSections.ofCoboundary γ V.unop α' hα' n.down =
            ExtensionSections.pull γ f.unop (extensionEquiv hU γ T
              ((extensionEquiv hU γ T).symm (ExtensionSections.ofCoboundary γ T.unop α' hα' n.down)))
          rw [AddEquiv.apply_symm_apply]
          rfl }
  have hs : s ≫ extensionDegree hU γ = 𝟙 _ := by
    ext T n
    exact congrArg (fun x ↦ ULift.up (ExtensionSections.degree γ T.unop x))
      ((extensionEquiv hU γ T).apply_symm_apply _)
  let s' : (extension hU γ).X₃ ⟶ (extension hU γ).X₂ := (presheafToSheaf J _).map s
  have hs' : s' ≫ (extension hU γ).g = 𝟙 _ := by
    change (presheafToSheaf J _).map s ≫ (presheafToSheaf J _).map _ = _
    rw [← Functor.map_comp, hs]
    exact (presheafToSheaf J _).map_id _
  have h₀ : (extension_shortExact hU γ).extClass = 0 := by
    rw [← Ext.mk₀_id_comp (extension_shortExact hU γ).extClass, ← hs', ← Ext.mk₀_comp_mk₀_assoc,
      ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]
  exact h₀

/-- If the extension splits, the cocycle is a coboundary. A retraction `E ⟶ F` is applied to the
sections of degree `1` over the `U i`. -/
theorem class_eq_one_of_extensionClass_eq_zero (h : extensionClass.{t} hU γ = 0) :
    γ.class = 1 := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (extension_shortExact hU γ) F (Ext.mk₀ (𝟙 F))
    (add_zero 1) ((Ext.comp_mk₀_id _).trans h)
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  have hr : (extension hU γ).f ≫ r = 𝟙 F := (Ext.mk₀_bijective _ _).1 hx
  -- the retraction on the level of presheaves
  let ρ : extensionPresheaf hU γ ⟶ F.obj := toSheafify J _ ≫ r.hom
  have hρ (T : Cᵒᵖ) (t : F.obj.obj T) : ρ.app T ((extensionIncl hU γ).app T t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ : F ⟶ F ↦ φ.hom) hr) T) t
  let l (i : I) {T : C} (a : T ⟶ U i) : (extensionPresheaf hU γ).obj (op T) :=
    (extensionEquiv hU γ (op T)).symm (ExtensionSections.lift γ i a 1)
  have hl (i : I) {T : C} (a : T ⟶ U i) :
      F.obj.map a.op (ρ.app _ (l i (𝟙 (U i)))) = ρ.app (op T) (l i a) := by
    refine (ConcreteCategory.congr_hom (ρ.naturality a.op) _).symm.trans (congrArg (ρ.app _) ?_)
    apply (extensionEquiv hU γ (op T)).injective
    refine (extensionEquiv_map hU γ a.op _).trans ?_
    change ExtensionSections.pull γ a (extensionEquiv hU γ _ ((extensionEquiv hU γ _).symm _)) =
      extensionEquiv hU γ _ ((extensionEquiv hU γ _).symm _)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ExtensionSections.pull_lift,
      Category.comp_id]
  refine (class_eq_one_iff_exists γ).2 ⟨fun i ↦ ρ.app _ (l i (𝟙 (U i))), fun i j T a b ↦ ?_⟩
  have hsub : l i a - l j b = (extensionIncl hU γ).app (op T) (addEv γ i j a b) := by
    apply (extensionEquiv hU γ (op T)).injective
    rw [extensionEquiv_incl, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      ExtensionSections.lift_sub_lift]
  have key : addEv γ i j a b = F.obj.map a.op (ρ.app _ (l i (𝟙 (U i)))) -
      F.obj.map b.op (ρ.app _ (l j (𝟙 (U j)))) := by
    rw [hl, hl, ← map_sub, hsub, hρ]
  exact key.trans (sub_eq_add_neg _ _)

/-- **The class in sheaf cohomology vanishes if and only if the cocycle is a coboundary.** -/
theorem extensionClass_eq_zero_iff : extensionClass.{t} hU γ = 0 ↔ γ.class = 1 :=
  ⟨class_eq_one_of_extensionClass_eq_zero hU γ, extensionClass_eq_zero_of_class_eq_one hU γ⟩

/-! ### Naturality, additivity and injectivity -/

/-- A morphism of sheaves `φ : F ⟶ F'` induces a morphism from the extension attached to `γ` to the
extension attached to the image of `γ`. -/
def extensionHom (φ : F ⟶ F') : extension hU γ ⟶ extension hU (mapCocycle φ γ) where
  τ₁ := φ
  τ₂ := (presheafToSheaf J _).map (extensionMap hU γ φ)
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply Sheaf.hom_ext
    change φ.hom ≫ extensionIncl hU _ ≫ toSheafify J _ =
      (extensionIncl hU γ ≫ toSheafify J _) ≫ sheafifyMap J (extensionMap hU γ φ)
    rw [Category.assoc, ← toSheafify_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
    ext T t
    apply (extensionEquiv hU _ T).injective
    change extensionEquiv hU _ T ((extensionIncl hU _).app T (φ.hom.app T t)) =
      extensionEquiv hU _ T ((extensionMap hU γ φ).app T ((extensionIncl hU γ).app T t))
    rw [extensionEquiv_incl, extensionEquiv_extensionMap, extensionEquiv_incl]
    exact ExtensionSections.ext rfl fun V a _ _ ↦
      (ConcreteCategory.congr_hom (φ.hom.naturality a.op) t).symm
  comm₂₃ := by
    change (presheafToSheaf J _).map _ ≫ (presheafToSheaf J _).map _ =
      (presheafToSheaf J _).map _ ≫ 𝟙 _
    rw [← Functor.map_comp, Category.comp_id]
    congr 1
    ext T x
    exact congrArg (fun y ↦ ULift.up (ExtensionSections.degree _ T.unop y))
      (extensionEquiv_extensionMap hU γ φ x)

/-- **The class of a cocycle is natural in the sheaf of coefficients.** -/
theorem map_extensionClass (φ : F ⟶ F') :
    Sheaf.H.map.{t} φ 1 (extensionClass hU γ) = extensionClass hU (mapCocycle φ γ) :=
  ((extension_shortExact hU γ).extClass_naturality (extension_shortExact hU _)
    (extensionHom hU γ φ)).trans (Ext.mk₀_id_comp _)

/-- **The class of a cocycle is additive in the cocycle.** Two cocycles `γ` and `γ'` are the
images of one cocycle of `F ⊞ F` under the two projections, and their product is its image under the
sum of the projections. -/
theorem extensionClass_mul (γ γ' : OneCocycle (multiplicative F) U) :
    extensionClass.{t} hU (γ * γ') = extensionClass hU γ + extensionClass hU γ' := by
  let c : OneCocycle (multiplicative (F ⊞ F)) U :=
    mapCocycle biprod.inl γ * mapCocycle biprod.inr γ'
  have h₁ : mapCocycle biprod.fst c = γ := by
    rw [mapCocycle_mul, ← mapCocycle_comp, ← mapCocycle_comp, biprod.inl_fst, biprod.inr_fst,
      mapCocycle_id, mapCocycle_zero, mul_one]
  have h₂ : mapCocycle biprod.snd c = γ' := by
    rw [mapCocycle_mul, ← mapCocycle_comp, ← mapCocycle_comp, biprod.inl_snd, biprod.inr_snd,
      mapCocycle_id, mapCocycle_zero, one_mul]
  have h := Sheaf.H.map_add_apply.{t} (biprod.fst : F ⊞ F ⟶ F) biprod.snd (extensionClass hU c)
  rwa [map_extensionClass, map_extensionClass, map_extensionClass, mapCocycle_add, h₁, h₂] at h

/-- The class in sheaf cohomology as a homomorphism on the group of cocycles. -/
def extensionClassHom : Additive (OneCocycle (multiplicative F) U) →+ Sheaf.H.{t} F 1 :=
  AddMonoidHom.mk' (fun γ ↦ extensionClass hU γ.toMul) fun γ γ' ↦
    extensionClass_mul hU γ.toMul γ'.toMul

/-- **Two cocycles have the same class in sheaf cohomology if and only if they are
cohomologous.** -/
theorem extensionClass_eq_iff (γ γ' : OneCocycle (multiplicative F) U) :
    extensionClass.{t} hU γ = extensionClass hU γ' ↔ γ.IsCohomologous γ' := by
  rw [isCohomologous_iff_div, ← OneCocycle.class_eq_iff, eq_comm (a := OneCocycle.class 1)]
  refine Iff.trans ?_ (extensionClass_eq_zero_iff.{t} hU (γ' / γ))
  have h : extensionClass.{t} hU (γ' / γ) = extensionClass hU γ' - extensionClass hU γ :=
    map_sub (extensionClassHom.{t} hU) (Additive.ofMul γ') (Additive.ofMul γ)
  rw [h, sub_eq_zero, eq_comm]

/-- The map from Mathlib's first Čech cohomology set `H1` with respect to a covering family `U` to
Mathlib's sheaf cohomology group `Sheaf.H F 1`. It sends the class of a cocycle to the class of the
extension attached to it. -/
def h1ToSheafH (x : H1 (multiplicative F) U) : Sheaf.H.{t} F 1 :=
  Quot.lift (fun γ ↦ extensionClass.{t} hU γ) (fun γ γ' h ↦ (extensionClass_eq_iff hU γ γ').2 h) x

/-- The map `h1ToSheafH` on the class of a cocycle. -/
@[simp]
theorem h1ToSheafH_class : h1ToSheafH.{t} hU γ.class = extensionClass hU γ := rfl

/-- **First Čech cohomology embeds in sheaf cohomology.** For a sheaf `F` of abelian groups and a
family `U` which covers the terminal object, the map from `H1` to `Sheaf.H F 1` is injective. -/
theorem h1ToSheafH_injective :
    Function.Injective (h1ToSheafH.{t} hU : H1 (multiplicative F) U → Sheaf.H.{t} F 1) := by
  rintro ⟨γ⟩ ⟨γ'⟩ h
  exact ((extensionClass_eq_iff hU γ γ').1 h).class_eq

end SheafTorsors
