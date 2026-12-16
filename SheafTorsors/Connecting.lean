/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import SheafTorsors.SheafCohomology

/-!
# The connecting homomorphism in degree one

Let `0 ⟶ A ⟶ B ⟶ Q ⟶ 0` be a short exact sequence of sheaves of abelian groups on a site, and let
`q` be a global section of `Q`, given as a morphism from the constant sheaf `ℤ`. Index the family by all local
lifts `s i` of `q` to `B`. The differences `s i - s j` form a cocycle `liftCocycle hS q` with values in
`A`.

## Main results

* `extensionClass_liftCocycle`: the class of this cocycle in `Sheaf.H A 1` is the image of `q` under
  the connecting homomorphism of the short exact sequence.
* `exists_extensionClass_eq`: if the category of sheaves of abelian groups has enough injectives,
  every class in `Sheaf.H F 1` is the class of a cocycle with respect to some covering family.
-/

@[expose] public section

noncomputable section

universe t w v u

open CategoryTheory Limits Opposite PresheafOfGroups Abelian

namespace SheafTorsors

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{w}]
variable {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}

/-! ### Exactness on sections -/

/-- Evaluating a short exact sequence at an object preserves exactness at the middle term. -/
theorem exact_sections (hS : S.ShortExact) (T : Cᵒᵖ) :
    (S.map (sheafToPresheaf J _ ⋙ (evaluation _ _).obj T)).Exact :=
  have := hS.mono_f
  hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- In a short exact sequence of sheaves the first morphism is injective on sections. -/
theorem injective_f (hS : S.ShortExact) (T : Cᵒᵖ) : Function.Injective (S.f.hom.app T) := by
  have := hS.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((sheafToPresheaf J _ ⋙ (evaluation _ _).obj T).map S.f)))

/-- In a short exact sequence of sheaves a section which maps to zero comes from the first sheaf. -/
theorem exists_f_eq (hS : S.ShortExact) {T : Cᵒᵖ} (y : S.X₂.obj.obj T)
    (hy : S.g.hom.app T y = 0) : ∃ x, S.f.hom.app T x = y :=
  (ShortComplex.ab_exact_iff _).1 (exact_sections hS T) y hy

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The final arrow in a short exact sequence of abelian sheaves is locally surjective. -/
theorem exists_local_lift (hS : S.ShortExact) {T : C} (x : S.X₃.obj.obj (op T)) :
    ∃ R ∈ J T, ∀ ⦃V : C⦄ (a : V ⟶ T), R a →
      ∃ y, S.g.hom.app (op V) y = S.X₃.obj.map a.op x := by
  have := hS.epi_g
  -- the composition to the sheafified cokernel of presheaves vanishes
  let ψ : S.X₃ ⟶ (presheafToSheaf J _).obj (cokernel S.g.hom) := ⟨cokernel.π S.g.hom ≫ toSheafify J _⟩
  have hψ : ψ = 0 := by
    rw [← cancel_epi S.g, comp_zero]
    apply Sheaf.hom_ext
    change S.g.hom ≫ cokernel.π S.g.hom ≫ toSheafify J _ = 0
    rw [cokernel.condition_assoc, zero_comp]
  have hx : (toSheafify J (cokernel S.g.hom)).app (op T) ((cokernel.π S.g.hom).app (op T) x) =
      (toSheafify J (cokernel S.g.hom)).app (op T) 0 := by
    rw [map_zero]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg
        (fun φ : S.X₃ ⟶ (presheafToSheaf J _).obj (cokernel S.g.hom) ↦ φ.hom) hψ) (op T)) x
  refine ⟨_, Presheaf.equalizerSieve_mem J (toSheafify J (cokernel S.g.hom)) _ _ hx,
    fun V a ha ↦ ?_⟩
  have ha' : (cokernel.π S.g.hom).app (op V) (S.X₃.obj.map a.op x) = 0 := by
    have h := ConcreteCategory.congr_hom ((cokernel.π S.g.hom).naturality a.op) x
    refine h.trans (Eq.trans ha ?_)
    exact map_zero _
  have hex := (ShortComplex.exact_cokernel S.g.hom).map
    ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op V))
  exact (ShortComplex.ab_exact_iff _).1 hex _ ha'

/-! ### The covering family of local lifts -/

variable (hS : S.ShortExact)
variable (q : (constantSheaf J _).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ S.X₃)

/-- The global section defined by the image of the generator of the constant sheaf. -/
def generatorImage (T : C) : S.X₃.obj.obj (op T) :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
    q.hom).app (op T) (ULift.up 1)

/-- The global section restricts to itself. -/
theorem map_generatorImage {V T : C} (a : V ⟶ T) :
    S.X₃.obj.map a.op (generatorImage q T) = generatorImage q V :=
  (ConcreteCategory.congr_hom
    ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
      q.hom).naturality a.op) (ULift.up 1)).symm

/-- An object equipped with a lift of the section through the second arrow of the sequence. -/
abbrev LocalLift := Σ T : C, {x : S.X₂.obj.obj (op T) // S.g.hom.app (op T) x = generatorImage q T}

/-- The family indexed by all local lifts. -/
def liftFamily (i : LocalLift q) : C := i.1

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
include hS in
/-- The local lifts form a covering family. -/
theorem coversTop_liftFamily : J.CoversTop (liftFamily q) := by
  intro T
  obtain ⟨R, hR, hr⟩ := exists_local_lift hS (generatorImage q T)
  refine J.superset_covering (fun V a ha ↦ ?_) hR
  obtain ⟨y, hy⟩ := hr a ha
  exact ⟨⟨V, y, hy.trans (map_generatorImage q a)⟩, ⟨𝟙 V⟩⟩

/-- The restriction of a local lift along an arrow into its domain. -/
def localValue (i : LocalLift q) {V : C} (a : V ⟶ liftFamily q i) : S.X₂.obj.obj (op V) :=
  S.X₂.obj.map a.op i.2.1

/-- Restricting a local lift still gives a lift. -/
theorem g_localValue (i : LocalLift q) {V : C} (a : V ⟶ liftFamily q i) :
    S.g.hom.app (op V) (localValue q i a) = generatorImage q V := by
  refine (ConcreteCategory.congr_hom (S.g.hom.naturality a.op) i.2.1).trans ?_
  change S.X₃.obj.map a.op (S.g.hom.app (op i.1) i.2.1) = _
  rw [i.2.2]
  exact map_generatorImage q a

/-- Successive restrictions of a local lift. -/
theorem map_localValue (i : LocalLift q) {V W : C} (a : V ⟶ liftFamily q i) (b : W ⟶ V) :
    S.X₂.obj.map b.op (localValue q i a) = localValue q i (b ≫ a) := by
  simp only [localValue, op_comp, Functor.map_comp]
  rfl

include hS in
/-- The difference of any two local lifts comes from the kernel. -/
theorem exists_difference (i j : LocalLift q) {V : C}
    (a : V ⟶ liftFamily q i) (b : V ⟶ liftFamily q j) :
    ∃ x, S.f.hom.app (op V) x = localValue q i a - localValue q j b :=
  exists_f_eq hS _ (by rw [map_sub, g_localValue, g_localValue, sub_self])

/-- The cocycle of differences of local lifts, in the order first minus second. -/
def liftCocycle : OneCocycle (multiplicative S.X₁) (liftFamily q) where
  ev i j _ a b := Multiplicative.ofAdd (exists_difference hS q i j a b).choose
  ev_precomp i j V T φ a b := by
    apply injective_f hS (op V)
    refine (ConcreteCategory.congr_hom (S.f.hom.naturality φ.op) _).trans ?_
    change S.X₂.obj.map φ.op (S.f.hom.app _ (exists_difference hS q i j a b).choose) =
      S.f.hom.app _ (exists_difference hS q i j (φ ≫ a) (φ ≫ b)).choose
    rw [(exists_difference hS q i j a b).choose_spec, map_sub, map_localValue, map_localValue,
      (exists_difference hS q i j _ _).choose_spec]
  ev_trans i j k V a b c := by
    change (exists_difference hS q i j a b).choose + (exists_difference hS q j k b c).choose =
      (exists_difference hS q i k a c).choose
    apply injective_f hS (op V)
    rw [map_add, (exists_difference hS q i j _ _).choose_spec,
      (exists_difference hS q j k _ _).choose_spec, (exists_difference hS q i k _ _).choose_spec]
    abel

/-- The value of the cocycle in the middle term is the difference of the lifts. -/
theorem f_addEv_liftCocycle (i j : LocalLift q) {V : C}
    (a : V ⟶ liftFamily q i) (b : V ⟶ liftFamily q j) :
    S.f.hom.app (op V) (addEv (liftCocycle hS q) i j a b) = localValue q i a - localValue q j b :=
  (exists_difference hS q i j a b).choose_spec

/-! ### Comparing the two extensions -/

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace LocalLift

variable {T : C}

/-- In the middle sheaf the local expressions `f(xᵢ) + n • sᵢ` glue to a section. -/
theorem exists_glue (x : extensionSections (liftCocycle hS q) T) :
    ∃ y : S.X₂.obj.obj (op T), ∀ ⦃V : C⦄ (a : V ⟶ T) (i : LocalLift q)
      (b : V ⟶ liftFamily q i), S.X₂.obj.map a.op y =
        S.f.hom.app (op V) (x.1.2 V a i b) + x.1.1 • localValue q i b := by
  apply exists_map_eq_of_coversTop (isSheaf_forget S.X₂) (coversTop_liftFamily hS q)
    (T := T) (fun V a i b ↦ S.f.hom.app (op V) (x.1.2 V a i b) + x.1.1 • localValue q i b)
  · intro V W a i b c
    change S.X₂.obj.map c.op (_ + _) = _
    rw [map_add, map_zsmul, map_localValue, ← x.2.1]
    exact congrArg (· + _) (ConcreteCategory.congr_hom (S.f.hom.naturality c.op) _).symm
  · intro V a i j b c
    rw [← x.2.2 V a i j b c, map_add, map_zsmul, f_addEv_liftCocycle, zsmul_sub]
    abel

/-- The comparison map before sheafification, on the group of sections over `T`. -/
def glue (T : C) : extensionSections (liftCocycle hS q) T →+ S.X₂.obj.obj (op T) where
  toFun x := (exists_glue hS q x).choose
  map_zero' := by
    refine eq_of_coversTop (isSheaf_forget S.X₂) (coversTop_liftFamily hS q)
      (T := T) fun V a i b ↦ ?_
    refine ((exists_glue hS q 0).choose_spec a i b).trans ?_
    change S.f.hom.app (op V) 0 + (0 : ℤ) • _ = S.X₂.obj.map a.op 0
    rw [map_zero, map_zero, zero_zsmul, add_zero]
  map_add' x y := by
    refine eq_of_coversTop (isSheaf_forget S.X₂) (coversTop_liftFamily hS q)
      (T := T) fun V a i b ↦ ?_
    refine ((exists_glue hS q (x + y)).choose_spec a i b).trans ?_
    change S.f.hom.app (op V) (x.1.2 V a i b + y.1.2 V a i b) +
      (x.1.1 + y.1.1) • localValue q i b =
      S.X₂.obj.map a.op ((exists_glue hS q x).choose + (exists_glue hS q y).choose)
    rw [map_add, add_zsmul, map_add, (exists_glue hS q x).choose_spec a i b,
      (exists_glue hS q y).choose_spec a i b]
    abel

/-- The defining local formula of the comparison map. -/
theorem map_glue (x : extensionSections (liftCocycle hS q) T)
    {V : C} (a : V ⟶ T) (i : LocalLift q) (b : V ⟶ liftFamily q i) :
    S.X₂.obj.map a.op (glue hS q T x) =
      S.f.hom.app (op V) (x.1.2 V a i b) + x.1.1 • localValue q i b :=
  (exists_glue hS q x).choose_spec a i b

/-- The comparison map from the extension presheaf to the middle sheaf. -/
def comparison :
    extensionPresheaf (coversTop_liftFamily hS q) (liftCocycle hS q) ⟶ S.X₂.obj where
  app T := AddCommGrpCat.ofHom <| (glue hS q T.unop).comp
    (extensionEquiv (coversTop_liftFamily hS q) (liftCocycle hS q) T).toAddMonoidHom
  naturality T V f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let hU := coversTop_liftFamily hS q
    let γ := liftCocycle hS q
    change glue hS q V.unop (extensionEquiv hU γ V ((extensionPresheaf hU γ).map f x)) =
      S.X₂.obj.map f (glue hS q T.unop (extensionEquiv hU γ T x))
    rw [extensionEquiv_map]
    refine eq_of_coversTop (isSheaf_forget S.X₂) hU (T := V.unop) fun W a i b ↦ ?_
    refine (map_glue hS q _ a i b).trans ?_
    have h := map_glue hS q (extensionEquiv hU γ T x) (a ≫ f.unop) i b
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] at h
    exact h.symm

/-- On sections of degree zero, the comparison is the inclusion of the kernel. -/
theorem incl_comparison :
    extensionIncl (coversTop_liftFamily hS q) (liftCocycle hS q) ≫ comparison hS q = S.f.hom := by
  ext T t
  let hU := coversTop_liftFamily hS q
  let γ := liftCocycle hS q
  change glue hS q T.unop (extensionEquiv hU γ T ((extensionIncl hU γ).app T t)) =
    S.f.hom.app T t
  rw [extensionEquiv_incl]
  refine eq_of_coversTop (isSheaf_forget S.X₂) hU (T := T.unop) fun V a i b ↦ ?_
  refine (map_glue hS q _ a i b).trans ?_
  change S.f.hom.app (op V) (S.X₁.obj.map a.op t) + (0 : ℤ) • _ =
    S.X₂.obj.map a.op (S.f.hom.app T t)
  rw [zero_zsmul, add_zero]
  exact ConcreteCategory.congr_hom (S.f.hom.naturality a.op) t

/-- Applying the quotient map after gluing gives the degree times the global section. -/
theorem g_glue (x : extensionSections (liftCocycle hS q) T) :
    S.g.hom.app (op T) (glue hS q T x) = x.1.1 • generatorImage q T := by
  refine eq_of_coversTop (isSheaf_forget S.X₃) (coversTop_liftFamily hS q)
    (T := T) fun V a i b ↦ ?_
  refine (ConcreteCategory.congr_hom (S.g.hom.naturality a.op) _).symm.trans ?_
  change S.g.hom.app (op V) (S.X₂.obj.map a.op (glue hS q T x)) =
    S.X₃.obj.map a.op (x.1.1 • generatorImage q T)
  have hz : S.f.hom ≫ S.g.hom = 0 :=
    congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ.hom) S.zero
  have hzero : S.g.hom.app (op V) (S.f.hom.app (op V) (x.1.2 V a i b)) = 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hz (op V)) _
  rw [map_glue hS q x a i b, map_add, hzero, zero_add, map_zsmul, g_localValue,
    map_zsmul, map_generatorImage]

/-- The comparison respects the quotient maps. -/
theorem comparison_g :
    comparison hS q ≫ S.g.hom =
      extensionDegree (coversTop_liftFamily hS q) (liftCocycle hS q) ≫ toSheafify J _ ≫ q.hom := by
  ext T x
  let y := extensionEquiv (coversTop_liftFamily hS q) (liftCocycle hS q) T x
  let φ := toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫ q.hom
  refine (g_glue hS q y).trans ?_
  change y.1.1 • φ.app T (ULift.up 1) = φ.app T (ULift.up y.1.1)
  rw [← map_zsmul]
  congr 1
  apply ULift.ext
  change y.1.1 • (1 : ℤ) = y.1.1
  simp

/-- The comparison with the original short exact sequence, over `q`. -/
def comparisonHom :
    extension (coversTop_liftFamily hS q) (liftCocycle hS q) ⟶ S where
  τ₁ := 𝟙 S.X₁
  τ₂ := ⟨sheafifyLift J (comparison hS q) S.X₂.property⟩
  τ₃ := q
  comm₁₂ := by
    refine (Category.id_comp S.f).trans ?_
    apply Sheaf.hom_ext
    change S.f.hom =
      (extensionIncl (coversTop_liftFamily hS q) (liftCocycle hS q) ≫ toSheafify J _) ≫
        sheafifyLift J (comparison hS q) S.X₂.property
    rw [Category.assoc, toSheafify_sheafifyLift, incl_comparison]
  comm₂₃ := by
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ S.X₃.property
    change toSheafify J _ ≫ sheafifyLift J (comparison hS q) _ ≫ S.g.hom =
      toSheafify J _ ≫ sheafifyMap J (extensionDegree _ _) ≫ q.hom
    rw [toSheafify_sheafifyLift_assoc, ← Category.assoc, ← toSheafify_naturality, Category.assoc,
      comparison_g]

end LocalLift

variable [HasExt.{t} (Sheaf J AddCommGrpCat.{w})]

/-- **The connecting homomorphism in degree one.** The class of the differences of the lifts
is the composition of `q` with the extension class of the given sequence. -/
theorem extensionClass_liftCocycle :
    extensionClass.{t} (coversTop_liftFamily hS q) (liftCocycle hS q) =
      (Ext.mk₀ q).comp hS.extClass (zero_add 1) :=
  (Ext.comp_mk₀_id (extension_shortExact (coversTop_liftFamily hS q) (liftCocycle hS q)).extClass).symm.trans
    ((extension_shortExact _ _).extClass_naturality hS (LocalLift.comparisonHom hS q))

/-- **Every degree-one class is represented on some covering family.** The covering family
can depend on the class. -/
theorem exists_extensionClass_eq [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
    {F : Sheaf J AddCommGrpCat.{w}} (x : Sheaf.H.{t} F 1) :
    ∃ (I : Type (max u w)) (U : I → C) (hU : J.CoversTop U) (γ : OneCocycle (multiplicative F) U),
      extensionClass hU γ = x := by
  let R := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hR : R.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel R.f) }
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hR x (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  exact ⟨_, _, coversTop_liftFamily hR f, liftCocycle hR f,
    (extensionClass_liftCocycle hR f).trans hz⟩

end SheafTorsors
