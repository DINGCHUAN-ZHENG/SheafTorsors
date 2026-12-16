/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Torsors under a presheaf of groups on a site

Let `(C, J)` be a site and `G : Cᵒᵖ ⥤ GrpCat` a presheaf of groups. A `G`-torsor is a sheaf of sets
`P` with a left action of `G` such that

* for two sections `x`, `y` of `P` over the same object there is exactly one section `g` of `G` with
  `g • x = y`;
* every object of `C` has a covering sieve over whose members `P` has sections.

Morphisms are the equivariant morphisms of sheaves.

## Main results

* `Torsor.isIso_of_hom`: every morphism of torsors is an isomorphism.
* `Torsor.trivial`: the torsor `G` with action by left multiplication, when `G` is a sheaf.
* `Torsor.homTrivialEquiv`: morphisms from the trivial torsor to `P` are the global sections of `P`.
* `Torsor.nonempty_iso_trivial_iff`: a torsor is trivial if and only if it has a global section.
* `Torsor.IsTrivializedBy`: the torsor has sections over all members of a family of objects.
* `Torsor.exists_coversTop_isTrivializedBy`: every torsor is trivialized by some family which covers
  the terminal object.
-/

@[expose] public section

universe w' w v u

open CategoryTheory Opposite

namespace SheafTorsors

variable {C : Type u} [Category.{v} C]

/-- A (left) torsor on the site `(C, J)` under a presheaf of groups `G`: a sheaf of sets with an
action of `G` which is simply transitive on the sections over every object, and which has sections
locally. The set of sections over a given object may be empty. -/
structure Torsor (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) where
  /-- The underlying presheaf of sets. -/
  presheaf : Cᵒᵖ ⥤ Type w
  /-- The underlying presheaf is a sheaf. -/
  isSheaf : Presheaf.IsSheaf J presheaf
  /-- Sections of `G` act on the sections of `P` over the same object. -/
  mulAction (T : Cᵒᵖ) : MulAction (G.obj T) (presheaf.obj T)
  /-- The action is compatible with restriction. -/
  map_smul {T V : Cᵒᵖ} (f : T ⟶ V) (g : G.obj T) (x : presheaf.obj T) :
    presheaf.map f (g • x) = G.map f g • presheaf.map f x
  /-- The action is simply transitive on the sections over each object. -/
  existsUnique_smul_eq {T : Cᵒᵖ} (x y : presheaf.obj T) : ∃! g : G.obj T, g • x = y
  /-- Every object has a covering sieve over whose members there are sections. -/
  locally_nonempty (T : C) :
    ∃ S ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), S f → Nonempty (presheaf.obj (op V))

namespace Torsor

variable {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}}

attribute [instance] Torsor.mulAction

/-- If two sections of `G` move a section of a torsor to the same section, they are equal. -/
theorem smul_left_injective (P : Torsor J G) {T : Cᵒᵖ} (x : P.presheaf.obj T) :
    Function.Injective fun g : G.obj T ↦ g • x :=
  fun _ _ h ↦ (P.existsUnique_smul_eq x _).unique h rfl

/-- Two sections of `G` which agree after acting on a section of a torsor are equal. -/
@[simp]
theorem smul_eq_smul_iff (P : Torsor J G) {T : Cᵒᵖ} (g h : G.obj T) (x : P.presheaf.obj T) :
    g • x = h • x ↔ g = h :=
  (P.smul_left_injective x).eq_iff

/-- The sheaf condition of a torsor in terms of families of elements. -/
theorem isSheaf_type (P : Torsor J G) : Presieve.IsSheaf J P.presheaf :=
  (isSheaf_iff_isSheaf_of_type J P.presheaf).1 P.isSheaf

/-- Restriction along a composition, for sections of a presheaf of sets. -/
theorem _root_.SheafTorsors.map_map {F : Cᵒᵖ ⥤ Type w} {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y)
    (x : F.obj (op X)) : F.map g.op (F.map f.op x) = F.map (g ≫ f).op x := by
  simp

/-! ### Morphisms -/

/-- A morphism of torsors is a morphism of the underlying presheaves which commutes with the
action. -/
@[ext]
structure Hom (P Q : Torsor J G) where
  /-- The underlying morphism of presheaves. -/
  hom : P.presheaf ⟶ Q.presheaf
  /-- The morphism is equivariant. -/
  map_smul {T : Cᵒᵖ} (g : G.obj T) (x : P.presheaf.obj T) :
    hom.app T (g • x) = g • hom.app T x

/-- Torsors under `G` form a category. The morphisms are the equivariant morphisms of sheaves. -/
instance : Category (Torsor J G) where
  Hom := Hom
  id P := ⟨𝟙 _, fun _ _ ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a x ↦ by simp [f.map_smul, g.map_smul]⟩

/-- Two morphisms of torsors are equal if the underlying morphisms of presheaves are. -/
@[ext]
theorem hom_ext {P Q : Torsor J G} {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The identity of a torsor acts by the identity on the underlying presheaf. -/
@[simp]
theorem id_hom (P : Torsor J G) : Hom.hom (𝟙 P) = 𝟙 P.presheaf := rfl

/-- Composition of torsor morphisms is composition on the underlying presheaves. -/
@[simp]
theorem comp_hom {P Q R : Torsor J G} (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A morphism of torsors commutes with restriction. -/
theorem Hom.naturality_apply {P Q : Torsor J G} (f : P ⟶ Q) {V T : C} (a : V ⟶ T)
    (x : P.presheaf.obj (op T)) :
    f.hom.app (op V) (P.presheaf.map a.op x) = Q.presheaf.map a.op (f.hom.app (op T) x) :=
  ConcreteCategory.congr_hom (f.hom.naturality a.op) x

/-- A morphism of torsors is injective on sections. -/
theorem Hom.injective {P Q : Torsor J G} (f : P ⟶ Q) (T : Cᵒᵖ) :
    Function.Injective (f.hom.app T) := fun x y h ↦ by
  obtain ⟨g, rfl, -⟩ := P.existsUnique_smul_eq x y
  have h' : (1 : G.obj T) • f.hom.app T x = g • f.hom.app T x := by
    rw [one_smul, ← f.map_smul, h]
  rw [← (Q.smul_eq_smul_iff _ _ _).1 h', one_smul]

/-- A morphism of torsors is bijective on sections. Surjectivity is checked locally, where the
source has a section, and the local preimages are glued. -/
theorem Hom.bijective {P Q : Torsor J G} (f : P ⟶ Q) (T : Cᵒᵖ) :
    Function.Bijective (f.hom.app T) := by
  refine ⟨f.injective T, fun y ↦ ?_⟩
  obtain ⟨S, hS, hP⟩ := P.locally_nonempty T.unop
  have hloc : ∀ ⦃V : C⦄ (a : V ⟶ T.unop), S a →
      ∃ x : P.presheaf.obj (op V), f.hom.app (op V) x = Q.presheaf.map a.op y := by
    intro V a ha
    obtain ⟨x⟩ := hP a ha
    obtain ⟨g, hg, -⟩ := Q.existsUnique_smul_eq (f.hom.app (op V) x) (Q.presheaf.map a.op y)
    exact ⟨g • x, by rw [f.map_smul, hg]⟩
  let x : Presieve.FamilyOfElements P.presheaf S.arrows := fun V a ha ↦ (hloc a ha).choose
  have hx ⦃V : C⦄ (a : V ⟶ T.unop) (ha : S a) :
      f.hom.app (op V) (x a ha) = Q.presheaf.map a.op y := (hloc a ha).choose_spec
  have hcomp : x.Compatible := by
    refine (Presieve.compatible_iff_sieveCompatible x).2 fun V W a b ha ↦ ?_
    apply f.injective
    rw [hx _ (S.downward_closed ha b), f.naturality_apply, hx a ha, map_map]
  refine ⟨(P.isSheaf_type S hS).amalgamate x hcomp, ?_⟩
  apply (Q.isSheaf_type S hS).isSeparatedFor.ext
  intro V a ha
  rw [← f.naturality_apply, (P.isSheaf_type S hS).valid_glue hcomp a ha, hx a ha]

/-- **Every morphism of torsors is an isomorphism.** -/
instance isIso_of_hom {P Q : Torsor J G} (f : P ⟶ Q) : IsIso f := by
  have (T : Cᵒᵖ) : IsIso (f.hom.app T) := (isIso_iff_bijective _).2 (f.bijective T)
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  have h (T : Cᵒᵖ) (y : Q.presheaf.obj T) : f.hom.app T ((inv f.hom).app T y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f.hom) T) y
  refine ⟨⟨⟨inv f.hom, fun {T} g y ↦ ?_⟩, hom_ext ?_, hom_ext ?_⟩⟩
  · apply f.injective
    rw [h, f.map_smul, h]
  · exact IsIso.hom_inv_id f.hom
  · exact IsIso.inv_hom_id f.hom

/-- The category of torsors is a groupoid. -/
instance : IsGroupoid (Torsor J G) where

/-- Two torsors are isomorphic as soon as there is a morphism between them. -/
theorem nonempty_iso_iff {P Q : Torsor J G} : Nonempty (P ≅ Q) ↔ Nonempty (P ⟶ Q) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom⟩, fun ⟨f⟩ ↦ ⟨asIso f⟩⟩

/-! ### The trivial torsor and global sections -/

/-- The trivial torsor: the sheaf `G` itself with action by left multiplication. -/
def trivial (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) : Torsor J G where
  presheaf := G ⋙ forget GrpCat
  isSheaf := hG
  mulAction T := inferInstanceAs (MulAction (G.obj T) (G.obj T))
  map_smul f g x := map_mul (G.map f).hom g x
  existsUnique_smul_eq {T} x y := by
    let x' : G.obj T := x
    let y' : G.obj T := y
    exact ⟨y' * x'⁻¹, inv_mul_cancel_right y' x', fun g hg ↦ eq_mul_inv_of_mul_eq hg⟩
  locally_nonempty T := ⟨⊤, J.top_mem T, fun V _ _ ↦ ⟨(1 : G.obj (op V))⟩⟩

/-- The unit section of the trivial torsor. -/
def trivialOne (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (T : Cᵒᵖ) :
    (trivial hG).presheaf.obj T := (1 : G.obj T)

/-- The unit section is compatible with restriction. -/
@[simp]
theorem map_trivialOne (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) {T V : Cᵒᵖ} (a : T ⟶ V) :
    (trivial hG).presheaf.map a (trivialOne hG T) = trivialOne hG V :=
  map_one (G.map a).hom

/-- A section of the trivial torsor is obtained from the unit section by acting with it. -/
theorem smul_trivialOne (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) {T : Cᵒᵖ}
    (x : G.obj T) : x • trivialOne hG T = (show (trivial hG).presheaf.obj T from x) :=
  mul_one x

/-- Morphisms from the trivial torsor to `P` correspond to global sections of `P`, that is to
sections of the presheaf `P` in the sense of Mathlib's `CategoryTheory.Functor.sections`. A morphism
corresponds to the image of the unit section. -/
def homTrivialEquiv (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w})) (P : Torsor J G) :
    (trivial hG ⟶ P) ≃ P.presheaf.sections where
  toFun f := ⟨fun T ↦ f.hom.app T (trivialOne hG T), fun {T V} a ↦ by
    have h := f.naturality_apply a.unop (trivialOne hG T)
    exact h.symm.trans (congrArg _ (map_trivialOne hG a))⟩
  invFun s :=
    { hom :=
        { app T := TypeCat.ofHom fun g ↦ (show G.obj T from g) • s.1 T
          naturality T V a := ConcreteCategory.hom_ext _ _ fun g ↦
            ((P.map_smul a g (s.1 T)).trans (congrArg _ (s.2 a))).symm }
      map_smul {T} g x := mul_smul g (show G.obj T from x) (s.1 T) }
  left_inv f := by
    apply hom_ext
    apply NatTrans.ext
    funext T
    refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
    exact (f.map_smul g (trivialOne hG T)).symm.trans
      (congrArg (f.hom.app T) (smul_trivialOne hG g))
  right_inv s := Subtype.ext (funext fun T ↦ one_smul (G.obj T) (s.1 T))

/-- **A torsor is isomorphic to the trivial torsor if and only if it has a global section.** -/
theorem nonempty_iso_trivial_iff (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w}))
    (P : Torsor J G) : Nonempty (P ≅ trivial hG) ↔ P.presheaf.sections.Nonempty := by
  rw [← Set.nonempty_coe_sort, ← (homTrivialEquiv hG P).nonempty_congr, ← nonempty_iso_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-! ### Trivializing families -/

/-- A torsor is trivialized by a family of objects `U` if it has a section over each `U i`. -/
def IsTrivializedBy (P : Torsor J G) {I : Type w'} (U : I → C) : Prop :=
  ∀ i, Nonempty (P.presheaf.obj (op (U i)))

/-- A torsor isomorphic to one which is trivialized by `U` is trivialized by `U`. -/
theorem IsTrivializedBy.of_hom {P Q : Torsor J G} {I : Type w'} {U : I → C}
    (h : P.IsTrivializedBy U) (f : P ⟶ Q) : Q.IsTrivializedBy U :=
  fun i ↦ (h i).map (f.hom.app _)

/-- The trivial torsor is trivialized by every family. -/
theorem trivial_isTrivializedBy (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat.{w}))
    {I : Type w'} (U : I → C) : (trivial hG).IsTrivializedBy U :=
  fun i ↦ ⟨(1 : G.obj (op (U i)))⟩

/-- A torsor has sections over every object which maps to a member of a trivializing family. -/
theorem IsTrivializedBy.nonempty {P : Torsor J G} {I : Type w'} {U : I → C}
    (h : P.IsTrivializedBy U) {V : C} {i : I} (a : V ⟶ U i) : Nonempty (P.presheaf.obj (op V)) :=
  (h i).map (P.presheaf.map a.op)

/-- Every torsor is trivialized by a family of objects which covers the terminal object: take all
objects over which it has a section. -/
theorem exists_coversTop_isTrivializedBy (P : Torsor J G) :
    ∃ (I : Type u) (U : I → C), J.CoversTop U ∧ P.IsTrivializedBy U := by
  refine ⟨{V : C // Nonempty (P.presheaf.obj (op V))}, Subtype.val, fun T ↦ ?_, Subtype.prop⟩
  obtain ⟨S, hS, h⟩ := P.locally_nonempty T
  exact J.superset_covering (fun V f hf ↦ ⟨⟨V, h f hf⟩, ⟨𝟙 V⟩⟩) hS

end Torsor

end SheafTorsors
