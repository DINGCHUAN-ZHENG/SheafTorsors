# SheafTorsors

Let G be a sheaf of groups on a site and let U be a family of objects which covers the terminal object. This Lean library defines G-torsors and proves that Mathlib's nonabelian cohomology set `PresheafOfGroups.H1 G U` is in bijection with the isomorphism classes of G-torsors which have sections over the members of U. For a sheaf F of abelian groups it constructs the map from `H1` to Mathlib's sheaf cohomology `Sheaf.H F 1` and proves that it is injective.

The choice of cover matters. Refining the cover preserves the torsor up to isomorphism and induces an injection on cohomology sets. With enough injectives, every degree-one abelian sheaf cohomology class has a cocycle representative on some cover, which may depend on the class.

## Definitions

Let `C` be a category with a Grothendieck topology `J`, let `G : Cᵒᵖ ⥤ GrpCat` be a presheaf of groups, and let `U : I → C` be a family of objects. The universes of the objects and morphisms of `C`, of `G` and of the index type `I` are arbitrary and independent.

- **Torsor.** `Torsor J G` is a sheaf of sets P with a left action of G, compatible with restriction, such that for two sections x, y of P over the same object there is exactly one section g of G with g • x = y, and such that every object has a covering sieve over whose members P has sections. P takes values in the same universe as G.
- **Morphism.** A morphism of torsors is a morphism of sheaves which commutes with the action.
- **Trivialized by U.** `P.IsTrivializedBy U` means that P has a section over each `U i`. The full subcategory of these torsors is `TrivializedTorsor J G U`.
- **Covering family.** `J.CoversTop U` is Mathlib's condition that every object T has a covering sieve consisting of morphisms V ⟶ T such that V maps to some `U i`. For open subsets of a topological space it says that the `U i` cover the space.
- **Twisted sheaf.** Let γ be a cocycle (Mathlib's `OneCocycle G U`). A section over T of the sheaf twisted by γ is a family of sections x_i(b) ∈ G(V), one for each a : V ⟶ T and each b : V ⟶ U i, compatible with restriction and with x_i(b) · γ_ij(b, c) = x_j(c). G acts by multiplication on the left.

## What is proved

In the table, G is a sheaf (`hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat)`) and U covers the terminal object (`hU : J.CoversTop U`), unless stated otherwise.

| Statement | Declaration |
| --- | --- |
| Every morphism of torsors is an isomorphism. G and U are not restricted. | `Torsor.isIso_of_hom` |
| A torsor is isomorphic to the trivial torsor G if and only if it has a global section (Mathlib's `Functor.sections`). | `Torsor.nonempty_iso_trivial_iff` |
| The twisted sheaf is a torsor, and it has sections over each U_i. | `twist`, `twist_isTrivializedBy` |
| A torsor P with sections s_i over U_i has a cocycle, defined by γ_ij(a, b) • s_j\|_b = s_i\|_a. G and U are not restricted. | `Torsor.cocycle`, `Torsor.cocycle_smul` |
| Given one choice of sections over U, the cocycles of P for all such choices are exactly one cohomology class. G and U are not restricted. | `Torsor.exists_cocycle_eq_iff` |
| The cocycle of the sheaf twisted by γ, with its canonical sections, is γ. | `cocycle_twist` |
| A torsor with sections over the U_i is isomorphic to the twisted sheaf of its cocycle. | `Torsor.toTwist`, `exists_iso_twist` |
| Two cocycles are cohomologous if and only if the twisted sheaves are isomorphic as torsors. | `isCohomologous_iff_nonempty_iso` |
| **Classification.** `H1 G U` is in bijection with the isomorphism classes of torsors trivialized by U. | `h1Equiv`, `h1Equiv_class`, `h1Equiv_symm_mk` |
| The class of γ is trivial if and only if the twisted sheaf has a global section. | `class_eq_one_iff` |
| Every torsor is isomorphic to a twisted sheaf for some family U which covers the terminal object. | `exists_coversTop_iso_twist` |

**Refinements.** Given a second covering family U′, a function r from its indices to those of U and arrows `U′ i ⟶ U (r i)`, pullback of cocycles preserves the isomorphism class of the twist (`nonempty_iso_twist_refineCocycle`). It induces an injection `H1 G U → H1 G U′` (`h1Refine_injective`). The map is independent of r and the arrows (`h1Refine_eq`), even for a presheaf and arbitrary families.

**Abelian coefficients.** Let F be a sheaf with values in `AddCommGrpCat`, and let `multiplicative F` be the same sheaf written multiplicatively. A cocycle γ defines a presheaf of abelian groups whose sections over T are the pairs (n, x) of an integer n and a compatible family x with x_i(b) + n γ_ij(b, c) = x_j(c). Its sheafification E is an extension of the constant sheaf ℤ by F.

| Statement | Declaration |
| --- | --- |
| The sequence 0 ⟶ F ⟶ E ⟶ ℤ ⟶ 0 is exact. | `extension_shortExact` |
| Its class in `Sheaf.H F 1` is zero if and only if γ is a coboundary. | `extensionClass_eq_zero_iff` |
| The class is natural in F and additive in γ. | `map_extensionClass`, `extensionClass_mul` |
| The map from `H1 (multiplicative F) U` to `Sheaf.H F 1` is injective. | `h1ToSheafH_injective` |
| The twisted sheaf has a global section if and only if the class in `Sheaf.H F 1` is zero. | `sections_nonempty_iff_extensionClass_eq_zero` |

Let w be the universe of F. Exactness uses sheafification for `AddCommGrpCat.{w}` (`HasSheafify`) and the condition that sheafification inverts precisely the locally bijective maps (`J.WEqualsLocallyBijective`). Statements involving `Sheaf.H` also use `HasExt` for the category of abelian sheaves.

**Connecting homomorphism.** Under these three assumptions, take a short exact sequence 0 ⟶ A ⟶ B ⟶ Q ⟶ 0 of abelian sheaves and a morphism q from the constant sheaf ℤ to Q. The domains of all lifts of q(1) form a covering family. The differences sᵢ − sⱼ of local lifts define a cocycle in A whose class is the composite of q with the extension class of the sequence (`extensionClass_liftCocycle`). If the category of abelian sheaves also has enough injectives, `exists_extensionClass_eq` gives a covering family and a cocycle for every class in `Sheaf.H F 1`. The index type lives in `Type (max u w)` for `C : Type u`. The example below uses Mathlib instances for all four conditions on a small category.

## The proof

*Morphisms are isomorphisms.* Over an object where P has a section, an equivariant map P ⟶ Q is bijective because both actions are simply transitive. In general the local preimages are unique, so they are compatible and can be glued.

*Twisted sheaves.* The sheaf condition is proved componentwise. For simple transitivity, the sections y_i(b) x_i(b)⁻¹ do not depend on i and b and glue to a section of G. This also shows that the set of twisted sections over T is empty or in bijection with G(T). So the twisted sheaf can be defined in the universe of G although the families above are indexed by all objects over T.

*Classification.* If x is a section of P and the s_i are the chosen sections, then x|_V = x_i(b) • s_i|_b defines a twisted section. This is a morphism from P to the twisted sheaf, hence an isomorphism. A change of the sections by α_i changes γ_ij to α_i γ_ij α_j⁻¹, which is Mathlib's relation.

*Abelian coefficients.* A retraction E ⟶ F, applied to the canonical sections of degree 1 over the U_i, writes γ as a coboundary. Additivity follows from naturality, applied to a cocycle with values in F ⊕ F.

*Local lifts.* Write f for the injection A ⟶ B. For the difference cocycle, the local expressions f(xᵢ) + n sᵢ agree on overlaps and glue to give a morphism E ⟶ B. Naturality of extension classes gives the connecting formula. Embedding F into an injective sheaf makes the connecting map onto in degree one by the long exact sequence of Ext.

## Module guide

- [Basic](SheafTorsors/Basic.lean): torsors, morphisms, the trivial torsor, global sections.
- [Gluing](SheafTorsors/Gluing.lean): two forms of the sheaf condition for presheaves of sets.
- [Cocycle](SheafTorsors/Cocycle.lean): the cocycle of a torsor with sections.
- [Twist](SheafTorsors/Twist.lean): the twisted sheaf and the isomorphism from a torsor to the twisted sheaf of its cocycle.
- [Classification](SheafTorsors/Classification.lean): the bijection with `H1` and the trivial class.
- [Refinement](SheafTorsors/Refinement.lean) proves injectivity and independence of the refinement map.
- [Example](SheafTorsors/Example.lean): the torsors on the one-object category of a group Γ which are attached to homomorphisms χ : Γ ⟶ A.
- [Additive](SheafTorsors/Additive.lean): cocycles with values in a sheaf of abelian groups.
- [Extension](SheafTorsors/Extension.lean): the extension of ℤ attached to a cocycle, for presheaves.
- [SheafCohomology](SheafTorsors/SheafCohomology.lean): the extension of sheaves, its class and the map to `Sheaf.H F 1`.
- [Connecting](SheafTorsors/Connecting.lean) constructs the cocycle of local lifts and proves that every class has a representative on some cover when there are enough injectives.
- [The main module](SheafTorsors.lean): isomorphisms and global sections of torsors in terms of classes in `Sheaf.H F 1`.

## Example

```lean
import SheafTorsors
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.LeftExact

open CategoryTheory PresheafOfGroups SheafTorsors

universe u

/-- Torsors on a topological space `X` which are trivial on the members of an open cover. -/
noncomputable example {X : Type u} [TopologicalSpace X] (G : (TopologicalSpace.Opens X)ᵒᵖ ⥤ GrpCat.{u})
    (hG : Presheaf.IsSheaf (Opens.grothendieckTopology X) (G ⋙ forget GrpCat)) {I : Type*}
    (U : I → TopologicalSpace.Opens X) (hU : TopologicalSpace.IsOpenCover U) :
    H1 G U ≃ Quotient (isIsomorphicSetoid
      (TrivializedTorsor (Opens.grothendieckTopology X) G U)) :=
  h1Equiv hG ((Opens.coversTop_iff X U).2 hU)

/-- A torsor with a global section is isomorphic to the sheaf of groups itself. -/
example {C : Type*} [Category* C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presheaf.IsSheaf J (G ⋙ forget GrpCat)) (P : Torsor J G) (s : P.presheaf.sections) :
    Nonempty (P ≅ Torsor.trivial hG) :=
  (P.nonempty_iso_trivial_iff hG).2 ⟨s.1, s.2⟩

/-- On a small site, each class has a representative on some cover. -/
example {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {F : Sheaf J AddCommGrpCat.{u}} (x : Sheaf.H.{u} F 1) :
    ∃ (I : Type u) (U : I → C) (hU : J.CoversTop U) (γ : OneCocycle (multiplicative F) U),
      extensionClass hU γ = x :=
  exists_extensionClass_eq x
```

## Boundary cases

- Local sections need not give a global section. In [Example](SheafTorsors/Example.lean), take the one-object category of a group Γ, the trivial topology and the constant sheaf A. The class attached to a homomorphism χ : Γ ⟶ A is trivial if and only if χ = 1. A nontrivial χ gives a torsor with sections over the only object but no compatible global section. That object is terminal only when Γ is trivial.
- The torsors are left torsors. With this choice γ_ij(a, b) • s_j = s_i gives Mathlib's cocycle relation γ_ij γ_jk = γ_ik. A right torsor becomes a left torsor by g • x = x · g⁻¹.
- `H1 G U` depends on U. If some `U i` is a terminal object, then every torsor trivialized by U is trivial.
- The category `C` need not have a terminal object. A global section is a compatible family of sections over all objects.
- The cocycle of a torsor with sections, and the statement that morphisms of torsors are isomorphisms, do not use that G is a sheaf. The twisted sheaf does.
- `IsTrivializedBy` is a condition on P. The sections over the `U i` are not part of the data of an object of `TrivializedTorsor J G U`.

## What is not proved

The library does not pass to the colimit over all families U, so there is no statement on the set of all torsors up to isomorphism as a single cohomology set. There is no claim of surjectivity for a prescribed cover U. There is no group structure on `H1` for abelian coefficients, although the cocycles form a group and the map to `Sheaf.H F 1` is additive on cocycles. The connecting formula and change of coefficients are treated only for abelian sheaves. Twisting by a torsor and representability of torsors by objects of C are outside the scope of the library.

## Related work

For the classical abelian comparison see the Stacks Project, [Čech cohomology and cohomology on sites](https://stacks.math.columbia.edu/tag/03AV). The formalizations below overlap in their treatment of torsors or first cohomology.

- Mathlib supplies [cocycles and their quotient for a family of objects](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/NonabelianCohomology/H1.lean) and [sheaf cohomology defined by Ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean). This library uses both types directly.
- TauCeti defines [nonabelian H¹ as isomorphism classes of torsors](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/CategoryTheory/Sites/NonabelianCohomology/Torsor/Basic.lean#L634) without fixing a cover. For abelian coefficients it proves [an equivalence with sheaf cohomology compatible with connecting maps](https://github.com/TauCetiProject/TauCeti/blob/4114ef75c359874e7100fe1cc28768a47068434c/TauCeti/CategoryTheory/Sites/NonabelianCohomology/SheafH/Basic.lean#L213).
- AxiomMath/Stacks proves [injectivity and an image description for abelian Čech H¹](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Cohomology/Torsors/CechClassFirstCohomology.lean#L165) for a cover of an object with the required iterated fibre products. The image consists of classes of torsors trivial on the members of that cover.

Here the classification starts with Mathlib's `PresheafOfGroups.H1 G U` for a fixed family satisfying `J.CoversTop U`, including noncommutative G. It uses maps from test objects in place of fibre products and requires no terminal object in C. For abelian coefficients the map to `Sheaf.H` uses the explicit extension above. Mathlib is the only direct dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 74 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. Astra (OpenAI Codex) assisted with review, revisions, the proofs relating local lifts to sheaf cohomology and local verification. Other AI agents helped with the earlier project, whose records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **SheafTorsors**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
