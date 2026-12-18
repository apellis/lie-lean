# Roadmap

Status markers: `[ ]` not started, `[~]` in progress, `[x]` done (with the main declaration
names). Keep them current.

Primary reference: **[Kac]** V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Cambridge
University Press, 1990. Section and theorem numbers below refer to it.

Secondary references:
- **[GK]** O. Gabber, V. G. Kac, *On defining relations of certain infinite-dimensional Lie
  algebras*, Bull. Amer. Math. Soc. (N.S.) **5** (1981), 185–189.
- **[KK]** V. G. Kac, D. A. Kazhdan, *Structure of representations with highest weight of
  infinite-dimensional Lie algebras*, Adv. Math. **34** (1979), 97–108.
- **[Hum]** J. E. Humphreys, *Introduction to Lie algebras and representation theory*, GTM 9
  (PBW §17, Serre's theorem §18, Weyl's theorem §6, highest-weight theory §20–21).
- **[Car]** R. W. Carter, *Lie algebras of finite and affine type*, CUP 2005 (Kac–Moody theory
  with complete proofs, Chapters 14–19).
- **[Bou]** N. Bourbaki, *Lie groups and Lie algebras*, Ch. I §2.7 (PBW).

Phase 2 references (see "Phase 2" below):
- **[HumC]** J. E. Humphreys, *Reflection groups and Coxeter groups*, CUP 1990 (Bruhat order
  §5.9–5.11, parabolic subgroups §1.10/§5.5).
- **[BB]** A. Björner, F. Brenti, *Combinatorics of Coxeter groups*, GTM 231 (subword property
  Thm. 2.2.2, Matsumoto's theorem Thm. 3.3.1, Kazhdan–Lusztig polynomials Ch. 5).
- **[KL]** D. Kazhdan, G. Lusztig, *Representations of Coxeter groups and Hecke algebras*, Invent.
  Math. **53** (1979), 165–184.
- **[HumO]** J. E. Humphreys, *Representations of semisimple Lie algebras in the BGG category
  𝒪*, GSM 94 (Verma homomorphisms Ch. 4, BGG resolution Ch. 6, Jantzen filtration Ch. 5).
- **[GL]** H. Garland, J. Lepowsky, *Lie algebra homology and the Macdonald–Kac formulas*,
  Invent. Math. **34** (1976), 37–76; **[Kum]** S. Kumar, *Kac–Moody groups, their flag varieties
  and representation theory*, Progr. Math. 204 (Ch. 3: 𝔫-homology; Ch. 9: BGG and Kempf
  resolutions).
- **[Kas]** M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995); **[Lit]** P. Littelmann,
  *Paths and root operators in representation theory*, Ann. of Math. **142** (1995), 499–525;
  **[HK]** J. Hong, S.-J. Kang, *Introduction to quantum groups and crystal bases*, GSM 42;
  **[BBO05]** P. Biane, P. Bougerol, N. O'Connell, *Littelmann paths and Brownian paths*, Duke
  Math. J. **130** (2005), 127–167 (arXiv:math/0403171).
- **[Lus]** G. Lusztig, *Introduction to quantum groups*, Birkhäuser 1993; **[Jan]** J. C. Jantzen,
  *Lectures on quantum groups*, GSM 6; **[Kas96]** M. Kashiwara, *Similarity of crystal bases*,
  Contemp. Math. 194 (1996), 177–186.

Throughout, `K` is a field of characteristic zero unless stated otherwise (Kac works over `ℂ`;
all arguments used here work over any field of characteristic zero). Prove results over more
general rings when the argument allows it.

## What Mathlib already provides (at tag v4.34.1)

Use these; do not duplicate them.

- Lie algebras, ideals, quotients, subalgebras, homomorphisms, modules, direct sums, base change,
  tensor products, semidirect products, extensions: `Mathlib/Algebra/Lie/*`.
- Free Lie algebras `FreeLieAlgebra R X`, with `FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra`
  (the enveloping algebra of a free Lie algebra is the free associative algebra).
- Universal enveloping algebra `UniversalEnvelopingAlgebra R L` with `ι`, `lift`, `hom_ext`
  (universal property only — **no PBW**).
- `Matrix.ToLieAlgebra R A` (`Mathlib/Algebra/Lie/SerreConstruction.lean`): the free Lie algebra
  on `e_i, f_i, h_i` modulo the Chevalley–Serre relations, for any square integer matrix `A`.
  Construction only; nothing is proved about it. Note it has `h` spanned by the `n` elements
  `h_i` (no realization), so for singular `A` it is not Kac's `𝔤(A)`.
- `sl₂` triples and their basic representation theory: `Mathlib/Algebra/Lie/Sl2.lean`.
- Weights and generalized weight spaces for nilpotent Lie algebras, Cartan subalgebras, Killing
  form, semisimple Lie algebras, the root system of a semisimple Lie algebra:
  `Mathlib/Algebra/Lie/Weights/*`, `Killing.lean`, `Semisimple/*`.
- Root systems and root pairings, bases, Cartan matrices, Weyl groups:
  `Mathlib/LinearAlgebra/RootSystem/*`; Geck's construction of the semisimple Lie algebra of a
  crystallographic reduced root system (`RootPairing.GeckConstruction.*`).
- Graded Lie algebras (`Mathlib/Algebra/Lie/Graded.lean`), Lie bases satisfying Chevalley–Serre
  relations (`Mathlib/Algebra/Lie/Basis/*`), loop algebras (`Mathlib/Algebra/Lie/Loop.lean`).

Not in Mathlib (checked by searching at v4.34.1): PBW, Verma modules, category `𝒪`, Casimir
operators, contravariant (Shapovalov) forms, Serre's theorem, Weyl's complete reducibility,
generalized Cartan matrices and Kac–Moody algebras.

## Target theorems

For a symmetrizable generalized Cartan matrix `A` and `K` of characteristic zero:

1. **Gabber–Kac** ([Kac] Thm. 9.11; [GK]): the maximal ideal `𝔯` of `𝔤̃(A)` meeting `𝔥` trivially
   is generated by the Serre elements `(ad eᵢ)^{1-aᵢⱼ} eⱼ`, `(ad fᵢ)^{1-aᵢⱼ} fⱼ` (`i ≠ j`). So
   `𝔤(A)` is presented by the Chevalley generators, the relations (1.2.1) below and the Serre
   relations.
2. **Presentation of integrable highest-weight modules** ([Kac] Cor. 10.4): for a
   dominant integral `Λ`, `L(Λ) = M(Λ) / Σᵢ U(𝔫₋) fᵢ^{⟨Λ, αᵢ^∨⟩+1} v_Λ`.
3. **Complete reducibility** ([Kac] Thm. 10.7): every integrable `𝔤(A)`-module in
   category `𝒪` is a direct sum of modules `L(Λ)`, `Λ` dominant integral.
4. **Weyl–Kac character formula** ([Kac] Thm. 10.4) — optional, but the standard route to 2.

Status: all four are proved — 1: `AuxLieAlgebra.maxIdeal_eq_serreIdeal` (M7); 2:
`FPowQuotient.equivIrreducibleModule`; 3: `IsCategoryO.exists_isInternal_irreducibleModule`; 4:
`IrreducibleModule.exp_rho_mul_denominator_mul_character` (M8).

## Milestones (in dependency order)

### M1. Poincaré–Birkhoff–Witt  `[x]`

Done: `UniversalEnvelopingAlgebra.pbwBasis`, `pbwBasis_apply`, `pbwEquiv` (U(L) ≃ₗ R[X_i]),
`ι_injective` (`LieLean/Algebra/Lie/UniversalEnveloping/PBW.lean`, Humphreys' proof, over any
commutative ring for `L` with an ordered basis); `UniversalEnvelopingAlgebra.map`,
`tensorEquivOfIsCompl` (`U(L₁) ⊗ U(L₂) ≃ₗ U(L)` for complementary free subalgebras),
`map_incl_injective_of_isCompl` (`.../TensorDecomposition.lean`);
`FreeLieAlgebra.toFreeAlgebra_injective` (`LieLean/Algebra/Lie/Free.lean`). PBW filtration
(`.../Filtration.lean`): `filtration`, `commutator_mem_filtration`, `filtrationBasis` (ordered
monomials of length ≤ n); graded PBW (`.../Graded.lean`, `gr U(L)` modelled as Rees algebra mod
`t`): `AssociatedGraded` (commutative, `isInternal_range_toGr`),
`symmetricAlgebraEquivAssociatedGraded : Sym(L) ≃ₐ gr U(L)` for `L` free over any commutative ring;
freeness (`.../Free.lean`):
`pbwBasisOfIsCompl`, `free_of_isCompl` (`U(L)` free over `U(L')` for a complemented free `L'`),
`instFreeLieSubalgebra`, `map_incl_injective` (over a field, any subalgebra).


For a Lie algebra `L` over a commutative ring `R` that is free as an `R`-module (at least: over a
field), with an ordered basis `(xⱼ)`:

- the ordered monomials `x_{j₁} ⋯ x_{jₖ}` (`j₁ ≤ ⋯ ≤ jₖ`) form an `R`-basis of `U(L)`;
- equivalently, the symmetrization / the canonical map `Sym(L) → gr U(L)` is an isomorphism;
- consequences: `ι : L → U(L)` is injective; if `L = L₁ ⊕ L₂` as modules with `L₁, L₂`
  subalgebras, multiplication `U(L₁) ⊗ U(L₂) → U(L)` is a linear isomorphism; `U(L)` is a free
  `U(L')`-module for a subalgebra `L'` with a complementary basis.

References: [Hum] §17.3–17.4, [Bou] I §2.7. Several proofs exist (Humphreys' construction of a
representation on `Sym(L)`; Bergman's diamond lemma; the Koszul / Braverman–Gaitsgory approach).
Choose the one that fits Mathlib's `TensorAlgebra`, `SymmetricAlgebra` and `UniversalEnvelopingAlgebra`
API best. This milestone is independently valuable for Mathlib.

### M2. Generalized Cartan matrices and realizations  `[x]`  ([Kac] §1.1, §2.1)

Done (`LieLean/LinearAlgebra/Matrix/Cartan/Generalized.lean`): `Matrix.IsGeneralizedCartan`,
`Matrix.IsSymmetrizable` (+ `isSymmetrizable_iff_exists_eq_diagonal_mul`, Kac's `A = DB` form),
`Matrix.Realization` (convention `⟨αⱼ, αᵢ^∨⟩ = aᵢⱼ`), existence `Realization.std`, uniqueness
`Realization.exists_linearEquiv` (Prop. 1.1), root lattice `Realization.rootOf` (injective in
characteristic zero). The root lattice is modelled as `ι → ℤ`, `Q₊ \ 0` as `posCone`.


- A generalized Cartan matrix (GCM) `A = (aᵢⱼ)_{i,j ∈ I}`, `I` finite, `aᵢⱼ ∈ ℤ`: `aᵢᵢ = 2`,
  `aᵢⱼ ≤ 0` for `i ≠ j`, `aᵢⱼ = 0 ↔ aⱼᵢ = 0`. Relate to Mathlib's `CartanMatrix` material and
  `RootPairing.cartanMatrix` where possible.
- Symmetrizable: `A = D B` with `D` diagonal with positive entries and `B` symmetric (rational).
- A realization of `A` ([Kac] §1.1): a `K`-vector space `𝔥` of dimension `2|I| - rank A` with
  linearly independent `Π^∨ = {αᵢ^∨} ⊂ 𝔥` and `Π = {αᵢ} ⊂ 𝔥*` such that `⟨αᵢ^∨, αⱼ⟩ = aᵢⱼ`.
  Existence and uniqueness up to isomorphism ([Kac] Prop. 1.1).
- Root lattice `Q = ⊕ ℤαᵢ`, `Q₊`, height, the partial order on `𝔥*`.

### M3. The algebras 𝔤̃(A) and 𝔤(A)  `[x]`  ([Kac] §1.2–1.3, §1.5)

Done (`LieLean/Algebra/Lie/KacMoody/`): `Matrix.Realization.AuxLieAlgebra` (𝔤̃(A), universal
property `AuxLieAlgebra.lift`, Chevalley involution), Thm. 1.2 via the tensor-algebra
representation: `triangularEquiv` (𝔤̃ = 𝔫̃₋ ⊕ 𝔥 ⊕ 𝔫̃₊, 𝔫̃± free), `h_injective`,
root space decomposition (`rootSpace_zero`, `rootSpace_pos_le`, `finiteDimensional_rootSpace`,
`rootSpace_root`, `rootSpace_nsmul_root_eq_bot`), `maxIdeal` (= 𝔯, `le_maxIdeal_iff`,
`maxIdeal_eq`); `Matrix.Realization.KacMoodyAlgebra` (𝔤(A)) with `triangular_eq_zero`,
`rootSpace_eq_map`, `finrank_rootSpace_root`, `chevalleyInvolution`, and the Serre relations
`serre_e`, `serre_f` (from `AuxLieAlgebra.serreIdeal_le_maxIdeal`, Kac Lemma 1.5 argument).
Comparison with `Matrix.ToLieAlgebra` (`KacMoody/ToLieAlgebra{,/Injective}.lean`, with a
`lift`/`hom_ext` API for `Matrix.ToLieAlgebra`): `ofToLieAlgebra` with image `[𝔤(A), 𝔤(A)]`
(`range_ofToLieAlgebra_eq_derivedSeries`); for symmetrizable `A`,
`toLieAlgebraEquivDerived : Matrix.ToLieAlgebra K A ≃ 𝔤'(A)`, and if moreover `A.det ≠ 0`,
`toLieAlgebraEquiv : Matrix.ToLieAlgebra K A ≃ 𝔤(A)` (Serre's theorem in finite type).


- `𝔤̃(A)`: generated by `eᵢ, fᵢ (i ∈ I)` and `𝔥`, with relations (1.2.1):
  `[eᵢ, fⱼ] = δᵢⱼ αᵢ^∨`, `[h, h'] = 0`, `[h, eᵢ] = ⟨αᵢ, h⟩ eᵢ`, `[h, fᵢ] = -⟨αᵢ, h⟩ fᵢ`.
- [Kac] Thm. 1.2: (a), (b) `𝔤̃ = 𝔫̃₋ ⊕ 𝔥 ⊕ 𝔫̃₊` as vector spaces, with `𝔫̃₊` (resp. `𝔫̃₋`) freely
  generated by the `eᵢ` (resp. `fᵢ`); (d) root space decomposition
  `𝔫̃₊ = ⊕_{α ∈ Q₊ \ 0} 𝔤̃_α` with `dim 𝔤̃_α < ∞`; (e) among ideals of `𝔤̃` meeting `𝔥` trivially
  there is a unique maximal one, `𝔯`, and `𝔯 = (𝔯 ∩ 𝔫̃₋) ⊕ (𝔯 ∩ 𝔫̃₊)`.
  (The standard proof builds a representation of `𝔤̃` on the tensor algebra `T(V)`, `V` with
  basis `v₁ … vₙ`; it uses `FreeLieAlgebra` and its enveloping algebra.)
- `𝔤(A) := 𝔤̃(A) / 𝔯`: triangular and root space decompositions, `𝔥 ↪ 𝔤(A)`, the Chevalley
  involution, `dim 𝔤_{±αᵢ} = 1`, `𝔤_{kαᵢ} = 0` for `|k| ≥ 2`.
- The Serre relations hold in `𝔤(A)`: `(ad eᵢ)^{1-aᵢⱼ} eⱼ = 0 = (ad fᵢ)^{1-aᵢⱼ} fⱼ` for `i ≠ j`
  ([Kac] §3.3; the Serre elements generate an ideal of `𝔤̃` meeting `𝔥` trivially).
- Comparison with Mathlib's `Matrix.ToLieAlgebra`: for nonsingular symmetrizable `A` (e.g. finite
  type) it should be isomorphic to `𝔤(A)` once Gabber–Kac (or, in finite type, Serre's theorem)
  is known; for singular `A` it has a smaller Cartan part and should be compared with the derived
  algebra `𝔤'(A)`. Do this comparison only when it is needed or cheap.

### M4. Integrable modules and the Weyl group  `[x]`  ([Kac] Ch. 3)

Done: `Matrix.Realization.reflection`, `coreflection`, `weylGroup`, `realRoots`, W preserves `Q`
(`LinearAlgebra/Matrix/Cartan/WeylGroup.lean`); `KacMoodyAlgebra.IsIntegrable`,
`isIntegrable_adjoint` (Lemma 3.4/3.5), `isSl2Triple`, `exists_int_of_weightSpace_ne_bot`
(Prop. 3.6), `rank_weightSpace_weylGroup` (Prop. 3.7), `rank_rootSpace_weylGroup`,
`reflection_mem_posWeights` (Lemma 3.7), `rank_rootSpace_of_mem_realRoots`
(`Algebra/Lie/KacMoody/Integrable*.lean`). `W` is a Coxeter group (Prop. 3.13):
`Matrix.coxeterMatrix`, `Realization.coxeterGroupHom_injective`, `Realization.coxeterSystem`,
`orderOf_reflection_mul_reflection` (order of `rᵢrⱼ` is `mᵢⱼ`), `isRightDescent_coxeterSystem_iff`
(Lemma 3.11), exchange condition, `KacMoodyAlgebra.ncard_inversionSet` (`ℓ(w)` = number of
positive roots made negative), dominant weights: `exists_sub_apply_eq_rootOf`,
`apply_eq_self_of_dominant` (`LinearAlgebra/Matrix/Cartan/WeylGroup{Tits,Coxeter,Exchange,
Dominant}.lean`, `KacMoody/WeylLength.lean`; proved via Tits' criterion rather than Kac's
argument). Tits cone ([Kac] Prop. 3.12 (a)–(d), worked dually in `Dual K H`,
`LinearAlgebra/Matrix/Cartan/TitsCone*.lean`): `dominantChamber`, `titsCone`,
`exists_nonneg_sub_apply_eq_sum`, `stabilizer_eq_closure_reflection`,
`eq_one_of_apply_eq_self_of_forall_pos`, `eq_of_apply_eq_of_mem_dominantChamber`,
`existsUnique_mem_dominantChamber`, `mem_titsCone_iff` (via positive real coroots),
`convex_titsCone`; real coroots and the coweyl group in `TitsCone/Coroots.lean`.
`TitsCone/Finite.lean` proves that finite Weyl group implies full Tits cone, and that fullness
is equivalent to finiteness of the positive real coroots, over arbitrary ordered fields.
`TitsCone/FiniteConverse.lean` proves the converse and
`finite_weylGroup_iff_titsCone_eq_univ`: (e)(i) iff (ii), in the same dual-space convention.
Finiteness follows from an injective finite-valued simple-coroot image tuple; injectivity
uses chamber uniqueness and freeness at a strictly dominant weight on the entire dual space,
not an assumed faithful action on a smaller span. No symmetrizability or extra
finite-dimensionality hypothesis is needed. `KacMoody/FiniteRoots.lean` proves that
finite Weyl group forces every full root to be real, and that full root-system finiteness
is equivalent to Weyl-group finiteness over every characteristic-zero field, including ℂ.
Its reconstructed averaging proof uses positive integer root heights, not an order on
the scalar field. With an ordered field, this also identifies full root-system finiteness
with fullness of the Tits cone. `KacMoody/DualFiniteRoots.lean` constructs the Weyl-group
isomorphism with the transposed realization and proves the full dual-root branch (e)(iv).
It also transports these roots to the original Cartan space via evaluation, without assuming
that the entire Cartan space is isomorphic to its double dual. Thus Proposition 3.12(e)'s
four conditions are equivalent: finite Weyl group, full Tits cone, finite full roots,
and finite full dual roots, with the stated dual-space convention for the cone.
The root/Weyl equivalences hold over arbitrary characteristic-zero fields; the cone
equivalence uses ordered fields. No finite-type or symmetrizability premise is used.
`TitsCone/Interior.lean` proves the finite-stabilizer ⇒ interior direction of Proposition
3.12(f), for points of the actual Tits cone in the finite-dimensional Hausdorff real topology.
It uses the actual Weyl stabilizer and requires cone membership, not merely finite stabilizer.
`TitsCone/InteriorConverse.lean` proves the converse and the combined
`mem_interior_titsCone_iff_finite_stabilizer`, completing Proposition 3.12(f) under these
topology hypotheses. The proof bounds vanishing real coroots by perturbation and proves
stabilizer-tuple injectivity on the entire dual. Cone membership is explicit in the iff;
no finite-Weyl-group or symmetrizability assumption is added.


- `𝔥`-diagonalizable (weight) modules, weights, `P(V)`; integrable modules (`eᵢ, fᵢ` locally
  nilpotent). The `sl₂`-subalgebras `⟨eᵢ, fᵢ, αᵢ^∨⟩` (connect to Mathlib's `IsSl2Triple`).
- `𝔤(A)` is integrable under the adjoint action ([Kac] Lemma 3.5, via Lemma 3.4 (a)).
- The Weyl group `W ⊂ GL(𝔥*)` generated by fundamental reflections `rᵢ`; weights of integrable
  modules are `W`-invariant with multiplicities ([Kac] Prop. 3.7); `W` is a Coxeter group
  ([Kac] Prop. 3.13; needed later only through the exchange condition / length function —
  check what Mathlib's `CoxeterSystem` provides).
- Real roots, the Tits cone, dominant chamber (only what later milestones use).

### M5. Symmetrizable case: invariant form and Casimir  `[x]`  ([Kac] Ch. 2)

Done: §2.1 (`Matrix.Symmetrization`, `Realization.bilinForm`, `toDual` (ν), `dualBilinForm`,
`rho`, `rhoCheck`; `LinearAlgebra/Matrix/Cartan/Symmetrizable.lean`); Thm. 2.2
(`KacMoodyAlgebra.invForm`, `nondegenerate_invForm`, `lieInvariant_invForm`, `invForm_eq_zero`,
`lie_eq_invForm_smul`, `invForm_e_f`, `rootSpacePairingEquiv`; on 𝔤̃: radical of the form is 𝔯,
`invFormAux_eq_zero_iff_mem_maxIdeal`; `KacMoody/InvariantForm*.lean`). Thm. 2.2 holds for any
symmetrizable integer matrix. Casimir operator (`KacMoody/Casimir*.lean`): the properties of the
form used are packaged as `KacMoodyAlgebra.IsStandardForm` (`isStandardForm_invForm`); dual bases
of root spaces and Lemma 2.4 (`IsStandardForm.casimirSum_lie_left`); `IsStandardForm.casimir` on
modules where `𝔫₊` acts locally finitely (`IsPosFinite`, e.g. any module in 𝒪), Thm. 2.6
(`casimir_lie`), Cor. 2.6 (`casimir_apply_of_lie_e_eq_zero`, `casimir_eq_smul_of_surjective`).


- For symmetrizable `A`: a nondegenerate symmetric invariant bilinear form `(·|·)` on `𝔤(A)`,
  nondegenerate on `𝔥`, pairing `𝔤_α` with `𝔤_{-α}` ([Kac] Thm. 2.2). Use Mathlib's
  `LinearMap.BilinForm` and `LieModule` invariance notions (`Mathlib/Algebra/Lie/InvariantForm`).
- `ρ ∈ 𝔥*` with `⟨αᵢ^∨, ρ⟩ = 1`.
- The generalized Casimir operator `Ω` on `𝔤(A)`-modules in which `𝔫₊` acts locally nilpotently
  ([Kac] §2.5): `Ω = 2ν⁻¹(ρ) + Σᵢ uᵢ uⁱ + 2 Σ_{α>0} Σᵢ e_{-α}^{(i)} e_α^{(i)}`; it
  commutes with the action ([Kac] Thm. 2.6) and acts on a highest-weight module of
  highest weight `λ` by `(λ + 2ρ | λ)` ([Kac] Cor. 2.6).

### M6. Category 𝒪 and highest-weight modules  `[x]`  ([Kac] Ch. 9)

Done (`Algebra/Lie/KacMoody/{Triangular,Verma*,CategoryO}.lean`): subalgebras `nNeg`, `nPos`,
`cartan`, `borel`, `isCompl_nNeg_borel`; `VermaModule` with universal property
`existsUnique_lieModuleHom`, PBW iso `equivEnvNNeg : U(𝔫₋) ≃ₗ M(Λ)`, weights
(`iSup_weightSpace_eq_top`, `finiteDimensional_weightSpace`, `weightSpace_self`),
`maxSubmodule`, `IrreducibleModule` (= L(Λ)) with `isIrreducible`, `eq_of_equiv`; `IsCategoryO`.
`IsCategoryO.lieSubmodule`, `IsCategoryO.quotient` (𝒪 is closed under submodules and quotients).
Formal characters (§9.7, `KacMoody/Character*.lean`): `CharacterRing` (Kac's `ℰ`, as Hahn series
on `WeightOrd`; `WeightOrd.isPWO_iff`), `IsCategoryO.character`, `character_eq_add`,
`VermaModule.finrank_weightSpace_sub` (Kostant partition function), `denominator`,
`VermaModule.denominator_mul_character` (`R · ch M(Λ) = e^Λ`),
`IsCategoryO.isWeylInvariant_character`.
Shapovalov form (§9.4, `KacMoody/Shapovalov.lean`): `transpose` (σ = -ω), `envTranspose`,
`TwistedDual`, `VermaModule.contravariantForm` with `existsUnique_contravariantForm`,
`isSymm_contravariantForm`, `contravariantForm_eq_zero_of_ne`, `mem_maxSubmodule_iff` (radical =
`M'(Λ)`), `nondegenerate_weightSpaceForm_iff`, `IrreducibleModule.nondegenerate_contravariantForm`.
Composition factors (`KacMoody/CompositionSeries*.lean`): `IsLocalCompositionSeries`,
`IsCategoryO.exists_isLocalCompositionSeries` (Lemma 9.6), `IsCategoryO.multiplicity` with
`count_factorWeights_eq_multiplicity` (independence of the series, §9.6), Prop. 9.8
(`mem_cone_and_eq_of_mem_factorWeights`, `mem_cone_and_eq_of_multiplicity_ne_zero`, character form
`coeffAt_denominator_mul_character_ne_zero`). Kac–Kazhdan determinant and criterion: see M12.


- Category `𝒪` ([Kac] §9.1): `𝔥`-diagonalizable, finite-dimensional weight spaces, weights in a
  finite union of cones `λ - Q₊`. Formal characters.
- Verma modules `M(λ) = U(𝔤) ⊗_{U(𝔟)} K_λ` (uses M1: `M(λ) ≅ U(𝔫₋)` as a `U(𝔫₋)`-module), their
  universal property, unique maximal proper submodule, irreducible `L(λ)`; `L(λ) ≇ L(μ)` for
  `λ ≠ μ`.
- The contravariant (Shapovalov) form on `M(λ)`; its radical is the maximal proper submodule
  ([Kac] §9.4; [Kum] Prop. 2.3.2).
- Composition factors: if `L(μ)` is a subquotient of `M(λ)` (or `V` has a "local composition
  series" in which `L(μ)` occurs, [Kac] Lemma 9.6; Lemma 9.8, Prop. 9.8) then `μ ≤ λ` and
  `(λ + ρ | λ + ρ) = (μ + ρ | μ + ρ)` (symmetrizable case, via `Ω`).

### M7. Gabber–Kac  `[x]`  ([Kac] Thm. 9.11; [GK])

Done: **target 1**, `AuxLieAlgebra.maxIdeal_eq_serreIdeal` (`𝔯 = 𝔰` for symmetrizable GCMs, any
realization, char 0) and `SerrePresentedAlgebra.equivKacMoody` (`𝔤̂(A) ≃ 𝔤(A)`,
`KacMoody/GabberKac.lean`; argument reconstructed and written out in the module docstring). Route:
`𝔤̂ = 𝔤̃/𝔰` and its radical (`KacMoody/SerrePresented.lean`: `maxIdeal_eq_serreIdeal_iff`,
`radical_eq_bot_iff`); a nonzero element of `𝔯̂₋` of minimal height `β` is killed by the `eᵢ`, so
`⟨β, αᵢ^∨⟩ ≤ 0` (`SerrePresented/LowestWeight.lean`: `sum_mul_le_zero_of_minimal`); it yields a
syzygy among the `fᵢ v₀` in `⊕ᵢ M(-αᵢ) → M(0)` that is a highest-weight vector modulo lower
syzygies (`SerrePresented/Syzygy.lean`: `exists_syzygy`, via PBW and
`UniversalEnvelopingAlgebra.ker_map_eq_span`); the Casimir, which is `0` on `⊕ᵢ M(-αᵢ)`, forces
`(β|β) = 2(ρ|β)`, contradicting `⟨β, αᵢ^∨⟩ ≤ 0` (`radicalNeg_inf_rootSpace_eq_bot_of_minimal`,
`radicalNeg_eq_bot`). (An alternative reduction to `H₂(𝔫₋)` was removed.)

Original plan:

Statement: target theorem 1. Rough outline only — reconstruct the argument from [Kac] §9.11 /
[GK] and write it out in full in the module docstring before formalizing; do not trust the
details below: let `𝔰₊ ⊂ 𝔯₊ = 𝔯 ∩ 𝔫̃₊` be the ideal generated by the positive Serre elements; if
`𝔯₊ / 𝔰₊ ≠ 0`, pick a root `β` of it of minimal height and consider the resulting lowest-weight
vectors for `𝔫̃₋` in the Serre-presented algebra; the Casimir operator and the integrability of
the Serre-presented algebra give `2(ρ | β) = (β | β)`, which is impossible for `β ∈ Q₊ \ 0`
satisfying the constraints from integrability (use `W`-invariance). Write out the argument in the
module docstring before formalizing it.

### M8. Integrable highest-weight modules  `[x]`  ([Kac] Ch. 10)

Done (`Algebra/Lie/KacMoody/HighestWeight*.lean`): `Matrix.Realization.IsDominantIntegral`,
`FPowQuotient` (= L̃(Λ) = M(Λ)/Σ U(𝔤) fᵢ^{nᵢ+1} v_Λ) with `FPowQuotient.isIntegrable`,
`toIrreducibleModule`, `IrreducibleModule.isIntegrable_iff` (Lemma 10.1),
`IsCategoryO.exists_lieModuleHom_verma_of_isIntegrable`. **Target 2** (Cor. 10.4):
`FPowQuotient.equivIrreducibleModule` (`L̃(Λ) ≃ L(Λ)` for symmetrizable `A`), via
`isIrreducible_of_isIntegrable` (integrable quotients of `M(Λ)` are irreducible) and
`dualBilinForm_add_two_rho_ne` — proved with the Casimir operator directly, not via the character
formula (`KacMoody/CasimirIrreducible.lean`). **Target 3** (Thm. 10.7 (b), complete
reducibility): `IsCategoryO.exists_isInternal_irreducibleModule`,
`IsCategoryO.exists_sSupIndep_irreducibleModule`, `IsCategoryO.complementedLattice`
(`KacMoody/CompleteReducibility.lean`; naturality of Ω: `IsStandardForm.map_casimir`). **Target 4**
(Weyl–Kac character formula, Thm. 10.4): `IrreducibleModule.exp_rho_mul_denominator_mul_character`
(`e^ρ R ch L(Λ) = ∑_w (-1)^{ℓ(w)} e^{w(Λ+ρ)}` in `ℰ`, `CharacterRing.weylAltSum`), coefficientwise
`coeffAt_exp_rho_mul_denominator_mul_character(_apply, _eq_zero)`; denominator identity (10.4.4)
`IrreducibleModule.exp_rho_mul_denominator`; `W`-anti-invariance of `e^ρ R` (§10.2,
`isWeylAntiInvariant_exp_rho_mul_denominator`) (`KacMoody/CharacterAntiInvariant.lean`,
`KacMoody/CharacterFormula*.lean`).


- `L(Λ)` is integrable iff `Λ` is dominant integral ([Kac] Lemma 10.1).
- The Weyl–Kac character formula ([Kac] Thm. 10.4) and target theorem 2 ([Kac] Cor. 10.4).
- Target theorem 3, complete reducibility ([Kac] Thm. 10.7).

### M9 (optional). Finite type  `[x]`

Done (`LinearAlgebra/Matrix/Cartan/FiniteType.lean`, `Algebra/Lie/KacMoody/FiniteType.lean`), with
Mathlib's `Matrix.IsFiniteCartan` as the definition of finite type: `finite_weylGroup`,
`finite_realRoots`, `finrank_eq_card_of_isFiniteCartan`, `KacMoodyAlgebra.roots_eq_realRoots`
([Kac] Thm. 5.6 (a)), `finite_roots`, `finrank_rootSpace_of_mem_roots`, `finiteDimensional`,
`isSemisimple` (via `invForm` and `exists_h_mem_of_ne_bot`: nonzero ideals of `𝔤(A)` meet `𝔥`).
`𝔤(A) ≅ Matrix.ToLieAlgebra K A` in finite type: `toLieAlgebraEquiv` (M3). Comparison with Geck's
construction (`KacMoody/Geck.lean`; Kac's matrix is `b.cartanMatrixᵀ` in Mathlib's convention):
`LieAlgebra.Basis.kacMoodyEquiv` (any Mathlib `LieAlgebra.Basis` with finite-type Cartan matrix in a
finite-dimensional Lie algebra gives `𝔤(A) ≃ L`), with the Serre relations
`LieAlgebra.Basis.ad_e_pow_e_eq_zero/ad_f_pow_f_eq_zero`; `RootPairing.GeckConstruction.
equivKacMoodyAlgebra`, `equivSerrePresentedAlgebra`, `equivToLieAlgebra` (Serre's theorem linking
Mathlib's two constructions). Weyl's complete reducibility (`KacMoody/FiniteDimensional.lean`,
deduced from target 3): `exists_isInternal_irreducibleModule_of_finiteDimensional`,
`complementedLattice_of_finiteDimensional`, `IrreducibleModule.finiteDimensional_iff` (`L(Λ)` is
finite-dimensional iff `Λ` is dominant integral); generic sl₂ facts
(`LieLean/Algebra/Lie/Sl2.lean`): `IsSl2Triple.isNilpotent_toEnd_e/f`,
`iSup_eigenspace_toEnd_h_eq_top` (`h` diagonalizable with integer eigenvalues on
finite-dimensional modules, any char-0 field), `iSup_primitiveSpan_eq_top` (spanned by `f`-strings
through primitive vectors); the raising operator on weight spaces
(`LieLean/Algebra/Lie/Sl2Raising.lean`, [Hum] §7.2): `eᵏ` maps `M_{u-2k}` onto `M_u` for `k ≤ u`
(`exists_pow_toEnd_e_eq`) and is injective on `M_w` for `w + k ≤ 0`
(`eq_zero_of_pow_toEnd_e_eq_zero`), `dim M_{-n} = dim M_n` (`finrank_eigenspace_neg`), so the
Jordan type of `e` is determined by the weight multiplicities; perturbations
(`LieLean/Algebra/Lie/Sl2Conjugacy.lean`, cf. Kostant): if `a` commutes with the action and
`E - e` has `[a, -]`-degree `≥ 1` with `[h + a, E] = 2E`, then `E` is conjugate to `e`
(`exists_conj_eq_toEnd_e`).

For a Cartan matrix of finite type: `𝔤(A)` is finite-dimensional semisimple and agrees with
Mathlib's Geck construction and `Matrix.ToLieAlgebra` (Serre's theorem, [Hum] §18); Weyl's complete
reducibility for finite-dimensional modules of semisimple Lie algebras ([Hum] §6). These are
valuable for Mathlib on their own and may be taken up whenever convenient.

## Phase 2: towards categorification

Phase 1 (M1–M9, the four target theorems) is complete. Phase 2 builds the decategorified
structures that categorification lifts. KLR (quiver Hecke) algebras, 2-Kac–Moody algebras and
categorical actions are **not** part of Phase 2.

### M10. Coxeter groups: Bruhat order, parabolic subgroups, Matsumoto  `[x]`  ([HumC] Ch. 5, [BB])

Done (`LieLean/GroupTheory/Coxeter/`, arbitrary Coxeter systems): strong exchange and deletion
(`Exchange.lean`, `Deletion.lean`: `mem_rightInvSeq_iff`, `exists_sublist_isReduced`,
`isReduced_iff_nodup_rightInvSeq`, `ncard_setOf_isRightInversion`); Bruhat order (`Bruhat.lean`:
`BruhatLE`, subword property `IsReduced.bruhatLE_iff`, `bruhatLE_inv_iff`, lifting property
`BruhatLE.lifting`, chain property `bruhatLE_iff_reflTransGen`, `finite_setOf_bruhatLE`,
`BruhatOrder` partial order); Matsumoto's theorem (`Matsumoto.lean`:
`reflTransGen_braidMove_of_isReduced`, `exists_eq_of_braidMove`, `braidLift`); parabolic
subgroups (`Parabolic*.lean`: `minCosetReps`, `w = w^J w_J`, `parabolicCoxeterSystem`,
`length_parabolicCoxeterSystem`); longest element (`Longest.lean`); geometric representation over
an algebraically closed char-0 field (`GeometricRepresentation.lean`:
`orderOf_simple_mul_simple` — the order of `sᵢsⱼ` is `mᵢⱼ` — and `simple_injective`, two TODOs
of Mathlib's `Coxeter/Basic.lean`; faithfulness of that opaque specialization is not proved).

**Faithfulness scope correction.** Exact-order primitive roots alone do not ensure a faithful
geometric representation. `GeometricRepresentation/RootChoice.lean` exposes those choices and
identifies the existing opaque construction as a specialization. The explicit `(5,10,2)` Coxeter
presentation in `CounterexampleMatrices.lean`, primitive-root certificates in
`CounterexampleRoots.lean`, and formula-level bridge in `Counterexample.lean` prove
`GeometricParametric.exists_nonfaithful_choice`: an admissible root choice gives the actual
geometric lift a nontrivial kernel word. The same witness proves noninjectivity with the units
of the endomorphism ring as a genuine group codomain. These are reconstructed exact proofs,
not a faithfulness theorem from [HumC]. The root identification left separate in the matrix
module is completed by the root and bridge modules. This refutes uniform faithfulness over
all admissible choices; it does **not** decide faithfulness of the fixed opaque
`Classical.choose` specialization or refute the canonical real geometric representation.

**Canonical faithfulness proved.** `GeometricRepresentation/Canonical.lean` constructs the
actual real cosine-coefficient representation and its lift to units of the endomorphism ring.
`CanonicalGeometric.representationUnits_injective` and `representation_injective` prove
[HumC] §§5.3–5.4 faithfulness, with explicit finite/infinite dihedral formulas and the
root-sign/length induction. The arbitrary-rank finitely supported root space is a proved
extension of the source's finite-generator setting. `canonicalComplex_injective` transfers
faithfulness through the proved intertwiner to the explicit exponential root choice, not
the opaque choice above. No geometric faithfulness assumption enters the combinatorial
exchange/parabolic dependencies.


For a general Coxeter system (Mathlib's `CoxeterSystem`; applies to our
`Realization.coxeterSystem`):
the Bruhat order (via reflections `T` and length), the subword property, chain property and
`w ≤ w' ↔ w⁻¹ ≤ w'⁻¹`; Matsumoto's theorem (reduced words are connected by braid moves);
standard parabolic subgroups `W_J`, minimal coset representatives `W^J` and `w = w^J w_J`;
the longest element for finite `W`.

### M11. Iwahori–Hecke algebras and Kazhdan–Lusztig theory  `[x]`  ([HumC] Ch. 7, [KL], [BB] Ch. 5)

Done (`LieLean/GroupTheory/Coxeter/Hecke/`; convention `(T_s - q)(T_s + 1) = 0`, any commutative
ring `R`, any `q : R`): `IwahoriHeckeAlgebra cs q` (constructed via the regular representation,
without Matsumoto) with basis `T w`, `T_simple_mul_T`, `T_mul_T`, quadratic relation, `isUnit_T`,
`algHom_ext`; specialization `equivMonoidAlgebra`, `baseChangeEquivMonoidAlgebra`
(`𝓗 ⊗ S ≅ S[W]` when `q ↦ 1`), `specializeOne`; bar involution `bar`, `barL` (over `ℤ[v^±]`,
`q = v²`) with `barL_barL`; `R`-polynomials `rPoly` with recursion `rPoly_mul_simple`,
`rPoly_self`, triangularity via subwords (`exists_sublist_of_rPoly_ne_zero`), polynomiality.
General Coxeter facts: strong exchange condition `CoxeterSystem.mem_rightInvSeq_iff`,
`exists_mul_eq_wordProd_eraseIdx` (`LieLean/GroupTheory/Coxeter/Exchange.lean`),
`induction_mul_simple` (now in `Coxeter/Exchange.lean`). Presentation
(`Hecke/Presentation.lean`): `IwahoriHeckeAlgebra.lift`
(quadratic + braid relations, via Matsumoto), `equivHeckeAlgebra` with the concrete
`CoxeterMatrix.HeckeAlgebra`; involutions (`Hecke/Involutions.lean`): `ind`, `sgn`,
`antiInvolution` (`T_w ↦ T_{w⁻¹}`), `signTwist`, `barSignTwist`; parabolic subalgebras
(`Hecke/Parabolic.lean`): `parabolicHom` (injective), `leftBasis`/`rightBasis` (`𝓗` free over
`𝓗_J` on minimal coset representatives), `InducedModule`, `inducedBasis`, `ParabolicModule`.
Kazhdan–Lusztig theory (`Hecke/KazhdanLusztig*.lean`, [KL]'s normalization
`C'_w = v^{-ℓ(w)} Σ_{y≤w} P_{y,w}(q) T_y`): `existsUnique_klBasis` ([KL] Thm. 1.1), `klBasis`,
`klPoly`, `klMu`, `klPoly_self`, `klPoly_eq_zero_of_not_bruhatLE`, degree bound
`two_mul_natDegree_klPoly_add_length_lt`, `klSimple_mul_klBasis`, recursion `klPoly_simple_mul`
([KL] (2.2.c)), `klPoly_simple_mul_left`, `coeff_zero_klPoly`, `klMu_eq_one`,
`klPoly_inv_inv`, `specializeOne_klBasis`; Soergel's normalization up to `v ↦ v⁻¹`
(`coeff_toFinsupp_klBasis_eq_zero`). Parabolic KL theory (`KazhdanLusztig/{Canonical,Parabolic,
ParabolicRelations}.lean`): an abstract Lusztig lemma `existsUnique_canonical` and [Lus]
Lemma 24.2.1 for families over posets with finite intervals
(`LaurentPolynomial.IsLusztigFamily.existsUnique`, `KazhdanLusztig/CanonicalFamily.lean`); bar involution
`parabolicBar` on the induced modules (Deodhar's `u = q` and `u = -1`),
`existsUnique_parabolicKLBasis`, `parabolicKLPoly` (support, degree bound), Deodhar's relations
`parabolicKLPoly_sgn` (alternating sums of `P_{y,d}`) and `parabolicKLPoly_ind`
(`P_{d'w_J, dw_J}`, finite `W_J`); rank ≤ 2 (`KazhdanLusztig/Dihedral.lean`):
`bruhatLE_iff_of_card_le_two`, `klPoly_eq_one_of_card_le_two`.
`ParabolicRecursion{,/Mu,/SignProjection}.lean` defines `parabolicKLMu` for both inducing
characters, identifies it with the normalized `v⁻¹` coefficient, and proves odd-degree,
support and diagonal formulas. `klBasis_simple_smul_parabolicKLBasis_sgn` proves the complete
sign-module `C'_s` multiplication recursion for arbitrary parabolic subgroups, by projection
of the ordinary recursion. `ParabolicRecursion/Index.lean` proves the spherical/index (`u = q`)
multiplication recursion `index_klBasis_simple_smul` for arbitrary parabolic subgroups, without
finiteness of `J` or `W_J`. Its ascent correction uses the genuine parabolic μ-coefficients at
effective descents (ordinary descents and nonminimal boundary indices) strictly below `w`;
descent and boundary branches have eigenvalue `v + v⁻¹`. The proof derives the normalized
standard action and then uses canonical uniqueness, not a finite-parabolic reduction.


The Hecke algebra `𝓗(W)` over `ℤ[v, v⁻¹]` with standard basis `T_w` (constructed without Matsumoto
via the regular representation, [Bou] Ch. IV §2, Exercise 23), the quadratic relation, the bar
involution, `R`-polynomials; existence and uniqueness of the Kazhdan–Lusztig basis `C'_w`
([KL] Thm. 1.1), KL polynomials `P_{y,w}` (degree bound, `P_{w,w} = 1`, `P_{y,w} = 0` unless
`y ≤ w`), specialization `v = 1` to `ℤ[W]`.

### M12. Deeper category 𝒪  `[x]`  ([Kac] §9, [HumO], [KK])

*Maintainer decisions (2026-10-21, issue #7).* Remaining [HumO] items: Thm. 4.12 (Shapovalov
elements) first. Then `Extⁿ_𝒪` for Thm. 6.9–6.15 and Prop. 7.2 (b), by whichever construction is
easier (projective resolutions in `𝒪` on a tie). `ker_bggDiff_eq_range` is accepted as Thm. 6.2.
Bott's Thm. 6.6 in the `𝔫`-cohomology form by duality if that is cheap, otherwise the
`𝔫₋`-homology form stands. Prop. 7.8 as a homomorphism on the completed Grothendieck group
(`multiplicities`). Props. 7.3 and 7.4 are not formalized. Ch. 1 results quoted from standard texts,
and Ch. 10 items through projective functors (§10.8) or Duflo's theorem, only where a target needs
them. Thm. 6.5 (a) gets no erratum: its proof stays marked reconstructed.

`Extⁿ_𝒪` ([HumO] Ch. 6, Prop. 7.2 (b)) done, for `𝔤` of finite type over an algebraically closed
field of characteristic zero. `𝒪` is the abelian full subcategory `CategoryO P` of `U(𝔤)`-modules
(`KacMoody/CategoryOAbelian.lean`) with enough projectives (`CategoryO.instEnoughProjectives`), and
`Extⁿ_𝒪` is Mathlib's `Abelian.Ext`. Prop. 6.9 as upper bounds
(`CategoryO.hasProjectiveDimensionLT_verma_weylDot`,
`CategoryO.hasProjectiveDimensionLT_simple_weylDot`, `CategoryO.hasProjectiveDimensionLT_of_multiplicity`);
Thm. 6.11 (a) for arbitrary weights (`CategoryO.ext_verma_eq_zero`, `CategoryO.ext_simple_eq_zero`)
and (b) (`CategoryO.ext_verma_weylDot_verma_eq_zero`,
`CategoryO.ext_verma_weylDot_simple_eq_zero`); Thm. 6.12
(`CategoryO.ext_verma_dualVerma_eq_zero`); Thm. 6.13 (`CategoryO.tfae_isStdFiltered`); finiteness
of `Extⁿ` and of the projective dimension of `M(μ)` (`CategoryO.instFiniteExt`,
`CategoryO.hasProjectiveDimensionLT_verma`); Prop. 6.14, Delorme's formula
(`CategoryO.character_eq_sum_eulerChar`, `CategoryO.multiplicity_eq_sum_eulerChar`); Prop. 7.2:
translation functors on `𝒪` (`CategoryO.translationFunctor`, exact and `K`-linear), the adjunction
(`CategoryO.translationAdj`) and `Extⁿ_𝒪(T X, Y) ≅ Extⁿ_𝒪(X, T' Y)`
(`CategoryO.extTranslationEquiv`, `KacMoody/CategoryOTranslation.lean`).
Equality cases of Prop. 6.9 (`Λ` dominant integral): `CategoryO.projectiveDimension_verma_weylDot`
(`pd M(w·Λ) = ℓ(w)` for every `w`, `KacMoody/CategoryOProjDimensionEq.lean`) and
`CategoryO.projectiveDimension_simple_weylDot` (`pd L(w·Λ) = 2ℓ(w₀) - ℓ(w)` for every `w`,
`KacMoody/CategoryOProjDimensionSimple.lean`; `projectiveDimension_simple` is `w = 1`), so the
block of `Λ` has global dimension `2ℓ(w₀)`. Both lower bounds come from wall-crossing: the
sequences `0 → M(w sᵢ·Λ) → Θ M(w·Λ) → M(w·Λ) → 0` for Verma modules, and for simple modules the
cokernel of the adjunction morphism `L(w·Λ) → Θ L(w·Λ)`, with descending induction on `ℓ(w)` from
`L(w₀·Λ) = M(w₀·Λ)` (reconstructed; Humphreys leaves it as an exercise, and no twisting functors
are needed). [HumO] Prop. 6.15 (maintainer decision 2026-10-22, issue #7): part (b) done,
`CategoryO.nonempty_ext_verma_linearEquiv_nPosCohomology` (`Extⁿ_𝒪(M(μ), N) ≅ Hⁿ(𝔫, N)_μ` for `N`
in `𝒪`, `KacMoody/CategoryOExtCohomology.lean`), by dimension shifting along embeddings into the
injectives `Q^∨` of `𝒪`, whose positive-degree `𝔫`-cohomology vanishes
(`KacMoody/InjectiveCohomology.lean`, via `KacMoody/DualVermaCohomology.lean` and the duality
of `Homology/CochainDuality.lean`); the isomorphism comes from equal finite dimensions. Part (a)
done: `CategoryO.nonempty_ext_linearEquiv_relCohomology` (`Extⁿ_𝒪(M, N) ≅ Hⁿ(𝔤, 𝔥; Hom_K(M, N))`
for `M`, `N` in `𝒪`, `KacMoody/CategoryOExtRelative.lean`), by dimension shifting in `N` along
`N ↪ Q^∨`: `Hⁿ(𝔤, 𝔥; Hom_K(M, Q^∨))` vanishes for `n > 0` by induction on `n` over projective
presentations of `M` (`relAcyclic_restrictedDual_projectiveCoverAmbient`, from
`KacMoody/RelativeStdFiltration.lean` and `Homology/RelativeHom.lean`), and degree `0` is
`Hom_𝔤(M, N)`; equal finite dimensions give the isomorphism (not a natural one; reconstructed).
Bott's Thm. 6.6 in the `𝔫`-cohomology form (`KacMoody/Kostant/Cohomology.lean`, every
symmetrizable GCM, `λ` dominant integral): `IrreducibleModule.finrank_nPosCohomology_eq_one`
(`dim H^{ℓ(w)}(𝔫, L(λ))_{w·λ} = 1`) and `IrreducibleModule.finrank_nPosCohomology_eq_zero` (the
other weight spaces vanish), deduced from the `𝔫₋`-homology form (Garland–Lepowsky, M13) by the
weight-space duality `finrank_nPosCohomology_restrictedDual` (`dim Hᵏ(𝔫, V^∨)_μ =
dim H_k(𝔫₋, V)_μ` for `V` in `𝒪`; `Homology/CochainDualityFinrank.lean`,
`Homology/Transport.lean`) and `L(λ) ≅ L(λ)^∨`; reconstructed. With Prop. 6.15 (b), in finite
type: `CategoryO.finrank_ext_verma_simple_eq_one` (`dim Extᵏ_𝒪(M(w·λ), L(λ)) = 1` for
`ℓ(w) = k`) and `CategoryO.finrank_ext_verma_simple_eq_zero`. The homological dimension statement
`dim H_k(𝔫₋, L(Λ)) = #{w ∈ W | ℓ(w) = k}` holds for every symmetrizable GCM
(`IrreducibleModule.finrank_homology`, `KacMoody/Kostant/Dimension.lean`).
Prop. 7.8 done (`KacMoody/TranslationGrothendieck.lean`; finite type, algebraically closed
characteristic-zero field, arbitrary antidominant `λ, μ` with the same positive roots orthogonal to
`λ + ρ` and `μ + ρ`): `translationClassMap` (`e^{x·λ} ↦ e^{x·μ}` on the completed Grothendieck
group), `multiplicities_translation_of_sameFacet` (`[T_λ^μ V] = translationClassMap λ μ [V]`),
`translationClassMap_exp`, `translationClassMap_verma`, the inverse
`translationClassMap_translationClassMap`, and `translation_irreducible_of_sameFacet_of_isAntidominant`
(`T_λ^μ L(w·λ) ≅ L(w·μ)` for all `w ∈ W`).

Thm. 4.12 (Shapovalov elements) done: `KacMoody/ShapovalovElement/` defines
`IsShapovalovElement` (polynomial families `λ ↦ θ(λ) ∈ U(𝔫⁻)_{-rγ}` with the maximal-vector
property on the hyperplane `⟨λ + ρ, γ^∨⟩ = r` and leading term `∏ yⱼ^{r aⱼ}` modulo lower PBW
degree) and proves `VermaModule.shapovalov`: existence for every positive root and `r > 0`, and
uniqueness modulo `U(𝔟⁻)(h_γ + ρ(h_γ) - r)` (`IsShapovalovElement.exists_sub_eq_smul`), for `𝔤` of
finite type over an algebraically closed field of characteristic zero. The proof follows [HumO]
§4.13: induction on height through `γ = s_j β`, the commutator expansion of `y_j^n θ_β`
(`UniversalEnveloping/Commutator.lean`), the PBW symbol calculus (`UniversalEnveloping/Symbol.lean`)
and Zariski density on the hyperplane.

Done: `UniversalEnvelopingAlgebra.instIsDomain` (`UniversalEnveloping/Domain.lean`, via graded
PBW); `KacMoody/VermaHom.lean`: `primitiveVectors`, `VermaModule.homEquiv`
(`Hom(M(μ), V) ≃ primitive vectors of weight μ`), `injective_of_ne_zero`,
`exists_injective_reflection`, `finrank_hom_reflection` (`M(rᵢ·λ) ↪ M(λ)`, unique up to scalar);
`KacMoody/Grothendieck.lean`: `sumIrreducibleCharacter(_injective)`,
`IsCategoryO.character_eq_sumIrreducibleCharacter` (`ch V = Σ [V:L(μ)] ch L(μ)`), `multiplicities`
(class in the completed Grothendieck group), `character_eq_iff`, `multiplicity_eq_add`,
`VermaModule.multiplicity_self`. **Correction:** the unrestricted claim
`dim Hom(M(μ), M(λ)) ≤ 1` is false in Kac–Moody generality, not merely missing an Ore argument.
At critical affine level, Arakawa–Fiebig, *On the restricted Verma modules at the critical level*,
Thm. 4.7(2) ([arXiv:0812.3334](https://arxiv.org/html/0812.3334)), gives
`dim Hom(Tⁿ M(λ), M(λ)) = p(-n)`, where `p` is the rank-coloured partition function.
For underlying finite rank one and `n = -2`, this dimension is 2. Liu's introduction also
explicitly notes failure of the general bound
([arXiv:2009.04147v2](https://arxiv.org/html/2009.04147v2)). This is a literature-backed
counterexample, not a Lean formalization of the counterexample. The finite-type and appropriate
noncritical hypotheses must be retained in any extension beyond the proved dominant dot-orbit
result; the unrestricted statement is withdrawn, not marked proved.
`KacMoody/VermaHomTwoRoots.lean` proves the local bound for arbitrary highest weights at
difference `αᵢ + αⱼ`, for distinct connected nodes, over characteristic-zero fields.
At a mutual `-1` edge and highest-weight coroot values `-1/2`, it constructs a nonzero
singular vector and injective Hom, proving dimension exactly one, with a concrete rational
`A₂` instance. This does not settle arbitrary finite-type weights or general noncritical blocks.
`KacMoody/VermaHomFiniteType.lean` proves `dim Hom(M(μ), M(Λ)) ≤ 1` for arbitrary source
weight `μ` and dot-regular integral target `Λ` in finite type, over an algebraically closed
characteristic-zero field, with finite-dimensional Cartan and explicit symmetrization.
It proves, rather than assumes, a dominant-integral dot representative by integer-height
maximization and that a nonzero Hom forces a common dot orbit via actual KK multiplicities.
The orbit-forcing statement permits arbitrary weights. `KacMoody/VermaHomIntegral.lean`
now extends the dimension bound to every integral target, including singular targets,
with the same field, finite-type, symmetrization and finite-dimensional-Cartan hypotheses.
It proves the closed-endpoint sl₂ injectivity lemma, actual primitive-vector lifting at
the singular wall, source-only reflection invariance and weakly dot-dominant uniqueness.
`KacMoody/VermaHomGeneralFiniteType.lean` now proves the full finite-type bound for arbitrary
source and target weights, without integrality or regularity. It constructs an irreducible
Verma embedding using the finite KK-linked Weyl orbit and reverse-dominance maximality,
then uses uniformity and injective restriction to prove scalar uniqueness. Algebraic closure,
characteristic zero, finite-dimensional Cartan, finite Cartan and symmetrization remain
explicit. Finite-dimensionality of Hom is supplied by the existing primitive-vector theorem.
These arguments are reconstructed.
`KacMoody/VermaUniformity.lean` proves actual left Ore for the enveloping algebra of any
finite-dimensional Lie algebra over a field, using PBW polynomial growth rather than an
assumed Ore instance. It instantiates this for finite-type `U(𝔫₋)` and proves that any two
nonzero submodules of an arbitrary-weight Verma module intersect nontrivially. This is the
uniformity step used by the full arbitrary-weight Hom theorem; this module alone does not
give the dimension bound. Neither integrality nor algebraic closure is needed
for uniformity; the finite-type application retains characteristic zero and finite Cartan.
Blocks, tensor products, translation (`KacMoody/{Blocks,TensorProduct,
Translation}.lean`): Casimir block decomposition `IsCategoryO.isInternal_casimirBlock`,
`multiplicity_casimirBlock`; `IsCategoryO.tensorProduct`, `character_tensorProduct`
(`ch(V ⊗ W) = ch V · ch W`), `IsIntegrable.tensorProduct`,
`IrreducibleModule.exists_isInternal_tensorProduct` (`L(Λ) ⊗ L(Λ')` decomposes);
`IsStandardForm.translation` with exactness on characters `character_translation_eq_add`,
`denominator_mul_character_tensorProduct_verma`. `KacMoody/Blocks/Exact.lean` now constructs
actual restricted Lie-module maps and proves injectivity, surjectivity and kernel/image
exactness for Casimir-block restriction. Injectivity and middle exactness use positive-finite
modules; surjectivity is stated for category-O modules. These are actual morphism results,
not just character equalities. The subsequent full-central projection, facet exclusion and
translation results below prove the Verma and dual-Verma parts of [HumO] Thm. 7.6 for integral
weights in finite type over algebraically closed characteristic-zero fields, as is the
upper-closure criterion Thm. 7.9 for integral weights (below). The non-integral case (Lemma 7.5, Thm. 7.6, Prop. 7.7, Thm. 7.9) is proved in
`KacMoody/TranslationNonintegral.lean` and `KacMoody/TranslationUpperClosureNonintegral.lean` (status section).
`KacMoody/TensorVerma.lean` proves the actual left-regular enveloping tensor identity over
any commutative ring, with a Hom-module inverse and both inverse laws. Its PBW specialization
identifies `U(n₋) ⊗ Z_trivial` with `M(Λ) ⊗ Z`, equivariantly for `n₋`, and constructs
injective coefficient-subspace maps with monotone ranges and top range the whole tensor
module. `KacMoody/TensorVermaStability.lean` upgrades these same concrete ranges to full
Lie-algebra submodules for Borel-stable coefficient spaces, proves monotonicity and bottom/top
identities, and constructs injective shifted-Verma maps from primitive coefficient cosets.
For a one-dimensional weight coefficient step, `shiftedVermaEquivTensorBorelStep` identifies
the shifted Verma module with the actual image of the upper piece in the ambient quotient
by the lower piece. The literal nested-submodule quotient wrapper is not packaged.
`KacMoody/TensorVermaFiltration.lean` now constructs the finite weight-compatible Borel flag
and a strict, exhaustive full-Lie-algebra tensor-Verma standard filtration. Every canonical
successive quotient image is equivalent to `M(Λ + μ)`, with factor count equal to the actual
dimension of `Z_μ`. The coefficient module is finite-dimensional and Cartan-diagonalizable;
the characteristic-zero field and finite-index realization are retained, without finite-type,
dominance, integrality or algebraic-closure assumptions. Repeated weights and the zero module
are included. These are reconstructed arguments. The later translation results below supply
facet exclusion and dual compatibility in the stated integral, finite-type setting.
`KacMoody/VermaCentralCharacter.lean` constructs the actual full-centre algebra character
`Z(U(g)) →ₐ[K] K` of each Verma module and proves scalar action on every vector. Nonzero
Verma morphisms force equal characters, and scalar action passes to their images and
surjective quotients. Integral dot-Weyl invariance follows from genuine reflection embeddings,
including negative and zero pairings, for generalized Cartan matrices without finite type.
This is not character separation/classification, nonintegral invariance, a Harish-Chandra
isomorphism or full-central block decomposition. Casimir blocks remain a distinct construction.
`KacMoody/CentralBlocks.lean` constructs genuine simultaneous generalized full-centre
character submodules, actual restricted morphisms, injection reflection, kernel/image
exactness and family independence. Category-O weight spaces prove local finiteness under
the entire centre; over an algebraically closed field, finite simultaneous spectral
decomposition proves surjective lifting and preservation of actual short exact sequences.
Only the middle term needs category O. Verma modules and their irreducible quotients have
the expected block equal to top and distinct-character blocks zero.
`KacMoody/CentralDecomposition.lean` proves full-central character-indexed internal direct-sum
decomposition and constructs natural full-Lie-module projections. Spectral functions on nonzero
joint generalized spaces are proved to be algebra characters, not assumed to be characters.
Local central finiteness supplies actual finite-dimensional invariant subspaces; the whole
module need not be finite-dimensional. Projections have exact block range, are idempotent and
orthogonal, and reconstruct each vector with finite support. Category-O corollaries use its
proved local central finiteness. Algebraic closure is explicit for decomposition; no finite-type
or characteristic-zero hypothesis is added. No Harish-Chandra or character classification is claimed.
`KacMoody/CentralTensorFiltration.lean` projects the actual tensor-Verma standard filtration
to every full-central block. Its pieces are literally the central-projection images, equivalently
intersections with the block. Canonical successive quotient images are the actual shifted Verma
modules when their central character matches, and zero otherwise; retained weight multiplicities
equal the coefficient weight-space dimensions. Category O is derived from the finite-dimensional
Cartan-diagonalizable coefficient module. Algebraic closure and characteristic zero are explicit;
no finite type, dominance, integrality or character separation is assumed. The projected chain
retains zero steps and is monotone, not asserted strict. Facet exclusion, central-character
classification and dual compatibility for the translation theorem are proved below
(`KacMoody/TranslationFacet.lean`, `VermaModule.centralCharacter_eq_iff`, `KacMoody/TranslationDuality.lean`).
`KacMoody/HarishChandra.lean` constructs the actual weight-independent PBW projection to
`SymmetricAlgebra K H`. Its unshifted evaluation at every weight is the actual highest-vector
coefficient; on the full enveloping centre it recovers the Verma central character. Polynomial
identity over infinite fields proves multiplicativity, giving the genuine central algebra map.
The characteristic-zero realization setting is retained without extra finite-type, algebraic-closure
or weight-integrality assumptions.
`KacMoody/HarishChandraInvariance.lean` proves dot-Weyl invariance of the actual full-central
Verma character at arbitrary weights. Affine-line polynomial density extends the proved
single-integral-coroot reflection identity without requiring all weight pairings to be integral.
The unshifted HC polynomial is dot-reflection invariant; translation by negative rho gives
ordinary reflection-invariant polynomials and all-Weyl evaluation invariance. No additional
finite-type, symmetrization, algebraic-closure or Cartan-dimension hypothesis is added beyond
the supplied characteristic-zero GCM realization. Invariance alone does not prove classification; the
finite-type HC isomorphism and character separation are proved below (`shiftedHarishChandraEquiv`,
`VermaModule.centralCharacter_eq_iff`).
`KacMoody/HarishChandraSymmetrization.lean` constructs factorial-normalized degreewise
symmetrization from Mathlib's symmetric tensor quotient into the actual enveloping algebra.
It intertwines diagonal infinitesimal adjoint operators with commutators and sends invariant
tensors into the full centre. Its diagonal normalization includes degree zero. The central lift
is linear, not asserted multiplicative; its HC evaluation is the genuine Verma character of
the same central element. The characteristic-zero central-lift interface allows arbitrary
dimension, with the current scalar/index universe restriction inherited from symmetric powers.
`KacMoody/HarishChandraSymbol.lean` proves actual PBW filtration membership and identifies
the normalized symmetrization's leading symbol with the graded-PBW image of the canonical
symmetric-tensor product. This includes degree zero and the same actual invariant-tensor
central lift. Filtration membership needs only a field; symbol compatibility assumes exactly
nonzero degree factorial, supplied in all degrees by characteristic zero. Positive-degree
filtration drop is equivalent to vanishing commutative product.
`KacMoody/HarishChandraHomogeneous.lean` identifies the actual symmetric tensor quotient
with the full homogeneous component, independently defined by powers of the generator
submodule and certified against Mathlib's homogeneous polynomials under every basis.
The coefficientwise inverse and both inverse laws hold over every field, in arbitrary
dimension and degree, including zero. An independently constructed derivation intertwines
diagonal insertion for every endomorphism. In characteristic zero, every actual adjoint-invariant
homogeneous symbol has a central enveloping lift with exactly that PBW symbol. The scalar
universe remains `K : Type`.
`KacMoody/HarishChandraGraded.lean` proves that actual HC preserves PBW degree and its
top homogeneous component is genuine Cartan restriction of the canonical full PBW symbol,
for every filtered enveloping element. The exact total formula uses adapted ordered PBW
coordinates, not total symmetrization. Translation changes only lower terms, including an
exact zero correction in degree zero, so the actual negative-rho shifted HC has the same
top symbol. The same invariant-homogeneous central lift now has its shifted HC leading
term identified. No extra dimension hypothesis is added beyond the supplied `Realization`
and its `finrank_add_rank` constraint. Chevalley extension is now proved below; HC image/injectivity
and character separation are proved below (`shiftedHarishChandraEquiv`,
`VermaModule.centralCharacter_eq_iff`). Graded compatibility alone is not the HC isomorphism.
`KacMoody/ChevalleyInvariance.lean` proves that actual infinitesimal invariant symbols
restrict to Weyl-invariant Cartan symbols in all degrees. In finite type it derives full
and Cartan Killing nondegeneracy and the adjoint/coadjoint identification, including the
contragredient sign and the commuting restriction diagram. Literal coordinate-polynomial
restriction therefore lands in polynomials fixed by every actual Weyl element. This is
the invariance direction of [Etingof, Lecture 10, Thm. 10.1], reconstructed through the
independently proved central lift and graded HC; no circular extension or image premise.
Chevalley extension and restriction injectivity are completed below, as are the HC isomorphism
(`shiftedHarishChandraEquiv`) and character separation (`VermaModule.centralCharacter_eq_iff`).
`KacMoody/TracePower.lean` constructs genuine invariant homogeneous coordinate polynomials
`Tr(ρ(x)^n)` for actual finite-dimensional Lie modules. Literal Cartan restriction equals
the power sum weighted by actual weight-space dimensions, with finite support proved.
Finite-type diagonalizability and finite-dimensionality of dominant-integral irreducibles
come from production theory, not additional extension premises. This supplies the trace-power
step of Etingof Lecture 10, Thm. 10.1(ii), including degree zero and the zero module.
`KacMoody/ChevalleyOrbit.lean` proves finite saturated lower cones, actual character expansion
into distinct Weyl orbits, and integer dominance-unitriangular inversion. Degree-independent
integer coefficients express every dominant-integral distinct-orbit power sum in actual
irreducible character powers, producing a genuine homogeneous infinitesimally invariant
extension. The stabilizer factor for full Weyl sums is explicit; singular weights, degree zero
and empty root indices are included.
`KacMoody/ChevalleySurjectivity.lean` completes dominant-power spanning by characteristic-zero
interpolation on the actual dominant-integral additive monoid. Finite Weyl averaging proves
that distinct dominant-orbit powers span exactly the full homogeneous Weyl-fixed space.
Actual invariant homogeneous extensions and finite homogeneous decomposition then prove
surjectivity of literal coordinate Cartan restriction from infinitesimal invariants onto
all Weyl-fixed Cartan polynomials. This holds for the finite-type realization over arbitrary
characteristic-zero fields, including degree zero and empty simple-root indices, with no
spanning or extension premise.
`KacMoody/ChevalleyInjectivity.lean` proves restriction injectivity and hence
`chevalleyRestriction_bijective` / `chevalleyRestrictionEquiv`: literal coordinate restriction
is a bijection from the infinitesimal invariants onto the Weyl-fixed Cartan polynomials, in
finite type over every characteristic-zero field. The general criterion
`LieAlgebra.eq_zero_of_invariant_of_restrict_eq_zero` needs only a finite basis of weight
vectors whose weight-zero members span the Cartan image, and uses invariance under the root
vectors only. Its reconstructed proof is a lowest-term argument in coordinates with weight 0
on the Cartan and 1 on the root directions (`RingTheory/MvPolynomial/LowestWeight.lean`:
the component just below the lowest weight of `D p` is `∑ ℓ_α ∂_α p_k`, then Euler), replacing
the density of semisimple elements.
`KacMoody/HarishChandraIsomorphism.lean` proves **Harish-Chandra's theorem** in finite type:
`shiftedHarishChandraEquiv : Z(U(𝔤)) ≃ₐ[K] coreflectionInvariants`, the `ρ`-shifted HC map
(value at `μ` = Verma central character of `μ - ρ`) onto the polynomials on `𝔥*` fixed by all
simple coreflections, over every characteristic-zero field. Injectivity
(`harishChandra_injective`, `shiftedHarishChandra_injective`) uses the proved graded
commutator `UniversalEnvelopingAlgebra.toGr_commutator` (PBW symbols of central elements are
`ad`-invariant) and Chevalley injectivity for symbols; the image
(`exists_shiftedHarishChandra_eq`, `shiftedHarishChandra_range`) is a degree induction using
Chevalley extension of the top component (`exists_invariant_cartanRestriction_eq`), the
existing central lifts and HC invariance. Reconstructed arguments; Humphreys GSM 94 Thm. 1.10
is cited.
`KacMoody/HarishChandraLinkage.lean` proves **central-character separation** in finite type
(Humphreys GSM 94 Thm. 1.10(b)):
`VermaModule.centralCharacter_eq_iff : χ_Λ = χ_Λ' ↔ ∃ w ∈ W, w (Λ + ρ) = Λ' + ρ`, with the same
hypotheses as `shiftedHarishChandraEquiv`, and the linkage corollary
`VermaModule.exists_weyl_of_hom_ne_zero` (a nonzero `M(μ) → M(Λ)` forces `μ ∈ W·Λ`). It packages
the Weyl action on `Sym(𝔥)` as `SymmetricAlgebra.pullbackDual` (`(w·p)(λ) = p(w λ)`, via the
transpose `dualTranspose` on finite-dimensional `𝔥`), proves `mem_coreflectionInvariants_iff`
(coreflection invariance = invariance under the whole `weylGroup`), and proves orbit separation
by invariants for any finite group of linear automorphisms of `𝔥*` over an infinite field
(`SymmetricAlgebra.exists_invariant_separating`: the product over the group of one affine linear
form vanishing at one point and nowhere on the other orbit; the generic form exists because a
vector space over an infinite field is not a finite union of proper subspaces). Reconstructed.
`KacMoody/TranslationFacet.lean` proves **facet exclusion** for integral weights in finite type
(Humphreys GSM 94 Lemma 7.5):
`IrreducibleModule.weylDot_add_eq_weylDot` — if `λ + ρ`, `μ + ρ` are antidominant integral, every
simple wall of `λ + ρ` is a wall of `μ + ρ`, `ν = z (μ - λ)` is dominant, `ν'` is a weight of
`L(ν)` and `w·λ + ν' = x·μ`, then `w·λ + ν' = w·μ` (and `weightSpace_weylDot_sub_ne_bot`: this
weight occurs). Its root-datum core `Realization.apply_eq_of_add_eq_apply` is the norm argument
for the `W`-invariant form of `Symmetrization.ofDiagonal` (the positive definite `diag(d) A` of
`IsFiniteCartan`), with every comparison made in `ℤ`, so no order on `K` is needed.
`KacMoody/TranslationVerma.lean` proves **translation of Verma modules**
`translation_verma`: under the same hypotheses, for every `w ∈ W`, the `χ_μ`-block of
`M(w·λ) ⊗ L(ν)` is isomorphic to `M(w·μ)` (Humphreys GSM 94 Thm. 7.6, Verma part, integral case),
over an algebraically closed field of characteristic zero with finite-dimensional Cartan. The proof
combines the projected tensor-Verma filtration (`exists_centralTensorVermaFiltration`), linkage
(`VermaModule.centralCharacter_eq_iff`), facet exclusion and multiplicity one of the extremal weight
`w (μ - λ)`: exactly one step survives (`LieSubmodule.eq_bot_and_eq_last_of_single_step`).
`KacMoody/TranslationFunctor.lean` packages translation `T = pr_{χ₂}(pr_{χ₁}(−) ⊗ Z)` on
full-central blocks as a functor (`centralTranslation`, `centralTranslationMap`, `_id`, `_comp`),
proves it exact on short exact sequences with middle term in `𝒪` when `Z ∈ 𝒪`
(`centralTranslationMap_shortExact`, algebraically closed field) and restates the Verma part as
`T_λ^μ M(w·λ) ≅ M(w·μ)` (`translation_verma_equiv`).
`KacMoody/RestrictedDual.lean` builds the duality functor of `𝒪`: `restrictedDual P V`, the sum
of the weight spaces of the `σ`-twisted dual (so `V^∨ = ⨁ (V_μ)^*` for `V ∈ 𝒪`), with
functoriality (`restrictedDualMap`, `restrictedDualEquiv`) and, for a finite-dimensional weight
module with a nondegenerate symmetric contravariant form, `V^∨ ⊗ L ≅ (V ⊗ L)^∨`
(`restrictedDualTensorEquiv`). `KacMoody/TranslationDuality.lean` proves that `σ` fixes
`Z(U𝔤)` in finite type (`unop_envTranspose_center`, via `χ_Λ(σ z) = χ_Λ(z)` from the Shapovalov
form and Harish-Chandra injectivity), hence `(pr_χ M)^∨ ≅ pr_χ(M^∨)` for `M ∈ 𝒪`
(`restrictedDualCentralBlockEquiv`), that translation commutes with duality
(`restrictedDualCentralTranslationEquiv`: `(T M)^∨ ≅ T(M^∨)` for `T = pr_{χ₂}(pr_{χ₁}(−) ⊗ L(ν))`,
`ν` dominant integral), and the **dual-Verma part** `translation_dualVerma`:
`T_λ^μ M(w·λ)^∨ ≅ M(w·μ)^∨` (Humphreys GSM 94 Thm. 7.6, integral weights, finite type,
algebraically closed characteristic-zero field). `KacMoody/TranslationAdjunction.lean` proves
**adjointness** (Humphreys GSM 94 §7.2): `translationAdjunction` gives a `K`-linear
`Hom(pr_{χ₂}(pr_{χ₁} M ⊗ L), N) ≅ Hom(M, pr_{χ₁}(pr_{χ₂} N ⊗ L^*))` for `M ∈ 𝒪` in the block
`χ₁`, `N` in the block `χ₂` and finite-dimensional `L ∈ 𝒪` (`L^* = Module.Dual K L`), via the
Lie tensor–Hom adjunction (`tensorHomAdjunction`, `tensorDualEquivHom : N ⊗ L^* ≅ Hom_K(L, N)`)
and block restriction (`homCentralBlockSourceEquiv`, `homCentralBlockTargetEquiv`);
`translationAdjunction_irreducible` is the case `L = L(ν)`; `T_μ^λ` is stated with `L(ν)^*`.
`KacMoody/DualIrreducible.lean` proves `IrreducibleModule.exists_equiv_dual`: for `ν` dominant
integral, `L(ν)^* ≅ L(z(-ν))` with `z ∈ W` and `z(-ν)` dominant integral (i.e. `-w₀ν`; the
longest element itself is not used), via irreducibility of duals (`LieModule.isIrreducible_dual`),
Weyl's theorem, weights of duals (`weightSpaceOfMap_neg_ne_bot_of_dual`) and the norm inequality
for weights of `L(Λ)` with equality only on `WΛ` (`IrreducibleModule.exists_norm_eq_add`).
`KacMoody/TranslationSimple.lean` proves the **dichotomy for simple modules**
`translation_irreducible` (Humphreys GSM 94 Prop. 7.7): under the hypotheses of `translation_verma`,
`T_λ^μ L(w·λ)` is zero or isomorphic to `L(w·μ)`. Proof: `L(x)` is a quotient of `M(x)` and embeds
in `M(x)^∨` (`IrreducibleModule.toRestrictedDual`); `T` preserves surjections and injections
(`centralTranslationMap_surjective/_injective`), so `T L(w·λ)` is a quotient of `M(w·μ)` embedding
in `M(w·μ)^∨`; every map `M(y) → M(y)^{*σ}` is a scalar multiple of the Shapovalov map
(`VermaModule.eq_smul_toTwistedDual`), whose kernel is `M'(y)`
(`subsingleton_or_nonempty_equiv_irreducible`). `KacMoody/TranslationSameFacet.lean`
proves the **same-facet case**: if `λ + ρ`, `μ + ρ` have the same simple walls, then
`T_λ^μ L(w·λ) ≅ L(w·μ)` (`translation_irreducible_of_sameFacet`; nonvanishing by adjunction with
the Verma part for `λ, μ` exchanged), `T_μ^λ T_λ^μ M(w·λ) ≅ M(w·λ)`
(`translation_translation_verma_of_sameFacet`) and `T_μ^λ T_λ^μ L(w·λ) ≅ L(w·λ)`
(`translation_translation_irreducible_of_sameFacet`), with `T_μ^λ` built from `L(ν)^*`
(Humphreys GSM 94 §7.8, Thm. 7.9). **Upper-closure criterion** (Humphreys GSM 94 Thm. 7.9,
integral weights; upper closure as in §7.3: pairings with `β^∨` that vanish stay zero, positive
ones stay positive, negative ones become `≤ 0`): `KacMoody/UpperClosure.lean`
(`Realization.MemUpperClosure`, `memUpperClosure_weylDot_iff`, the minimality
`exists_apply_sub_eq_rootOf_of_upperClosureCondition` and the descent
`exists_upperClosureCondition`), `KacMoody/TranslationMultiplicity.lean` (exactness of
translation on multiplicities, `multiplicity_centralTranslation_eq_sum` along a local composition
series) and `KacMoody/TranslationUpperClosure.lean`: `translation_irreducible_of_memUpperClosure`
(`T_λ^μ L(w·λ) ≅ L(w·μ)` if `w·μ` lies in the upper closure of the facet of `w·λ`),
`translation_irreducible_of_not_memUpperClosure` (otherwise `T_λ^μ L(w·λ) = 0`),
`nonempty_equiv_translation_irreducible_iff`. The vanishing half replaces Humphreys' Verma
embedding `M(s_α w·λ) ↪ M(w·λ)` by a Kac–Kazhdan chain and a count in the Grothendieck group
(reconstructed). Non-integral weights: see the status section (`TranslationNonintegral.lean`,
`TranslationUpperClosureNonintegral.lean`). **Translation out of a facet closure** (Humphreys
GSM 94 Thm. 7.12, integral weights, finite type, algebraically closed characteristic-zero field;
`KacMoody/TranslationFacetClosure.lean`): for `λ + ρ`, `μ + ρ` antidominant and `ν` dominant in
`W(λ - μ)`, `exists_translation_verma_filtration` gives a filtration of `T_μ^λ M(w·μ)` whose
nonzero steps are the `M((w w')·λ)`, `w' ∈ W_μ°/W_λ°`, each once, and
`character_translation_verma` gives `ch T_μ^λ M(w·μ) = Σ ch M((w w')·λ)`; the facet-closure
hypothesis is not needed. The proof determines the surviving weights of `L(ν)` directly
(`IrreducibleModule.exists_weylDot_eq_of_add_eq_weylDot`, a norm argument minimizing over the
stabilizer of `μ + ρ`; `finrank_weightSpace_weylDot_sub_weylDot`: they have multiplicity one),
with additivity of weight multiplicities along filtrations
(`finrank_inf_weightSpaceOfMap_eq_sum`); reconstructed. The same holds for arbitrary antidominant
`λ, μ` and all `w ∈ W` (`KacMoody/TranslationFacetClosureNonintegral.lean`:
`exists_translation_verma_filtration_of_isAntidominant`,
`character_translation_verma_of_isAntidominant`; root-datum core
`exists_apply_eq_of_add_eq_apply_of_antidominant`, minimizing over the stabilizer of `μ + ρ` and
comparing on the cone of positive roots orthogonal to it). **Translation from a wall**
(Humphreys GSM 94 Thm. 7.14 (a), arbitrary weights; `KacMoody/TranslationWall.lean`):
`translation_verma_shortExact_of_isAntidominant` gives `0 → M(ws·λ) → T_μ^λ M(w·μ) → M(w·λ) → 0`
for `μ + ρ` on the single wall `H_α`, `⟨λ + ρ, α^∨⟩ ≠ 0` and `wα > 0`, every `w ∈ W`; the
ordering step of Prop. 3.7 (a) is `exists_verma_lieSubmodule_of_extension` (reconstructed: the
vector of weight `ws·λ` lifting the top step is primitive and splits it). With moreover
`w ∈ W_[λ]` and every positive root orthogonal to `λ + ρ` orthogonal to `μ + ρ`
(`KacMoody/TranslationWallHead.lean`): Thm. 7.14 (b) `exists_hom_translation_verma_ne_zero_iff`
(the simple quotients `L(x·λ)` of `T_μ^λ M(w·μ)` are exactly `L(w·λ)`) and the head and socle
parts of (c) (`exists_hom_translation_irreducible_ne_zero_iff`,
`exists_hom_irreducible_translation_ne_zero_iff`), by adjunction and Thm. 7.9
(`translation_irreducible_wall`). **Cor. 7.12** for arbitrary weights
(`KacMoody/TranslationComposite.lean`): `character_translation_translation`
(`ch T_λ^μ T_μ^λ M = |W_μ°/W_λ°| ch M` for `M` in the block of `μ`, stated for `T_λ^μ X`,
`X ≅ T_μ^λ M`), via the multiplicity formula for translation
(`multiplicity_centralTranslation_eq_finsetSum`, `multiplicity_centralTranslation_of_equiv_eq_sum`),
the Verma case and induction over the linkage class
(`multiplicity_translation_translation_irreducible`). On a single wall
(`KacMoody/TranslationWallMultiplicity.lean`): `stabilizerIndex_eq_two`, the character form of
7.14 (1) (`character_translation_translation_irreducible_wall`: `ch T_λ^μ T_μ^λ L(w·μ) =
2 ch L(w·μ)`), Thm. 7.14 (d) (`multiplicity_translation_irreducible_wall`:
`[T_μ^λ L(w·μ) : L(w·λ)] = 2`, from the multiplicity formula and Thm. 7.9, without the
semisimplicity of `T_λ^μ T_μ^λ L(w·μ)`) and the vanishing part of (f)
(`translation_irreducible_eq_zero_of_multiplicity_ne_zero`) and order part of (f)
(`weylDot_mul_reflectionOf_lt_of_multiplicity_ne_zero`, for all `x ∈ W`), and Thm. 7.14 (e)
(`KacMoody/TranslationWallFactor.lean`, `multiplicity_translation_irreducible_wall_reflection`:
`[T_μ^λ L(w·μ) : L(ws·λ)] = 1`, via the generic `IsCategoryO.multiplicity_eq_one_of_extension`).
**Wall-crossing** `Θ_s = T_μ^λ T_λ^μ` (§7.15, `KacMoody/TranslationWallCrossing.lean`, stated for
`T_μ^λ X`, `X ≅ T_λ^μ V`): `wallCrossing_verma_shortExact` (`0 → M(ws·λ) → Θ_s M(w·λ) → M(w·λ) → 0`
for `wα > 0`, §7.16 step (3)), `wallCrossing_irreducible_of_isPosRoot` (`Θ_s L(w·λ) ≅ T_μ^λ L(w·μ)`),
`wallCrossing_irreducible_of_not_isPosRoot` (`Θ_s L(w·λ) = 0` for `w ∈ W_[λ]`, `wα < 0`).
**Self-duality** (`KacMoody/TranslationSelfDual.lean`): `IrreducibleModule.equivRestrictedDual`
(`L(Λ) ≅ L(Λ)^∨` via the contravariant form, every `Λ`, Humphreys GSM 94 §3.2) and
`nonempty_equiv_restrictedDual_centralTranslation` (`T L(Λ) ≅ (T L(Λ))^∨` for every translation
functor `T = pr_{χ₂}(pr_{χ₁}(−) ⊗ L(ν))`), completing 7.14 (c).
**Theorem 7.14 (g)** (`KacMoody/TranslationWallExt.lean`): `nonempty_hom_ker_equiv_extOne_wall`
(`Ext¹_𝒪(L(w·λ), L(x·λ)) ≅ Hom(ker p, L(x·λ))` for a surjection `p : T_μ^λ L(w·μ) → L(w·λ)`, whose
kernel is the radical, `x ∈ W_[λ]`, `xs·λ < x·λ`), with `Ext¹` the `𝔥`-relative `Ext¹`
`LieModule.ExtOne` (`Algebra/Lie/RelativeExt.lean`: relative cocycles modulo coboundaries;
extension modules `ExtOne.Extension` and the splitting criterion `ExtOne.mk_eq_zero_iff`, so it
classifies the extensions in which `𝔥` acts semisimply, i.e. the extensions in `𝒪`
(`IsCategoryO.extension`); connecting map and exactness `SplitData.connecting_eq_zero_iff`,
`SplitData.exists_connecting_eq`, `SplitData.connectingEquiv`; equivariant sections for weight
modules `exists_splitData`), via naturality of the adjunction (`translationAdjunction_comp`) and
`Ext¹(T M, N) = 0` when `T' N = 0` (`extOne_eq_zero_of_subsingleton_centralTranslation`).
**Adjunction morphism and shuffling** (§7.15, `KacMoody/TranslationShuffling.lean`, generic
translation functors `T`, `T'` by `L`, `L^*`, stated for `X ≅ T M`): `translationUnit`
(`η_M : M → T' T M`, the adjoint of `id_{T M}`), its universal property
`translationAdjunction_eq_comp_translationUnit`, naturality `translationUnit_naturality` (from
naturality of the adjunction in the first variable, `translationAdjunction_comp_left`),
`not_injective_translationUnit` (`M ≠ 0`, `T M = 0`), the shuffling cokernel `shuffling` with
`shuffling_exact` (`M → Θ M → Sh M → 0`) and functoriality `shufflingMap`, `shufflingMap_id`,
`shufflingMap_comp`. The independence of `Θ_s` from `μ` (§10.8) is proved with Duflo's and
Kostant's theorems as hypotheses (`exists_bijOn_translationIdem_of_stabilizer`, status section).
**Theorem 7.8 as a natural isomorphism** (`KacMoody/TranslationEquivalence.lean`, arbitrary
weights): `bijective_translationUnit_of_sameFacet` — for `λ♮`, `μ♮` in the same facet, the
adjunction morphism `η_V : V → T' T V` (natural by `translationUnit_naturality`) is bijective for
every `V ∈ 𝒪` in the block of `μ`, `T = pr_{χ_λ}(pr_{χ_μ}(−) ⊗ L(ν))`, `T'` its adjoint (by
`L(ν)^*`); the other composite by exchanging `λ, μ`. Proof (reconstructed, not Humphreys' length
induction): the kernel of `η_V` is killed by `T` (naturality of the adjunction and exactness), and
`T` is faithful on the block since `ch T' T V = ch V` (`character_translation_translation_of_sameFacet`,
Cor. 7.12 with `stabilizerIndex_eq_one`); injectivity and equal characters give bijectivity
(`IsCategoryO.bijective_of_injective_of_character_eq`).
**Projectives in `𝒪`** (`KacMoody/Projective.lean`, Humphreys GSM 94 §3.8; finite type,
algebraically closed characteristic-zero field): `IsProjectiveO` (lifting along surjections of
modules in `𝒪`, in a fixed universe), closure under retracts; `IsDominant`
(`⟨λ + ρ, β^∨⟩ ∉ ℤ_{<0}`) and `IsDominant.eq_zero_of_apply_eq` (dominant weights are maximal in
their dot orbit); Prop. 3.8 (a) `VermaModule.isProjectiveO` (and `isProjectiveO_of_forall` for
weights maximal in their dot orbit; via central blocks and Harish-Chandra linkage); Prop. 3.8 (b)
`IsProjectiveO.tensorProduct` (`P ⊗ L`, `L` finite-dimensional; naturality
`tensorHomAdjunction_comp`); `exists_forall_add_nsmul_rho` (`λ + nρ` maximal in its dot orbit
for large `n`; reconstructed via `ρ - wρ ∈ Q₊ \ {0}` for `w ≠ 1`,
`eq_one_or_exists_sub_apply_eq_rootOf`) and `exists_isProjectiveO_surjective_verma`
(`M(λ + nρ) ⊗ L(nρ)^* ↠ M(λ)`, the first step of Thm. 3.8).
**Enough projectives** (`KacMoody/EnoughProjectives.lean`, Humphreys GSM 94 Thm. 3.8, projective
part): `exists_isProjectiveO_surjective` (every finitely generated `M` in `𝒪` is a quotient of a
finite direct sum of modules `M(λ + nρ) ⊗ L(nρ)^*`, which is finitely generated, in `𝒪` and
projective), via `IsProjectiveO.directSum`; reconstructed by induction on the dimension of the
weight spaces above a generating set instead of the length.
**Enough injectives** (`KacMoody/EnoughInjectives.lean`, Thm. 3.8, injective part):
`IsInjectiveO`, `surjective_restrictedDualMap` (duality is exact on injections),
`IsProjectiveO.isInjectiveO_restrictedDual` (`Q^∨` is injective for `Q` projective, via
`dualSwap`), `IsCategoryO.exists_strictMono_restrictedDual` (`V^∨` has finite length when `V`
does; annihilators are strictly antitone) and `exists_isInjectiveO_injective` (every finitely
generated `M` in `𝒪` embeds into the finitely generated injective `Q^∨`, `Q ↠ M^∨` from Thm. 3.8).
**Duality functor** (`KacMoody/DualityFunctor.lean`, Humphreys GSM 94 Thm. 3.2, any GCM,
characteristic zero): exactness (`exists_restrictedDualMap_eq`: a functional in `V^∨` vanishing on
`ker g` factors through `g`; `injective_restrictedDualMap`, `exact_restrictedDualMap`) and (a)
`restrictedDoubleDualEquiv` (`V ≅ V^∨∨` for `V ∈ 𝒪`, `v ↦ (φ ↦ φ(v))`, natural by
`restrictedDualMap_restrictedDualMap_comp`). Parts (b), (c) are `restrictedDualCentralBlockEquiv`,
`multiplicity_restrictedDual`, `IrreducibleModule.equivRestrictedDual`. (d)
(`KacMoody/DualityHom.lean`): `restrictedDualDirectSumEquiv` (`(⨁ᵢ Mᵢ)^∨ ≅ ⨁ᵢ Mᵢ^∨`, finite sums) and
`IsCategoryO.indecomposable_restrictedDual`, via `restrictedDualHomEquiv` (`Hom(V, W) ≅ Hom(W^∨, V^∨)`
on `𝒪`); (e) (`KacMoody/DualityExt.lean`): `bijective_extOneRestrictedDual`,
`extOneRestrictedDualEquiv` (`Ext_𝒪(M, N) ≅ Ext_𝒪(N^∨, M^∨)` for `M, N ∈ 𝒪`, induced by the dual
cocycle `x ↦ (α ↦ α ∘ c(σ x))`; dualizing twice is transport along `V ≅ V^∨∨`) and
`nonempty_extOne_irreducibleModule_equiv` (`Ext_𝒪(L(λ), L(μ)) ≅ Ext_𝒪(L(μ), L(λ))`), with the
functoriality `LieModule.ExtOne.mapComap`.
**Theorem 3.3** (`KacMoody/DualVermaSocle.lean`, any GCM, characteristic zero): (a) is
`IrreducibleModule.equivRestrictedDual`; (b) `IrreducibleModule.range_toRestrictedDual_le` (every
nonzero submodule of `M(λ)^∨` contains the image of `L(λ)`, so it is the unique simple submodule),
`multiplicity_restrictedDual_verma_self`, `mem_cone_of_multiplicity_restrictedDual_verma_ne_zero`;
(c) `finrank_hom_verma_restrictedDual_verma` (`dim Hom(M(μ), M(λ)^∨) = δ_{λμ}`),
`range_hom_verma_restrictedDual_verma`; (d) `extOne_verma_restrictedDual_verma_eq_zero`
(`Ext_𝒪(M(μ), M(λ)^∨) = 0`, via `extOne_verma_eq_zero_of_mem_cone` and Thm. 3.2 (e)). The socle
statement (b) is deduced from (c) instead of by dualizing `0 → N(λ) → M(λ) → L(λ) → 0`.
**Contravariant forms** (`KacMoody/ContravariantForm.lean`, Humphreys GSM 94 §3.14–3.15, any GCM,
characteristic zero): `IsContravariantForm` (symmetric, `B(x u, w) = B(u, σ(x) w)`;
`apply_rep_left` for `U(𝔤)`); Prop. 3.14 (a) `apply_eq_zero_of_ne`, (b) `eq_of_apply_eq`,
`apply_hwv_ne_zero` (on quotients of `M(λ)`), (c) `IsContravariantForm.tmul` and
`LinearMap.BilinForm.Nondegenerate.tmul` (over a field, no finiteness), (d) `orthogonal`, (e)
`apply_eq_zero_of_centralBlock` (finite type, any module); Thm. 3.15
`exists_isContravariantForm_of_surjective` (radical `φ(N(λ))`, from the Shapovalov form instead
of the universal form on `U(𝔤)`) and `nondegenerate_iff_nonempty_equiv` (nondegenerate iff
`V ≅ L(λ)`).
**Simple submodules of Verma modules** (Humphreys GSM 94 §4.1): Lemma 4.1
(`LieLean/RingTheory/Noetherian/Uniform.lean`: `Submodule.inf_span_singleton_ne_bot`, `R x` meets
every nonzero left ideal of a left noetherian ring for `x` right regular, and
`Submodule.inf_ne_bot_of_noZeroDivisors`); Prop. 4.1 (`KacMoody/VermaSocle.lean`, finite type,
characteristic zero): `VermaModule.existsUnique_isAtom` (`M(λ)` has a unique simple submodule) and
`VermaModule.exists_isAtom_le` (it lies in every nonzero submodule), from finite length and
`VermaModule.inf_ne_bot_of_finite_type` (the Ore condition for `U(𝔫⁻)`, not Lemma 4.1, since
noetherianity of `U(𝔫⁻)` is not formalized).
**Theorem 4.2 (c)** (`KacMoody/VermaSocle.lean`, any GCM): `VermaModule.exists_nonempty_equiv_of_isAtom`
(a simple submodule of `M(λ)` is a Verma module); (a) is `VermaModule.injective_of_ne_zero` and (b)
the finite-type bound `VermaModule.finrank_hom_le_one_of_finite_type` (algebraically closed `K`).
**Proposition 4.3** (`KacMoody/VermaHomSingularReduction.lean`, any GCM): for `λ + ρ` dominant
integral, `VermaModule.exists_injective_weylDot_of_dotDominant` (`M(w·λ) ↪ M(λ)` for all `w ∈ W`,
along a reduced expression), `VermaModule.weylDot_mem_cone_of_dotDominant` (`w·λ ≤ λ`) and
`VermaModule.multiplicity_weylDot_ne_zero_of_dotDominant` (`[M(λ) : L(w·λ)] ≠ 0`).
**Theorem 4.6** (`KacMoody/VermaEmbedding.lean`; finite type, finite-dimensional Cartan,
characteristic zero): `VermaModule.exists_injective_reflectionOf` (`M(λ - nβ) ↪ M(λ)` for a positive
root `β` and any weight `λ` with `⟨λ + ρ, β^∨⟩ = n ∈ ℕ`). The integral regular case
(`exists_injective_reflectionOf_of_regular`) comes from `exists_injective_of_bruhatLE`
(reconstructed); the general case is the density argument of §4.7: the Verma action depends
affinely on `λ` (`exists_affine_lie`), embeddings correspond to non-injectivity of `primMap`, and
`LinearMap.not_injective_add_sum_smul_of_forall_int` (`LinearAlgebra/LinearMap/IntegralPoints.lean`,
Combinatorial Nullstellensatz) replaces the Zariski topology.
**Simplicity criterion** (`KacMoody/VermaSimple.lean`, Humphreys GSM 94 Thm. 4.4, Thm. 4.8;
finite type, algebraically closed characteristic-zero field):
`VermaModule.maxSubmodule_eq_bot_iff_isAntidominant` (`M(λ)` is simple iff `λ` is antidominant);
the converse direction uses the Kac–Kazhdan criterion instead of Verma embeddings for nonsimple
roots (reconstructed).
**Corollary 4.8** (`KacMoody/ProjectiveSocle.lean`, same hypotheses):
`ProjectiveCover.nonempty_equiv_irreducibleModule_of_isAtom` (for `λ` antidominant and
`w ∈ W_[λ]`, every simple submodule of `P(w·λ)` is `≅ L(λ)`, i.e. the socle of `P(w·λ)` is a
direct sum of copies of `L(λ)`), via `IsStdFiltered.exists_injective_of_isAtom` (a simple
submodule embeds into a factor of a standard filtration); that the factors lie in the
`W_[λ]`-linkage class comes from BGG reciprocity and the Kac–Kazhdan criterion.
**BGG theorem** (`KacMoody/StrongLinkage.lean`, Humphreys GSM 94 Thm. 5.1, Cor. 5.2; finite
type, finite-dimensional Cartan, characteristic zero, algebraically closed for (b)): strong
linkage `IsStronglyLinked` (chains `λ → λ - nβ`, `⟨λ + ρ, β^∨⟩ = n ∈ ℕ`, `β > 0`), (a)
`VermaModule.exists_injective_of_isStronglyLinked` (`M(μ) ↪ M(λ)` if `μ ↑ λ`), (b)
`VermaModule.isStronglyLinked_of_multiplicity_ne_zero` (`[M(λ) : L(μ)] ≠ 0` implies `μ ↑ λ`;
via the Kac–Kazhdan criterion instead of Jantzen's sum formula, reconstructed) and Cor. 5.2
`VermaModule.multiplicity_weylDot_ne_zero_iff_bruhatLE` (for `λ` antidominant, integral and
regular, `[M(w·λ) : L(w'·λ)] ≠ 0` iff `w' ≤ w` in the Bruhat order; reduction to the dominant
weight `w₀·λ` and order reversal by `w₀`).
**Extensions of Verma modules** (`KacMoody/ExtVerma.lean`, Humphreys GSM 94 Thm. 6.5; same
hypotheses): (a) `VermaModule.isStronglyLinked_of_extOne_ne_zero` (`Ext¹_𝒪(M(μ), M(λ)) ≠ 0`
implies `μ ↑ λ`, `μ ≠ λ`), (b) `VermaModule.bruhatLT_of_extOne_ne_zero` (for `λ` dominant
integral, `Ext¹_𝒪(M(w'·λ), M(w·λ)) ≠ 0` implies `w < w'`, so `ℓ(w) < ℓ(w')`); `Ext¹_𝒪` is
`LieModule.ExtOne`. Via projectivity of `P(μ)` and an induction along its standard filtration
(`IsStdFiltered.exists_section_or_eq_zero`, reconstructed).
**Translation of standard filtrations** (`KacMoody/TranslationStdFiltration.lean`, Humphreys
GSM 94 Cor. 7.6; hypotheses of Thm. 7.6, arbitrary antidominant `λ, μ`):
`exists_isStdFiltered_translation_of_isAntidominant` (if `X ∈ 𝒪` lies in the block of `χ_λ` and
has a standard filtration, so does `T_λ^μ X`), by induction along the filtration with exactness
of translation (`IsStdFiltered.exists_isStdFiltered_centralTranslation`,
`nonempty_equiv_map_centralTranslation`) and Thm. 7.6 for the factors, which lie in `W·λ` by
Harish-Chandra (`IsStdFiltered.centralCharacter_eq`).
**Finite length** (`KacMoody/FiniteLength.lean`, Humphreys GSM 94 Thm. 1.11; finite type,
algebraically closed characteristic-zero field): `VermaModule.exists_strictMono_lieSubmodule`
(Humphreys' measure `dim(N ∩ ⊕_w M(λ)_{w·λ})`, via central characters on subquotients and
`VermaModule.centralCharacter_eq_iff`), `IsCategoryO.exists_strictMono_lieSubmodule`,
`wellFoundedLT_lieSubmodule`, `wellFoundedGT_lieSubmodule` (finitely generated modules in `𝒪`
have finite length; artinian and noetherian) and `IsCategoryO.finiteDimensional_hom`
(`dim Hom(M, N) < ∞`). The reduction to Verma modules uses the cover of Thm. 3.8 and standard
filtrations instead of Cor. 1.2, gluing measures in the modular lattice of submodules
(reconstructed).
**Standard filtrations** (`KacMoody/StandardFiltration.lean`, Humphreys GSM 94 §3.6–3.7):
`IsStdFiltered P N s` (`N` has a Verma flag with highest weights `s`), `isStdFiltered_of_fin`,
`exists_isStdFiltered_tensorVerma` (Thm. 3.6 for `M(Λ) ⊗ Z`); the coinvariant form of Thm. 3.7,
`IsStdFiltered.count_eq_coinvDim` (the multiplicity of `M(μ)` is `dim (N / 𝔫₋N)_μ`, so it is
independent of the filtration), via `VermaModule.coinvDim_top` and `coinvDim_step`, whose key
input is a `U(𝔫₋)`-linear section of each Verma step (`exists_section`, `negSpan_inf_le`;
reconstructed, replacing `Ext¹(M(μ), M(λ)^∨) = 0`).
**Summands** (`KacMoody/StandardFiltrationSummand.lean`, Humphreys GSM 94 Prop. 3.7):
`IsStdFiltered.map_of_injOn` (transport along morphisms injective on the filtered submodule),
`IsStdFiltered.comap_mk` (extensions), `IsStdFiltered.exists_mem_cone`,
`IsStdFiltered.verma_of_maximal` (Prop. 3.7 (a): a primitive vector of maximal weight `λ`
generates a copy of `M(λ)` with quotient filtered by `s - {λ}`), `exists_isStdFiltered_range`
and `exists_isStdFiltered_range_add` (Prop. 3.7 (b) for `p(X)`, `p² = p`, with `s = t + t'`).
**Projective covers** (`KacMoody/ProjectiveCover.lean`, Humphreys GSM 94 §3.9; finite type,
algebraically closed characteristic-zero field): `ProjectiveCover P hA λ` (`P(λ)`), the summand of
`M(λ + nρ) ⊗ L(nρ)^*` cut out by an idempotent `e` with `π ∘ e ≠ 0` minimal for `dim (e ∘ End)`
(`projectiveCoverIdem`); `ProjectiveCover.isProjectiveO`, `ProjectiveCover.surjective_π` and
`ProjectiveCover.eq_top_of_not_le_ker` (no proper submodule maps onto `L(λ)`), via Fitting's
trichotomy `exists_fitting` and `eq_top_of_minimal` (reconstructed; Humphreys cites general
results on artinian categories).
**Theorem 3.9** (`KacMoody/ProjectiveCoverHom.lean`; generic for `IsProjectiveCover P V π`):
(c) `ProjectiveCover.finrank_hom_eq_multiplicity` (`dim Hom(P(λ), M) = [M : L(λ)]` for `M ∈ 𝒪`, by
exactness of `Hom(P(λ), −)` along a local composition series, `IsProjectiveCover.finrank_hom_eq_add`),
`ProjectiveCover.finrank_hom_irreducible` (`dim Hom(P(λ), L(μ)) = δ_{λμ}`), (a)
`ProjectiveCover.nonempty_equiv_of_indecomposable` (an indecomposable projective in `𝒪` mapping onto
`L(λ)` is `≅ P(λ)`; the surjection onto a simple module is a hypothesis since `𝒪` here is Kac's
category, without finite generation), `IsProjectiveCover.exists_retract`.
**Theorem 3.9 (a), (b)** (`KacMoody/ProjectiveDecomposition.lean`):
`IsCategoryO.exists_surjective_irreducibleModule` (a nonzero finitely generated module in `𝒪` maps
onto some `L(μ)`, via a maximal submodule from Thm. 1.11), (a)
`ProjectiveCover.exists_nonempty_equiv_of_indecomposable` (every finitely generated indecomposable
projective in `𝒪` is `≅ P(λ)` for some `λ`, without the surjection hypothesis) and (b)
`ProjectiveCover.card_filter_nonempty_equiv_eq_finrank_hom` (in `V ≅ ⊕ⱼ Qⱼ` with `V` finitely
generated projective in `𝒪` and `Qⱼ` indecomposable, `#{j | Qⱼ ≅ P(λ)} = dim Hom(V, L(λ))`), via
`DirectSum.lieModuleHomEquiv`.
**Theorem 3.10, all projectives** (`KacMoody/ProjectiveStdFiltration.lean`):
`IsProjectiveO.exists_isStdFiltered` (every finitely generated projective in `𝒪` has a standard
filtration: a direct summand of the cover of Thm. 3.8, via `IsStdFiltered.directSum` and
Prop. 3.7 (b)).
**Corollary 3.10** (`KacMoody/ProjectiveCharacter.lean`):
`IsProjectiveO.nonempty_equiv_of_character_eq` (finitely generated projectives in `𝒪` with the same
character are isomorphic), via `IsFGProjectiveO.nonempty_equiv_of_finrank_hom_eq` (equal
`dim Hom(−, L(λ))` for all `λ` implies isomorphic), `IsFGProjectiveO.exists_multiset` (the summand
counts `dim Hom(V, L(λ))` and the Verma multiplicities `Σ_λ dim Hom(V, L(λ)) (P(λ) : M(μ))`),
`IsStdFiltered.finrank_inf_weightSpaceOfMap` and the unitriangularity lemma
`Multiset.eq_of_forall_sum_map_eq`. Reconstructed: `P(λ)` is split off one summand at a time
(`LieModuleHom.equivOfRetract`, `LieModuleHom.homRetractEquiv`) instead of using a full
decomposition into indecomposables.
**Dual Verma modules and Thm. 3.7** (`KacMoody/DualVerma.lean`): `isCategoryO_restrictedDual`,
`multiplicity_restrictedDual` (`V^∨ ∈ 𝒪` with `[V^∨ : L(ν)] = [V : L(ν)]`, Humphreys §3.2),
`finrank_primitiveVectors_restrictedDual` (`dim Hom(M(μ), V^∨) = dim (V/𝔫₋V)_μ`), the swap
`dualSwap : Hom(V, W^∨) ↪ Hom(W, V^∨)`, `finrank_hom_restrictedDual_verma`
(`dim Hom(V, M(μ)^∨) = dim (V/𝔫₋V)_μ`) and **Thm. 3.7** `IsStdFiltered.count_eq_finrank_hom`
(`(V : M(μ)) = dim Hom(V, M(μ)^∨)`; reconstructed via coinvariants instead of `Ext¹` vanishing).
**Theorems 3.10, 3.11** (`KacMoody/BGGReciprocity.lean`): `ProjectiveCover.exists_isStdFiltered`
(`P(λ)` has a standard filtration with `M(λ)` once and all factors `M(μ)` with `λ ∈ μ - Q₊`) and
**BGG reciprocity** `ProjectiveCover.count_eq_multiplicity` (`(P(λ) : M(μ)) = [M(μ) : L(λ)]` in every
standard filtration; generic form `IsProjectiveCover.count_eq_multiplicity`).
**Proposition 7.13** (`KacMoody/TranslationProjective.lean`, arbitrary antidominant `λ, μ` with
`μ♮` in the closure of the facet of `λ♮`): `nonempty_equiv_projectiveCover_translation_verma`
(`T_μ^λ M(w·μ) ≅ P(x·λ)` for `w ∈ W_[λ]` with `w·μ` maximal in its dot orbit, `x` the unique
element with `x·μ = w·μ` and `x·μ` in the upper closure of the facet of `x·λ`), via the recognition
criterion `nonempty_equiv_projectiveCover_of_hom` (projective, standard filtration, one simple
quotient occurring once), `isProjectiveO_centralBlock` and
`exists_isStdFiltered_translation_verma`; the Hom spaces to simple modules are computed by
adjunction, Thm. 3.9 (c) and Thm. 7.9 (reconstructed; Humphreys uses Verma's theorem and BGG
reciprocity). The form `x = w_λ w_μ°` (`KacMoody/TranslationProjectiveLongest.lean`):
`nonempty_equiv_projectiveCover_translation_verma_longest` (`T_μ^λ M(w_λ·μ) ≅ P(w_λ w_μ°·λ)`), with
`w_λ`, `w_μ°` given by their defining properties (`IsLongestIntegral`: `w_λ ∈ W_[λ]` sends the
positive roots integral for `λ` to negative roots; `IsLongestStabilizer`: `w_μ°` fixes `μ + ρ` and
sends the positive roots orthogonal to `μ + ρ` to negative roots) instead of length functions, and
their existence for regular `λ` (`exists_isLongestIntegral`, `exists_isLongestStabilizer`); the
second assertion of 7.13 is Thm. 7.12 for `w = w_λ`.
**Theorem 7.11** (`KacMoody/TranslationProjectiveCover.lean`, same hypotheses on `λ, μ`):
`nonempty_equiv_projectiveCover_translation_projectiveCover` (`T_μ^λ P(w·μ) ≅ P(w·λ)` for
`w ∈ W_[λ]` with `w·μ` in the upper closure of the facet of `w·λ`), via
`ProjectiveCover.isFGProjectiveO` (`P(λ)` is cyclic, `ProjectiveCover.centralBlock_eq_top`: it lies
in the block of `χ_λ`), `exists_finset_lieSpan_centralTranslation_eq_top` and
`IsFGProjectiveO.nonempty_equiv_of_finrank_hom_eq`; the uniqueness of `w·λ` uses the root-lattice
comparison of Thm. 7.9 instead of Prop. 7.3.
**Self-dual projectives** (`KacMoody/SelfDualProjective.lean`, Humphreys GSM 94 Thm. 4.10, Thm. 7.16):
`VermaModule.maxSubmodule_eq_bot_of_isAntidominant` (antidominant Verma modules are simple, one
direction of Thm. 4.8); for antidominant `λ` and a weight `μ` with `λ - μ` integral and `μ + ρ`
orthogonal to every root integral for `λ`: `nonempty_equiv_projectiveCover_of_singular`
(`P(λ) ≅ T_μ^λ M(μ)`), Thm. 7.16 (a) `nonempty_equiv_restrictedDual_projectiveCover_of_singular`
(`P(λ) ≅ P(λ)^∨`); Thm. 4.10 for integral `λ` (`μ = -ρ`):
`exists_nonempty_equiv_projectiveCover_of_integral`,
`nonempty_equiv_restrictedDual_projectiveCover_of_integral`. Reconstructed via Prop. 7.13 and
adjunction. Such a `μ` need not exist for non-integral `λ` (the coroots of the integral roots can
span a non-saturated sublattice, e.g. type `A₁ × A₁` inside `B₂`).
**Thm. 7.16 (b) for all antidominant `λ`** (`KacMoody/VermaAntidominantMultiplicity.lean`):
`multiplicity_verma_weylDot_of_isAntidominant` (`[M(w·λ) : L(λ)] = 1` for `w ∈ W_[λ]`),
`count_projectiveCover_of_isAntidominant` (`(P(λ) : M(w·λ)) = 1` in every standard filtration),
`multiplicity_verma_le_one_of_isAntidominant` (`[M(ξ) : L(λ)] ≤ 1` for every `ξ`) and the
integral case `multiplicity_verma_weylDot_of_integral` (Thm. 4.10). Reconstructed: every map
`P(λ) → M(ξ)` kills the kernel of `P(λ) ↠ L(λ)` because `M(ξ)` is torsion-free over the Ore
domain `U(𝔫⁻)` (`KacMoody/VermaTorsionFree.lean`, `VermaModule.eq_zero_or_ker_le`) and
`L(λ) = M(λ)`, so `dim Hom(P(λ), M(ξ)) ≤ dim Hom(M(λ), M(ξ)) ≤ 1`; the socle of `M(w·λ)` gives
`≥ 1`.
**Thm. 7.16 (a) for all antidominant `λ`** (`KacMoody/SelfDualProjectiveWallCrossing.lean`):
`nonempty_equiv_restrictedDual_projectiveCover_of_isAntidominant` (`P(λ) ≅ P(λ)^∨`, finite type,
algebraically closed characteristic-zero field). Reconstructed: for regular `λ` deep in its
antidominant chamber, Irving's argument runs with wall-crossing functors for the simple
reflections of `W_[λ]` (`exists_adjunction_mono_weylDot`: an iterated wall-crossing `F ⊣ G` with
`M(w_λ·λ) ↪ G M(λ)`; `nonempty_equiv_restrictedDual_projectiveCover_of_walls`,
`exists_nonempty_equiv_restrictedDual_projectiveCover_of_deep`), through the criterion
`ProjectiveCover.nonempty_equiv_restrictedDual_of_selfDual` (`P(λ)` is a self-dual summand of a
self-dual projective mapping onto `L(λ)`, `KacMoody/SelfDualProjectiveCriterion.lean`); a general
antidominant `λ` is reached by translating `P(λ - Dρ)` to `λ`
(`nonempty_equiv_restrictedDual_projectiveCover_of_translation`, with Thm. 7.9 for `w = 1`).
**`Ext¹` from projective presentations** (`KacMoody/ExtProjective.lean`): `extOne_eq_zero_of_isProjectiveO`
(`Ext¹(P, N) = 0` for `P` projective in `𝒪`), `extOneEquivQuotient` and
`nonempty_extOne_equiv_quotient_ker` (`Ext¹(C, N) ≅ Hom(A, N) / {g ∘ i}` for `0 → A → B → C → 0`
with `B` projective in `𝒪`), so the relative `ExtOne` agrees with the `Ext¹` of projective
resolutions in `𝒪`. The comparison of its vector-space structure with the Baer sum is not formalized.
**Proposition 3.13** (`KacMoody/ProjectiveGeneratorO.lean`; finite type, algebraically closed
characteristic-zero field): `IsProjectiveGeneratorO P Q χ` (`Q` finitely generated projective in
`𝒪`, in the block `χ`, mapping nonzero to every `L(μ)` with `χ_μ = χ`); every finitely generated
`M` in `𝒪_χ` is a quotient of some `Qⁿ` (`IsProjectiveGeneratorO.exists_surjective`);
`Hom(Q, −)` is fully faithful on `𝒪_χ` (`IsProjectiveGeneratorO.homMap_bijective`,
`homMapEquiv`: `Hom(M, N) ≃ Hom_E(Hom(Q, M), Hom(Q, N))` for `M` in `𝒪_χ`, any `N`) and
essentially surjective onto finite-dimensional right `E`-modules, `E = End(Q)`
(`IsProjectiveGeneratorO.exists_linearEquiv_homMap`); `⊕_{w ∈ W} P(w·λ)` is a projective
generator of the block of `χ_λ` (`isProjectiveGeneratorO_weylDot`, generally
`isProjectiveGeneratorO_directSum`). Humphreys cites Bass's Morita theorem; it is replaced by a
direct argument through finite presentations by copies of `Q`
(`Algebra/Lie/ProjectiveGenerator.lean`: the ring `End_L(Q)`, `Hom(Q, M)` as a right
`End(Q)`-module, `LieModuleHom.homMap_bijective`, `LieModuleHom.nonempty_linearEquiv_homMap`,
for Lie modules over any commutative ring). The statement is unbundled: the library has no
bundled category `𝒪_χ`.
**Proposition 3.1** (`KacMoody/ExtHighestWeight.lean`, any GCM, characteristic zero): (a)
`extOne_verma_eq_zero` (`Ext¹(M(λ), M) = 0` for `M` a quotient of `M(μ)` with `λ ≮ μ`), (b)
`extOne_verma_irreducibleModule_eq_zero` (`Ext¹(M(λ), L(μ)) = 0` for `μ ≤ λ`), (c)
`nonempty_hom_maxSubmodule_equiv_extOne` (`Hom(N(λ), L(μ)) ≅ Ext¹(L(λ), L(μ))` for `μ < λ`) and (d)
`extOne_irreducibleModule_self_eq_zero` (`Ext¹(L(λ), L(λ)) = 0`).
**Remark 3.9 (∗)** (`KacMoody/DominantVermaTensor.lean`; finite type, algebraically closed
characteristic-zero field): `finrank_hom_tensor_verma_of_isDominant`
(`dim Hom(M(λ) ⊗ L, M(μ)) = dim L_{μ-λ}` for `λ` dominant, `L` finite-dimensional), via
`VermaModule.multiplicity_of_isDominant` (`[M(ξ) : L(λ)] = δ_{ξλ}`), the standard filtration of
`M(μ) ⊗ L^*` and `dim (L^*)_κ = dim L_{-κ}` (`finrank_weightSpaceOfMap_dual`). Towards
Thm. 10.2: `weightSpace_irreducibleModule_eq_bot_of_kacKazhdanStep` (under condition (c), no
Kac–Kazhdan step `μ → λ'` makes `λ' - λ` a weight of `L(ν)`; a norm argument replacing the
strong linkage principle, reconstructed). **Theorem 10.2** (same file and hypotheses):
`tfae_projectiveCover_tensor_verma` (for `λ` dominant, `μ - λ` integral: `P(μ)` is a summand of
some `M(λ) ⊗ L` iff `Hom(M(λ) ⊗ L, L(μ)) ≠ 0` for some `L` iff `⟨μ + ρ, α^∨⟩ ≤ 0` whenever
`α > 0`, `⟨λ + ρ, α^∨⟩ = 0`), with (b) ⇒ (c) `hom_tensor_verma_irreducibleModule_eq_zero` (via
Thm. 4.6) and (c) ⇒ (b) with multiplicity one
`finrank_hom_tensor_verma_irreducibleModule_eq_one` (`dim Hom(M(λ) ⊗ L(ν), L(μ)) = 1`, `ν`
dominant in `W(μ - λ)`; Kac–Kazhdan steps and the norm estimate instead of Thm. 5.1,
reconstructed).
Towards §10.7 (`KacMoody/DominantVermaTensorHom.lean`):
`finrank_hom_tensor_verma_tensor_of_isDominant` (`dim Hom(M(λ) ⊗ L, M(μ) ⊗ L') =
dim (L ⊗ L'^*)_{μ-λ}` for `λ` dominant), with `LieModuleEquiv.tensorAssoc`.
**Proposition 10.1** (`KacMoody/ExactFunctorO.lean`): an exact functor `F` on `𝒪` enters only
through the class of modules it kills, `IsSerreClassO` (zero modules, isomorphisms, and
`F M = 0 ⇔ F N = 0 ∧ F (M/N) = 0` for `N ⊆ M ∈ 𝒪`); translation functors
`pr_{χ₂}(pr_{χ₁}(−) ⊗ Z)`, `Z ∈ 𝒪`, give such classes (`isSerreClassO_centralTranslation`).
(a) `IsSerreClassO.of_forall_multiplicity` (`F` kills a finitely generated `M` if it kills each
composition factor), (b) `IsSerreClassO.irreducibleModule_of_multiplicity_ne_zero` (`F M = 0`
kills every composition factor), (c) `IsSerreClassO.of_verma_of_isDominant` (`F M(λ) = 0` for
`λ` dominant kills every finitely generated `M` whose composition factors are `L(w·λ)`,
`w ∈ W_[λ]`, the block of `λ` by Thm. 4.9); finite type, finite-dimensional Cartan,
algebraically closed characteristic-zero field for (a), (c). The input to (c) is the Example of
§5.1, `VermaModule.exists_injective_weylDot_of_isDominant` (`M(w·λ) ↪ M(λ)` for `λ` dominant,
`w ∈ W_[λ]`, via Thm. 4.6 and the dominant form of Prop. 3.5,
`IsDominant.exists_sub_weylDot_eq_rootOf`). (a) inducts on quotients instead of length.
The translation-on-Verma target is Humphreys GSM 94 Thm. 7.6 (`λ, μ` antidominant, `μ` in the
closure of the facet of `λ`), here in the integral case. Casimir eigenvalues are not identified with
finer linkage classes. Kac–Kazhdan and Jantzen (`KacMoody/KacKazhdan/*.lean`,
`KacMoody/Jantzen*.lean`; `[IsAlgClosed K]` as in [KK], who work over `ℂ`): determinant formula
`VermaModule.shapovalovDet_eq` ([KK]; [Kum] Thm. 2.3.4:
`D_β(λ) = c ∏_{α>0} ∏_{n≥1} ((λ+ρ|α) - n(α|α)/2)^{mult α · P(β-nα)}`; also
`exists_shapovalovDet_eq_prod_kkPairs/_kkIdx`), criterion `maxSubmodule_inf_weightSpace_ne_bot_iff`,
`kostantPartition_ne_zero_iff`; Jantzen filtration `jantzen` (`jantzen_one : M^1 = M'`), order
formula `sum_finrank_jantzen_inf_weightSpace`, sum formula
`finsum_finrank_jantzen_inf_weightSpace_eq_sum_verma` (for a transversal direction `δ`).
Proof reconstructed (Jantzen filtration + leading terms, as in [KK]; cf. the proof of
[Kum] Thm. 2.3.4); generic polynomial factorization lemmas in
`KacKazhdan/{Hyperplane,Factorization}.lean`. **Kac–Kazhdan criterion** ([KK]; [Kum] Cor. 2.3.6)
(`KacKazhdan/Multiplicity.lean`): `VermaModule.multiplicity_ne_zero_iff_reflTransGen`
(`[M(λ):L(μ)] ≠ 0` iff a chain of KK steps `λ → λ - nα`, `2(λ+ρ|α) = n(α|α)`, real or imaginary
α), Jantzen sum formula for multiplicities `finsum_multiplicity_jantzen`, irreducibility
criterion `maxSubmodule_eq_bot_iff_kacKazhdan`, generic simplicity. BGG (`KacMoody/BGG*.lean`,
`GroupTheory/Coxeter/Squares.lean`): Verma's theorem `VermaModule.exists_injective_of_bruhatLE`
(`M(w'·Λ) ↪ M(w·Λ)` for `w ≤ w'`), `finrank_hom_weylDot_le_one` (`dim Hom ≤ 1` on the orbit
`W·Λ`, any GCM, via sl₂-projectivity rather than the Ore condition), squares lemma
`bruhatSign_square`, the BGG complex `bggDiff` with `bggDiff_comp_bggDiff` (`d² = 0`),
exactness of `C₁ → C₀ → L(Λ) → 0` (`ker_bggAugmentation`), Euler characteristic
`hsum_vermaAltFamily`, and Kostant's weight multiplicity formula ([HumO] Cor. 2.4,
`IrreducibleModule.finrank_weightSpace_eq_finsum_kostantPartition`:
`dim L(Λ)_μ = ∑_{w ∈ W} (-1)^{ℓ(w)} K(w·Λ - μ)`, symmetrizable GCM), and Weyl's dimension
formula ([HumO] Thm. 2.5, `KacMoody/DimensionFormula.lean`,
`IrreducibleModule.finrank_eq_prod_div`: `dim L(Λ) = ∏_{α ∈ Δ₊} (Λ + ρ | α) / (ρ | α)` for `A` of
finite type, by Humphreys' formal differentiation `AddMonoidAlgebra.augDeriv` on `ℤ[𝔥*]`). `BGG/Minimality.lean` identifies the actual degree-zero nilradical
homology with coinvariants (`BGGMinimality.homologyZeroEquivCoinvariants`), proves
`H₀(𝔫₋, M(μ)) ≃ K` for every highest weight (`BGGMinimality.VermaModule.homologyZeroEquiv`),
and proves that the actual BGG differential induces zero on degree-zero nilradical homology
(`BGGMinimality.homologyZeroMap_bggDiff_eq_zero`). These are supporting results, not exactness
in positive degrees. `BGG/Nakayama.lean` proves bounded-weight Nakayama in characteristic zero:
for a Cartan-diagonalizable module supported in finitely many cones `Λ - Q₊`, vanishing coinvariants
implies the module is zero, without finite-dimensional weight-space assumptions. The category-𝒪
corollary `BGGMinimality.surjective_of_coinvariantsMap` upgrades surjectivity of the actual
coinvariant map to surjectivity of a genuine module map with category-𝒪 target.
`BGG/VermaHomology.lean` upgrades PBW to an actual `𝔫₋`-module equivalence with the
left-regular enveloping module (action `x • u = ι(x)u`, not the adjoint action), and transports
concrete CE homology in every degree. `BGG/VermaAcyclicity.lean` now proves positive-degree
Verma acyclicity (`VermaModule.subsingleton_homology_of_pos`) using the regular CE theorem
below. No dominance, integrality or symmetrizability hypothesis is imposed on the highest weight
or realization beyond the existing Verma construction.
Two ingredients for the filtered proof are available: `LinearAlgebra/Filtered/Exactness.lean`
lifts exactness of the actual adjacent filtration quotients to exactness, preserving the
primitive's filtration bound, over any ring; `RingTheory/MvPolynomial/EulerIdentity.lean`
proves finite-support Euler identities for arbitrary variable types and positive-degree scalar
normalization. `Homology/RegularFiltration.lean` constructs an increasing, exhaustive,
zero-bottom total-degree filtration on the actual left-regular CE chains and proves that the
existing CE differential preserves it, over arbitrary commutative rings.
`LinearAlgebra/ExteriorAlgebra/Koszul.lean` defines concrete finite-coordinate differential
and derivative homotopy operators, proves square-zero and mixed-term cancellation, and
proves their anticommutator is total-degree multiplication on the span of supported
homogeneous tensors. It imposes no finite-dimensionality or characteristic restriction.
`LinearAlgebra/ExteriorAlgebra/KoszulSupport.lean` identifies the union of these finite-support
spans with the span of all pure tensors of the stated exterior and polynomial degrees, and
proves that every element has a single finite coordinate support. This includes degree zero
and arbitrary basis indices over commutative rings; it is not a CE graded-quotient identification.
`UniversalEnveloping/LeadingAction.lean` proves that PBW intertwines actual left multiplication
with polynomial multiplication modulo lower degree: for `u ∈ Fₙ`, the error has degree at most
`n`, over a commutative ring with an arbitrary ordered basis. This is the coefficient-level
leading-action comparison; the chain-level result is provided separately below.
`Homology/LeadingDifferential.lean` conjugates the actual CE differential by the actual PBW
tensor equivalence and proves that its leading term is **negative** Koszul: on tensors of
exterior degree `q` and polynomial degree at most `n`, with finite exterior support, the sum
of the transported differential and Koszul has exterior degree `q-1` and polynomial degree
at most `n`. No field or finite-dimensionality hypothesis is used.
`LinearAlgebra/ExteriorAlgebra/KoszulExact.lean` proves homogeneous Koszul exactness in
positive total degree over characteristic-zero fields, via an explicit normalized derivative
homotopy. The primitive preserves finite support and has bidegree `(n-1,q+1)`; when `n=0`,
positive-exterior-degree cycles vanish. The homotopy support/degree bounds hold over rings.
`Homology/RegularAcyclic.lean` completes direct coefficient-degree descent: projection to the
top polynomial degree of an actual CE cycle is a finite-support Koszul cycle; a negative
Koszul primitive removes it, leaving a genuine CE cycle with smaller coefficient bound.
The zero-bound case vanishes in positive exterior degree. Transport through actual PBW gives
`CELeading.regular_positive_acyclic` (actual chain primitives) and
`subsingleton_homology_leftRegular` (positive-degree regular CE homology vanishes over any
characteristic-zero field, without a basis or finite-dimensionality assumption in the statement).
This proof does not require separately packaging the associated-graded quotients. Those API
identifications are not established here and are no longer a prerequisite for acyclicity.
Positive-degree BGG exactness is proved in the symmetrizable, finite-dimensional Cartan scope
described below.
`Homology/DirectSum.lean` proves that arbitrary direct sums preserve CE homology vanishing
in each degree over commutative rings, using actual coefficient projections/inclusions.
`BGG/TermHomology.lean` applies this to every actual `BGGTerm`, proving positive-degree
nilradical acyclicity without dominance, symmetrizability or finite-dimensionality assumptions.
`BGG/Syzygy.lean` proves that projection of actual BGG cycles onto the simple-ascent
coordinates is injective: a cycle supported entirely on the complementary simple-descent
summands is zero. This is a vector-level detector, not detection modulo nilradical action.
It formalizes the descent-elimination step of Heckenberger–Kolb, arXiv:math/0605460,
§3.1 Proposition 3.4. `BGG/Integrable.lean` identifies actual simple-cover ranges with the
rank-one reflection-map ranges and proves local nilpotence of each `fᵢ` on every actual cycle
modulo incoming boundaries, for arbitrary GCM and dominant integral highest weight.
`BGG/Casimir.lean` proves category-𝒪 membership, strict weight bounds and the common Casimir
scalar for the actual positive-degree BGG homology quotient. Its maximal-weight argument
requires only this lowering-operator nilpotence, not complete reducibility.
`BGG/Exactness.lean` discharges that premise and proves `ker_bggDiff_eq_range` for all
positive degrees, over characteristic-zero fields, with symmetrizable GCM, dominant integral
highest weight and finite-dimensional Cartan space. Together with the existing augmentation
exactness and surjectivity, this gives the augmented BGG resolution in this scope.
Nonsymmetrizable exactness and removal of the finite-dimensional Cartan hypothesis remain open.
The alternate Garland–Lepowsky/dimension-shifting/Nakayama route is not used in this proof;
its supporting APIs remain available. Positive-degree CE acyclicity still does not imply the
degree-zero vanishing premise of the general dimension-shifting equivalence.
Beyond the proved dominant dot-orbit, local two-root and arbitrary-weight finite-type
cases, the general Hom bound still requires valid finite-type or noncritical hypotheses.
`VermaHomSingularReduction.lean` proves actual embeddings into weakly dot-dominant Verma
modules: zero shifted coroot pairings give identity steps, rather than requiring regularity.
For every integral finite-type target, it constructs one weakly dot-dominant representative
in its dot orbit and an injection into that representative's Verma module. Postcomposition
then bounds Hom dimensions for every arbitrary source simultaneously. This module is a
reduction; `VermaHomIntegral.lean` now proves the remaining bound by one for weakly
dot-dominant singular targets and applies the reduction. The reduction alone uses
characteristic zero, with no algebraic-closure or finite-dimensional-Cartan premise;
the final arbitrary-source finite-type uniqueness theorem retains those hypotheses.


For `𝔤(A)` (symmetrizable where needed): `U(𝔫₋)` is a domain (via graded PBW); Verma
homomorphisms are injective; the bound `dim Hom(M(μ), M(λ)) ≤ 1` requires restrictions
(the unrestricted Kac–Moody version is false; see the correction above);
the embeddings `M(rᵢ·λ) ↪ M(λ)`;
the character identity `ch V = Σ_μ [V : L(μ)] ch L(μ)` in `ℰ`; Grothendieck group of 𝒪
identified with (a subgroup of) `ℰ`; the Kac–Kazhdan determinant formula and the Kac–Kazhdan
criterion for `[M(λ) : L(μ)] ≠ 0` ([KK]); the Jantzen filtration and sum formula ([HumO] §5.3);
the BGG resolution of `L(Λ)` for `Λ` dominant integral ([HumO] Ch. 6; [Kum] Ch. 9 in
Kac–Moody generality).

### M13. Lie algebra homology and Kostant's theorem  `[x]`  ([GL], [Kum] Ch. 3)

Done (`LieLean/Algebra/Lie/Homology/`, `KacMoody/Kostant/`): the Chevalley–Eilenberg complex
with module coefficients over any commutative ring (`LieModule.ChevalleyEilenberg.diff`,
`diff_comp_diff`, `d`, `chainComplex : ChainComplex (ModuleCat R) ℕ`, `homology`,
`homologyMap`); `𝔥`-weight decomposition (`DerivAction`, `iSup_homologyWeightSpace`);
Euler–Poincaré per weight; for `V` in 𝒪: `IsCategoryO.hsum_homologyEulerFamily`
(`Σ_k (-1)^k ch H_k(𝔫₋, V) = R · ch V`) and
`IrreducibleModule.exp_rho_mul_hsum_homologyEulerFamily` (the Euler characteristic of
`H_•(𝔫₋, L(Λ))` recovers Weyl–Kac); `H_0(𝔫₋, L(Λ)) = K_Λ`;
**Garland–Lepowsky theorem** (`KacMoody/Kostant/Theorem.lean`; symmetrizable, Λ dominant
integral): `IrreducibleModule.homologyWeightSpace_ne_bot_iff` (`H_k(𝔫₋, L(Λ))_μ ≠ 0` iff
`μ = w(Λ+ρ) − ρ` with `ℓ(w) = k`) and `finrank_homologyWeightSpace_eq_one`; `H_1`:
`finrank_homology_one` (`dim H_1 = |I|`). Proof (reconstructed): Kostant's identity
`IsStandardForm.laplacianComm_kostant_eq`, the Laplacian `□` acting by
`½(κ − (μ+2ρ|μ))` on the weight-μ chains (`kostantLaplacian_eq_smul`), `δ` as a contracting
homotopy on nonzero eigenspaces (no harmonic theory needed over a general char-0 field),
Kostant's combinatorial lemma `exists_weylGroup_of_dualBilinForm_eq`. Comparison with
Mathlib's `HomologicalComplex.homology` (`Homology/Comparison.lean`):
`LieModule.ChevalleyEilenberg.chainComplexHomologyIso` identifies categorical and concrete
homology in every degree over a commutative ring, naturally in the coefficient module
(`chainComplexHomologyIso_naturality`) and compatibly with homology classes of cycles
(`chainComplexHomologyIso_homologyπ`). The comparison is reconstructed from the definitions
and the kernel/cokernel universal properties. `Homology/Vanishing.lean` proves vanishing iff
cycles equal boundaries (`subsingleton_homology_iff`), including degree zero, and the
positive-degree range-equals-kernel criterion (`subsingleton_homology_succ_iff`).
`Homology/LongExactSequence.lean` constructs the connecting map `homologyConnecting` on the
concrete CE homology and proves all three exactness positions of the coefficient sequence,
plus surjectivity of its degree-zero terminal map. Over a commutative ring this assumes
flat exterior powers of the Lie algebra; the assumptions hold automatically over fields.
`homologyConnectingEquiv` gives dimension shifting when the middle coefficient module's
homology vanishes in both adjacent degrees. `Homology/EquivariantSequence.lean` proves that
the concrete connecting map commutes with compatible derivation actions and preserves
simultaneous eigen-equations, without assuming diagonalizability or an equivariant splitting.
The action is the existing quotient action, and the categorical/concrete comparison intertwines
it. `Kostant/ExactSequence.lean` specializes this to the actual Cartan action on nilradical
homology of a short exact sequence of Kac–Moody modules. In characteristic zero, if the target
coefficient module is Cartan-diagonalizable, the connecting map preserves the existing
image-of-weighted-cycles homology weight spaces. `Kostant/WeightShift.lean` restricts this
map to each weight and proves it is an equivalence when both endpoint coefficient modules
are Cartan-diagonalizable and the middle module's homology vanishes in both adjacent degrees.
This includes degree zero only under the explicit degree-zero vanishing assumption; it does
not infer it from positive-degree acyclicity. Positive-degree Verma acyclicity is now proved
in `BGG/VermaAcyclicity.lean`. BGG exactness is separately proved by the lowering-operator/
Casimir route (`BGG/Exactness.lean`), without assembling this alternative dimension-shifting route.
Lie algebra cohomology (`Homology/Cochain.lean`, towards [HumO] Thm. 6.15): the cochain
complex `C^k(L, N) = Hom_R(⋀ᵏL, N)` with `δ ∘ δ = 0` (`ChevalleyEilenberg.δ_comp_δ`,
`cochainComplex`, functorial in `N`), obtained as the transpose of the Koszul differential on
`⋀L ⊗ U(L)` through the anti-homomorphism `envAction : U(L) → End(N)`; the recursion
`contract_cochainDiff` and the transpose formula `cochainPair_cochainDiff` (`δ` is adjoint to the
chain differential of `⋀L ⊗ X` for an invariant pairing `N × X → R`), over any commutative ring.
The left-regular module moved to `UniversalEnveloping/LeftRegular.lean`.
(The old low-degree complex
`Algebra/Lie/ChevalleyEilenberg.lean` and the unused `H₂` route to Gabber–Kac
`SerrePresented/Homology.lean` were removed; the lemmas still needed moved to
`SerrePresented/NegativePart.lean`.)


The Chevalley–Eilenberg complex of a Lie algebra with coefficients in a module (all degrees,
extending `ChevalleyEilenberg.lean`), `𝔥`-weight decomposition for `𝔫₋`-homology; the
Garland–Lepowsky theorem (Kostant's theorem in finite type): for `Λ` dominant integral,
`H_k(𝔫₋, L(Λ)) ≅ ⊕_{w ∈ W, ℓ(w) = k} K_{w(Λ+ρ)-ρ}` as `𝔥`-modules; the Euler characteristic
recovers the Weyl–Kac formula.

### M14. Crystals  `[x]`  ([Kas], [Lit], [HK])

Done (`LieLean/RepresentationTheory/Crystal/`): `CartanDatum`, `Crystal` (Kashiwara's axioms,
`ε, φ` valued in `WithBot ℤ`), `StrictHom`, `Crystal.Equiv`; tensor product (Kashiwara's
convention) `Crystal.tensor` with `tensorAssoc`; `IsSeminormal` and `IsSeminormal.tensor`;
Kashiwara's `Sᵢ` (`reflection`, `reflection_reflection`, `wt_reflection`, `card_wt_reflection`);
characters (`character_tensor`, `formalCharacter` in `CharacterRing`); subcrystals and closures;
bridge `Realization.cartanDatum`. Littelmann paths (`Crystal/Path/`; paths over a conditionally
complete ordered field, root operators by closed running-minimum formulas): `LittelmannPath.crystal`
(seminormal, `f_eq_some_iff`), time reversal `revEquiv` / `Crystal.dual`, concatenation =
Kashiwara tensor rule for integral paths (`e_concat_eq_tensor`), `B(π)` (`componentCrystal`),
`Realization.pathCrystal` (`B(Λ)`) with W-invariant fibre sizes (`card_wt_weylGroup_pathCrystal`),
`π_{wΛ} ∈ B(Λ)`. LS paths and stability (`Path/{LS,Stability}.lean`; LS paths via an axiomatic
interface `LSData`/`IsLS`, instantiated for realizations by `lsData`): root operators preserve LS
paths, **Littelmann's stability theorem** `Realization.component_straightLine_eq_fOrbit`,
`fOrbitStable` (so weights of `B(Λ)` lie in `Λ - Q₊` with finite fibres); Littelmann's
character formula (`Path/{Cancellation,CharacterFormula}.lean`): generalized Brauer–Klimyk
`coeffAt_weylAltSum_mul_pathCharacter`, `weylAltSum_rho_mul_pathCharacter` (any GCM), and
**`pathCharacter_eq_character`** (`ch B(Λ) = ch L(Λ)`, symmetrizable); Littlewood–Richardson rule
at character level `character_mul_character` (`Path/LittlewoodRichardson.lean`). Stability
argument reconstructed. Tensor products (`Path/{Isomorphism,Decomposition,CharacterSubcrystal}
.lean`): `tensorPathCrystalEquiv` (`B(λ) ⊗ B(μ) ≅ B(λ) * B(μ)`),
`isHighestWeight_tensorPathCrystal_iff`, `multiplicity_tensorProduct`
(`[L(λ)⊗L(μ) : L(ν)] = #{η ∈ B(μ) λ-dominant, λ + η(1) = ν}`),
`card_isHighestWeight_tensorPathCrystal`, `setCharacter_eq_hsum`; the crystal isomorphism
`nonempty_equiv_sigma` takes `LRIsomorphismHypothesis` (instances of Littelmann's isomorphism
theorem), which `lrIsomorphismHypothesis` now proves over `ℝ` (see `Path/LittelmannIsomorphism.lean`
below). `Path/DominantIsomorphism.lean` proves directly for continuous paths:
other-color lowering increases height; raising colors must occur in the lowering word;
monochromatic cancellation; and `component_eq_fOrbit_of_subsingleton` for arbitrary dominant
paths in rank at most one. `Path/CoupledStability.lean` additionally proves raising stability
at genuinely coupled two-letter descendants `f_j f_i π` of dominant continuous paths:
when both directed Cartan entries are negative, the entire `i`-height is nonnegative;
any successful raising operator is `e_j` and returns `f_i π`. The two lowering steps
exist whenever the initial `i` endpoint height is at least one. There is no rank,
piecewise-linearity or symmetrizability restriction on this bounded result.
`Path/LSTwoPiece.lean` proves the numerical LS criterion for a supplied rational two-piece
path with slopes `sᵢ x,x`, positive `⟨x,αᵢ∨⟩`, and breakpoint `0<a<1`:
`IsLS L π` iff `a⟨x,αᵢ∨⟩` is integral. The hypotheses are the literal affine formulas,
not an assumed LS condition. The general two-piece helper identifies the sole breakpoint
chain; the simple-cover result specializes to the actual Weyl-orbit `lsData` realization.
This is a bounded consequence of [Lit] §4, not arbitrary a-chains, general path existence,
or an identification modulo reparametrization.
`Path/LSFinitePieces.lean` extends the local-to-breakpoint criterion to any finite strict
rational subdivision and arbitrary orbit directions: a supplied path with the literal
cumulative affine formulas is LS iff the actual position chain holds at every internal
breakpoint. It handles a single segment, inward endpoint directions and redundant slopes.
The supplied path already has an integral endpoint. `Path/AChains{,/Roots}.lean` now proves
the concrete source time-times-coroot `a`-chain characterization for actual dominant-integral
Weyl-orbit realization data. Steps use arbitrary positive real roots, negative preceding
pairing and saturated descending minimal-representative Bruhat covers. The incoming
root-lattice congruence is derived from zero in both finite-chain directions, not assumed.
This uses [Lit] Remark 4.2's dominant-orbit presentation; it does not separately formalize
the maximal-distance function or the arbitrary-integral-orbit case.
`Path/AChains/Construction.lean` now constructs actual LS paths from finite strict rational
subdivisions and dominant-integral Weyl-orbit directions with source `a`-chains. Its explicit
clamped cumulative affine sum has the required piece formulas and continuity; endpoint
integrality is derived from propagated root-lattice congruences, not assumed. It handles
every positive finite piece count and arbitrary finite rank, and recovers the straight line
for one piece. Redundant equal directions are an explicitly labelled extension. This is
path existence, not a component isomorphism. Pause transport is supplied by `GluingPause.lean`
below; the two-piece straight-path component theorem is `GluingLinking.lean`.
`Path/Linking.lean` proves the root-operator continuity estimates of [Lit] Proposition 3.1
and a fixed-parametrization form of Lemma 6.1: arbitrary mixed root words preserve vanishing
along arbitrary finite sufficiently close linking chains. Integral stable sets/components
are explicit inputs, not consequences inferred from dominance. This module does not construct
links or prove equality of word relations; the modules below supply gluing-pair
stability/integrality, pause transport, highest-path uniqueness (Proposition 5.7), the linking
chains, Proposition 6.2 and the two-piece component theorem (Theorem 6.3).
`Path/GluingDirections.lean` proves [Lit] Lemma 5.2(a,b), p. 514: the compatibility relation
quantifies over all positive real roots, and simultaneous simple reflection preserves it
under the source sign conditions. Positive-root transport and exact exceptional-root coroot
identification are proved, not assumed. Arbitrary real weights and general GCM realizations
are allowed. This is the direction-compatibility input to Proposition 5.6, not the full
Definition 5.3 gluing pair, Lemma 5.5 integrality, or Propositions 5.6–5.7.
`Path/GluingPair.lean` now constructs the literal paused finite rational-PL glued path
and derives cut-position chains, the integral translation, seam/plateau minimum integrality,
and global-minimum integrality. Both LS classes are dominant integral; individual directions
need not be dominant. The source integral-endpoint premise is retained, not replaced by
assumed glued-path integrality. This is not full Lemma 5.5 or component stability.
`Path/GeneralClass.lean` now supplies arbitrary-class source root walks, maximum-length-one
saturation, the crossing argument and time/position/scaling bridges. Its finite constructor
uses integral directions without a dominant-orbit premise; `finite_seam_integral` derives
the translation and seam integrality from the concrete paths, source chains and integral
glued endpoint. This removes the dominant-second-class restriction for those chain/seam
results. Proposition 5.7/Theorem 6.3 assume dominance of the first weight and their sum,
not a dominant representative of the second class. Two-class gluing operator stability and
pause transport are supplied below; the two-piece straight-path isomorphism is Theorem 6.3
below (`componentIso_straightLine_rationalConcat`).
`Path/GeneralClassStability.lean` proves integral source-walk height bounds and attained
maximum lengths, saturated refinements, simple-root saturation and same-sign reflection
preservation ([Lit] Lemma 4.1). `LSGeneralClass.lsData` now constructs genuine LS data on
the orbit of any integral weight, without a dominant representative; every interface field
uses the actual source saturated-step relation.
`Path/GeneralClassGluing.lean` proves the exact Chain/PositionChain and Chain/a-chain bridges
with their initial-orbit and root-lattice-congruence premises, and proves `IsLS` for the
arbitrary-integral source constructor. All mixed-root descendants of a single presentation
are LS and integral. Its actual two-class `GluingPair.path` has integral global minima for
every simple coroot, including coincident cuts and zero incoming slope; the translation is
derived integral from the source endpoint hypothesis. Neither class needs dominance.
This does not assert integrality of arbitrary weak local minima within artificial pauses.
Two-class root-operator stability and whole-component integrality are supplied by
`GluingStability.lean` and `GluingComponent.lean` below, not by this module alone.
`Path/GluingReconstruction.lean` implements [Lit] Remark 5.4's two-sided finite cut
extensions. Their source chains derive integral cut directions; both auxiliary paths are LS
in the original classes, and re-gluing them gives literal equality at every real parameter,
including coincident cuts. The inserted breakpoints equal the cuts, so these auxiliary
presentations are not asserted to form another same-cut strict `GluingPair`. This supplies
the reconstruction used in Proposition 5.6, not its root-operator stability conclusion.
`Path/GluingOperators.lean` constructs finite source presentations of actual successful
lowering operators and same-root iterates, with proved rational operator times, strict
deduplicated refinements, source chains, original-orbit directions and literal output equality.
At a nonintegral gluing seam with positive outgoing slope, it derives both cut-direction
signs and both reflected source chains at the original times, with simultaneous compatibility.
Matching glued operator intervals, integral equality seams, subdivision coarsening and strict
witnesses are completed by the subsequent modules through `GluingStability.lean`. Full two-class
stability is not inferred from this single-source output reconstruction alone.
`Path/GluingAfter.lean` proves actual strict-after lowering outputs and same-root iterates
in the source-minimum-matched sector. An actual glued minimizer after the right cut plus
nonpositive initial right-source slope derives the matching conditions. Output witnesses
are strict gluing pairs with unchanged cuts, auxiliary directions and left source; the right
source uses the same exponent and retains its original orbit. Exact breakpoint control
preserves the strict right cut, and output global-minimum integrality holds for every simple root.
`Path/GluingBefore.lean` constructs complementary-time source-chain reversal, literal finite
presentation reversal and involution, and reversal of genuine strict gluing pairs. It reconstructs
successful source raising iterates in the original orbit and proves actual strict-before raising
outputs in the source-minimum-matched sector. An actual glued minimizer before the left cut and
nonnegative terminal left-source slope suffice. The left source uses the same exponent; the right
source, cuts and auxiliary directions remain unchanged. Output global-minimum integrality holds
for every simple root; neither class is assumed dominant.
`Path/GluingNormalization.lean` derives the natural discarded-source height gap `k` at an
actual late glued minimum. Actual source lowering by `k` translates the retained tail and
leaves re-gluing unchanged; a successful glued lowering is literally re-gluing of the original
source lowered `k+1` times, with inverse raising, finite source chains and original-orbit
directions. No slope-sign restriction is imposed. These are raw path equalities: new early
breakpoints can violate the strict source-cut condition, so that module alone does not supply
a strict output witness or output integrality.
`Path/GluingStrict.lean` now constructs genuine strict output gluing pairs for general single
strict-after lowering, with no slope-sign or source-minimum-matching restriction. Finite prefix
coarsening preserves retained increments and the original orbit; a fixed interval after the cut
recovers the original initial direction, preserving both cut chains and compatibility. The actual
source power and its coarsened representative are distinguished. Cuts, auxiliary directions and
left source are unchanged, and output global-minimum integrality holds for every simple root.
`Path/GluingSeams.lean` transports this to general strict-before raising and constructs the
right equality-seam lowering witness when the right cut is the last global minimizer and
the right auxiliary direction is nonpositive. The outgoing source direction is instead proved
positive and reflected; both auxiliary directions, cuts and the left source remain unchanged.
Closed-cut normalization, a reflected output interval and an integral-position target-chain
reflection supply every strict field. Both sectors derive all-simple-root output integrality.
`Path/GluingPositiveSeam.lean` closes the positive-right-auxiliary equality branch with
an actual strict lowering-output pair, unchanged cuts and left source, and both auxiliaries
reflected. Incoming source nonpositivity and both same-cut chains are derived, including
zero left-auxiliary pairing. The actual incremented source string remains distinct from its
strict coarsening; retained-tail increments agree. Output integrality holds for every simple
root. `Path/GluingCrossing.lean` transports both equality signs to left first-minimum raising
and constructs actual strict lowering output across a nonintegral seam under the input
crossing-window and future-height bound. Actual source powers and inverse strings are
constructed separately from strict coarsenings; both original Weyl orbits and cuts are retained,
both auxiliaries reflect, and all-simple-root integrality follows. The alternative source
construction fully lowers the left string, without identifying its exponent with the printed
proof's intermediate exponent. The literal crossing-time corollary requires strict increase
only on the retained intervals, never across the pause.
`Path/GluingPartition.lean` constructs dual raising crossing and proves an exhaustive
last-minimum partition. Source local-minimum integrality supplies the missing tail bound,
crossing window and future bound. Every successful operator yields either an actual strict
original-orbit output with all-root integrality or a precisely delimited residual sector.
For lowering, actual times `p<q≤s`, strict increase, the entire upper-level future bound and
the literal output suffix are proved. The seam height alone is not substituted for
the first-upper-time equality.
`Path/GluingStability.lean` closes both residual sectors `q<s` and `q=s`, then reverses
the actual construction for raising. A safe terminal extension bends an unsafe discarded
suffix at an integral level using a genuine saturated chain; it is not identified with a
power of the original source. Strict coarsening, cut chains and original-orbit witnesses
give unconditional successful single-step lowering and raising outputs with unchanged cuts,
unchanged or simultaneously reflected auxiliaries, and all-simple-root global-minimum
integrality. No single-step sector remains. This is finite rational-breakpoint,
integral-direction gluing stability.
`Path/GluingComponent.lean` proves arbitrary finite mixed-word and genuine connected-component
closure. Both original source orbits and the cuts are preserved, and one common Weyl element
transports both auxiliaries. Component integrality is derived, not supplied. This proves
Proposition 5.6's component conclusion for the finite rational-breakpoint, integral-direction
presentations, without dominance assumptions. A supplied common clearing denominator constructs
Remark 5.1's paused two-piece object, with exact region formulas, endpoint and integral component.
`Path/GluingPause.lean` proves continuous nondecreasing endpoint-fixing clocks commute with
the actual raising/lowering operators, including failure, and preserve and reflect all
mixed-word relations. Interval surjectivity makes precomposition injective without requiring
an inverse clock. The explicit rational three-region clock identifies the paused gluing
path with rational concatenation, yielding a marked isomorphism of actual component crystals
and derived whole-component integrality. Only the sum of the two displacements must be an
integral endpoint; the gluing consumer retains a supplied common denominator and compatibility.
The rational-class/denominator-existence interface remains separate; the straight-path
component isomorphism is Theorem 6.3 in `GluingLinking.lean`. Proposition 5.7 concerns
highest-path uniqueness in the ORIGINAL endpoint fibre, not unrestricted highest-path uniqueness.
`Path/GluingFibre.lean` proves strict source-chain growth under `rhoCheck` and positive-duration endpoint rigidity: production
right-source gluing data force the entire right path to be straight. With original cuts,
straight left directions and the restored original right auxiliary, the original endpoint
forces literal equality with `twoPieceGluing`. Finite-dimensional Cartan space is explicit;
`twoPieceGluing_fibre_eq_of_chain` needs only a right-cut chain from `nμ`, not the restored
auxiliary. `Path/GluingHighest.lean` proves **Proposition 5.7** (p. 516) for real `Λ, μ` with
a supplied common denominator: if `Λ` and `Λ + μ` are dominant, `twoPieceGluing_highest_iff`
shows the two-piece gluing is the only path of its component with endpoint `Λ + μ` and all
`e_α` zero. Highestness plus derived component integrality gives dominance; the first
direction is then `nΛ` and the first source straight (`ρ̌`-maximality in the dominant orbit);
the common Weyl element fixes `nΛ`; the printed `s_α w` reduction runs on the right cut
chain via Lemma 4.3 (`AChain.reflection_of_neg_of_nonneg`), terminating by integral `ρ̌`
growth, and dominance of `N nΛ + nμ` restores `nμ` without parabolic-subgroup theory.
`gluingPrecedes_of_mem_dominantChamber` discharges the compatibility premise for dominant `Λ`.
`Path/ComponentWords.lean` proves the word-relation criterion `componentIso_of_rootWord`:
equal weights, equal vanishing of all mixed words and equal word relations give
`ComponentIso` (`ε` via seminormality), with inverse words `invWord`.
`Path/GluingLinking.lean` constructs the linking chains of the Example on p. 517: the family
`π_x = π_{xΛ} * π_{μ+(1-x)Λ}` at `x = k/N`, with derived component integrality (denominator
`nN`) and explicit uniform distance, so `rootWord_straightLine_eq_none_iff` (Lemma 6.1) holds
for all words whenever `Λ ▷ μ` (no dominance). With `Λ`, `Λ + μ` dominant it proves
**Proposition 6.2** (`rationalConcat_eq_of_mem_component_of_endpoint`) and **Theorem 6.3**
(`componentIso_straightLine_rationalConcat`: `B(π_{Λ+μ}) ≅ B(π_Λ * π_μ)`, `π_{Λ+μ} ↦ π_Λ * π_μ`)
for real `Λ, μ` with a supplied common denominator, any GCM and finite-dimensional Cartan space.
`π_Λ * π_μ` is the unit-speed `rationalConcat`, equal to `concat` for integral `Λ, μ`.
`Path/Stretching.lean` proves [Lit] Lemma 2.4 for the stretched path `Nπ` (`fIter_stretch`,
`eIter_stretch`: `N(f_α π) = f_α^N(Nπ)`, including vanishing), the stretched-word identity
`rootWord_stretchWord`, the converse of the word criterion (`ComponentIso.exists_map`) and
Lemma 2.5 b) (`componentIso_of_componentIso_stretch`). `Path/ConcatIsomorphism.lean` proves
Lemma 2.9 with Remark 2.8 (`componentIso_concat_left`: `B(π₁) ≅ B(π₁')` gives
`B(π₁ * π₂) ≅ B(π₁' * π₂)`, integrality derived) and **Theorem 7.1** for dominant
concatenations of straight lines with integral vertices at arbitrary split times
(`IsDominantConcat.componentIso`, by induction from Theorem 6.3 as in the source).
`Path/LittelmannIsomorphism.lean` proves **Theorem 7.1** for rational piecewise-linear paths:
`componentIso_straightLine_of_rationalPieces` gives `B(π_{Q(1)}) ≅ B(Q)` (`π_{Q(1)} ↦ Q`) for
any path `Q` affine between real breakpoints `0 = b₀ < ⋯ < b_{m+1} = 1` with dominant vertices
and an explicit common denominator `N` (`N Q(b_j)` integral): `NQ` has integral vertices and
Lemma 2.5 b) descends. Hence any two such paths with the same endpoint have isomorphic
components. Paths are literal, the pieces' durations are arbitrary (no quotient by
reparametrization is needed); any GCM, no symmetrizability, finite-dimensional Cartan space,
scalars `ℝ`. Every path of `B(ν)` is the path of a finite presentation with rational
breakpoints (`exists_presentation_of_mem_component`), so `lrIsomorphismHypothesis` proves
`LRIsomorphismHypothesis` and `nonempty_equiv_sigma_of_finiteDimensional` gives the
**crystal-level Littlewood–Richardson decomposition** `B(λ) ⊗ B(μ) ≅ ⊔_η B(λ + η(1))`
unconditionally in that setting. `Path/Levi.lean` proves **Levi restriction** (Littelmann's
restriction rule): for injective `e : κ → ι` (a subdiagram `J`, any type) and any realization
`Q` of the principal submatrix `A_J`, a restriction map `r : 𝔥* → 𝔥_J*` with
`r(α_{e k}) = α_k^J`, `⟨r v, α_k^{J∨}⟩ = ⟨v, α_{e k}^∨⟩` exists (`exists_leviMap`, finite-
dimensional `𝔥`); `π ↦ r ∘ π` intertwines `e_{e k}, f_{e k}` with the Levi root operators
(`e_restrict`, `f_restrict`, `rootWord_restrict`) and maps each `J`-component bijectively onto
the Levi component (`jComponent_bijOn`); for `J`-highest `π ∈ B(λ)` the Levi component is
`B_J(r(π(1)))` (`componentIso_straightLine_restrict`, Theorem 7.1 for `Q`), and every
`J`-component of `B(λ)` has a `J`-highest path (`exists_jHighest`). Combined:
`LeviMap.exists_jHighest_componentIso`; for `J = {i}` each `i`-string is an `sl₂` path crystal.
Weyl group action (`Crystal/WeylGroupAction.lean`, `Path/WeylAction.lean`): strict morphisms
commute with the `Sᵢ` (`StrictHom.map_reflection`); commuting colours give `Sᵢ Sⱼ = Sⱼ Sᵢ`
(`IsSeminormal.reflection_comm`); on paths, root operators of orthogonal colours commute
(`rootStep_bind_comm`), so `LittelmannPath.reflection_comm` is the braid relation for
`mᵢⱼ = 2`; `Sᵢ π_ν = π_{rᵢν}` (`reflection_straightLine`). `Realization.pathWeylAction` extends
the `Sᵢ` to `W →* Perm B(λ)` (`Path/WeylGroupAction.lean`; via `CoxeterSystem.lift`, `sᵢ ↦ Sᵢ`,
`coe_wt_pathWeylAction`: `wt (w b) = w (wt b)`, `pathWeylAction_top`: `w π_λ = π_{wλ}`), using
`PathBraidRelations`, the relations for the pairs with `aᵢⱼaⱼᵢ ∈ {1,2,3}` (proved below for every
generalized Cartan matrix); those with `mᵢⱼ = 1, 2, ∞` are proved directly
(`isLiftable_pathReflectionPerm`, `pathBraidRelations_of_forall`).
`LeviMap.iterate_reflection_eq_of_levi` reduces `(S_{e k} S_{e l})^m = 1` on `B(λ)` to the same
relation on the Levi path crystals `B_J(μ)` (any subdiagram). **`A₂` braid relation**
(`Path/Pitman.lean`, `Crystal/BraidA2.lean`, `Path/BraidA2.lean`): string tops are Pitman
transforms (`eIter_eq_pitman`, `top_apply`: `eᵢ^{εᵢ}π = π - (min_{[0,t]} hᵢ) αᵢ`); for
`aᵢⱼ = aⱼᵢ = -1` the [BBO05] §2 identities (`runningMin_add_runningMin_eq`,
`pitman_three_apply`, `minPairing_add_minPairing_eq`) give `PᵢPⱼPᵢ = PⱼPᵢPⱼ` and the `A₂`
transition map of string coordinates, and `IsSeminormal.reflection_braid_three` turns these into
`SᵢSⱼSᵢ = SⱼSᵢSⱼ` via the piecewise-linear identity `a2_braid_coordinates`
(`LittelmannPath.reflection_braid_three`, `pathCrystal_reflection_braid_three`, any GCM, any
rank). Hence `pathBraidRelations_of_simplyLaced`: the braid relations hold whenever
`aᵢⱼaⱼᵢ ∈ {0, 1} ∪ [4, ∞)` for all `i ≠ j` (all simply-laced types). **`B₂` and `G₂` braid
relations by folding** (`Crystal/Folding.lean`, `Path/Folding.lean`, `Path/BraidFolding.lean`):
a folding map `FoldMap` (colour map `ι' → ι` with orthogonal orbits, `ψ : 𝔥_Q* → 𝔥_R*` with
`⟨ψ v, α_a^∨⟩ = ⟨v, α_{o a}^∨⟩`, `ψ(αₖ) = ∑_{orbit} α_a`; `FoldMap.ofSpan`) sends `eₖ, fₖ` to the
products of the `e_a, f_a` over the orbit (`e_fold`, `f_fold`), `B(μ)` into `B(ψ μ)`
(`fold_mem_component`, `fold_straightLine`) and `Sₖ` to the product of the `S_a`
(`fold_reflection_of_orbit_eq_pair/_triple`, from the abstract
`IsSeminormal.map_reflection_of_bind₂/₃`). Folding `A₃ → B₂` and `D₄ → G₂` and explicit braid
moves in the simply-laced crystal (`braid_word_A3`, `braid_word_D4`) give
`reflection_braid_four_of_B2` (`S₀S₁S₀S₁ = S₁S₀S₁S₀`, `a₀₁ = -1`, `a₁₀ = -2`) and
`reflection_braid_six_of_G2` (`(S₀S₁)³ = (S₁S₀)³`, `a₁₀ = -3`) on every rank-two `B(μ)`; Levi
restriction then gives **`pathBraidRelations`: all braid relations on `B(Λ)` for every
generalized Cartan matrix**, so `pathWeylAction hA hΛ` (which no longer takes the braid
relations as a hypothesis) is Kashiwara's Weyl group action on `B(Λ)` for every generalized
Cartan matrix, over `ℝ` (argument reconstructed; it
replaces, for lengths 4 and 6, the [BBO05]-style Pitman/string-coordinate computation used for
`A₂`). **Normal crystals and Kashiwara's Weyl group action** (`Crystal/Levi.lean`,
`Path/Normal.lean`): Levi morphisms `Crystal.IsLeviHom` along a colour map `e : κ → ι` (sending
`ẽₖ, f̃ₖ` to `ẽ_{e k}, f̃_{e k}` and preserving `⟨wt, α^∨⟩`; between seminormal crystals they
preserve `ε, φ` and intertwine the `Sᵢ`, `IsLeviHom.map_reflection`; tensor products
`IsLeviHom.tensor`). `Crystal.IsNormal` is normality **relative to the path model**: seminormal,
and for every `J` with `A_J` of finite type (`Matrix.IsFiniteCartan`) every element lies in the
image of an injective Levi morphism from a path crystal `B_J(ν)` of the standard realization of
`A_J` (`Crystal.leviPathCrystal`). Kashiwara's definition ([Kas94] §1.5, [Kas] §7.6) asks for
the crystal of the crystal base of an integrable `U_q(𝔤_J)`-module; the two agree by the
identification of `B_J(ν)` with crystal-base crystals (Kashiwara, Joseph), which is
`GrandLoop.existsUnique_equiv_pathCrystal` (crystal bases of the `L_q(λ)` exist and are unique,
`GrandLoop.isCrystalBase`, `GrandLoop.eq_base_of_isCrystalBase`). The crystal of a crystal base of
a module in `𝒪_int` is a disjoint union of the crystals `B(λⱼ)` and is normal
(`GrandLoop.exists_crystalEquiv_sigma_of_isCategoryOInt`,
`GrandLoop.isNormal_crystal_of_isCategoryOInt`; see M15). Not formalized: restriction of crystal
bases to `U_q(𝔤_J)`, and crystal bases of integrable modules outside `𝒪_int`.
`IsNormal.reflectionPerm_mul_pow`
(the Coxeter relations `(SᵢSⱼ)^{mᵢⱼ} = 1`, [Kas94] Thm. 7.2.2, transported along Levi morphisms
from `pathBraidRelations` on the rank-two Levi path crystals; rank-two finite type from
`Matrix.IsGeneralizedCartan.isFiniteCartan_of_mul_le_three`), `IsNormal.weylAction`
(`W →* Perm B`, `sᵢ ↦ Sᵢ`, unique by `eq_weylAction`, `coe_wt_weylAction`; [Kas] Thm. 11.1);
`Realization.isNormal_pathCrystal` (Levi restriction, `LeviMap.exists_leviHom_pathCrystal`) with
`weylAction_isNormal_pathCrystal` (`= pathWeylAction`); `IsNormal.sum`, `IsNormal.sigma`,
`IsNormal.tensor` (via Littelmann's decomposition of `B_J(ν₁) ⊗ B_J(ν₂)`). Any generalized
Cartan matrix, over `ℝ`; Kashiwara assumes symmetrizable data. Extensions beyond the M14
specification that remain open: the concrete `a`-chain description beyond the proved
dominant-orbit supplied-path scope.
Source-scope caution: the isomorphism theorem is proved for rational piecewise-linear paths
(finitely many pieces, rational vertices), not for all continuous dominant paths of the
repository's general interface.


Abstract (Kashiwara) crystals for a Cartan datum: morphisms, the tensor product rule (signature
rule), seminormal/normal crystals, Kashiwara's action of `W` on normal crystals; Littelmann's
path model: LS paths, root operators, the crystal `B(λ)` for `λ` dominant integral, and
`ch B(λ) = ch L(λ)` (via the Weyl–Kac formula of M8).

### M15. Quantum groups  `[x]`  ([Lus], [Jan], [HK])

Classical bridge done (`KacMoody/SerreAssociative*.lean`): the associative Serre algebra
`Matrix.SerreAssocAlgebra K A` (`FreeAlgebra K ι` modulo `Σ (-1)^r C(n,r) θᵢ^r θⱼ θᵢ^s`,
`n = 1 - aᵢⱼ`; equals `(-1)^n (ad θᵢ)^n θⱼ`) with `lift`/`hom_ext`;
`SerreAssocAlgebra.equivUniversalEnveloping : 𝒮 ≃ U(𝔫̂)` (any commutative ring);
`AuxLieAlgebra.fHom_mem_serreIdeal_iff`, `SerrePresentedAlgebra.serreLieAlgebraEquivRangeFHom`
(the Serre relations are the relations of `𝔫̂₋`, any GCM); for symmetrizable `A` (Gabber–Kac)
`KacMoodyAlgebra.serreAssocAlgebraEquiv : 𝒮 ≃ U(𝔫₋)` and the associative presentation of
target 2, `KacMoodyAlgebra.serreAssocQuotientEquiv : 𝒮 ⧸ Σ 𝒮 θᵢ^{nᵢ+1} ≃ L(Λ)`.
Quantum groups (`LieLean/Algebra/QuantumGroup/`; declarations in the namespace `LieLean.QuantumGroup`, the algebra itself is `LieLean.QuantumGroup R v`): `LusztigCartanDatum` (+ `ofSymmetrization`),
q-binomials (`QBinomial.lean`); Lusztig's `'f` (`LusztigF k I := FreeAlgebra k I`, `θ`,
`weightSpace`, skew derivations `rDeriv`/`lDeriv`, twisted coproduct `comul`), the form `form`
(`form_θ_θ`, `form_mul_right`, `form_θ_mul`, `isSymm_form`, `form_eq_zero_of_ne`), `radical`,
`Quotient` (= `f`), quantum Serre elements `serreElement`/`serreIdeal` with
`serreIdeal_le_radical` ([Lus] 1.4.3; `_ratFunc` over `ℚ(v)`); `QuantumGroup R v` (presentation,
`lift`), Hopf algebra (`instBialgebra`, `instHopfAlgebra`); triangular decomposition
`LieLean.QuantumGroup.triangularEquiv` (`U ≅ ('f ⊗ k[Y] ⊗ 'f)/W`), `plusHom_eq_zero_iff`
(`U^± ≅ 'f/J`), `zeroHom_injective`. Base change along a field extension `L / K`
(`QuantumGroup/BaseChange.lean`): `baseChangeEquiv : L ⊗_K U_K(v) ≃ U_L(v)` as `L`-algebras, with
`toBaseChange` compatible with `x ↦ x^±`, `ρ` and the conjugation weights; Lusztig's form on `'f`
commutes with the coefficient map (`LusztigF.form_mapCoeffs`, `LusztigF/MapCoeffs.lean`).
**Quantum Gabber–Kac** ([Lus] Thm. 33.1.3;
`QuantumGroup/GabberKac*.lean`): `LusztigF.radical_eq_serreIdeal_ratFunc` (over `ℚ(v)`),
`radical_eq_serreIdeal` (char-0 `k`, `v` transcendental), `toQuotient_eq_zero_iff_mem_serreIdeal`
(`f` is presented by the quantum Serre relations; with `plusHom_eq_zero_iff`, `f ≅ U^±`). Proof
(reconstructed): weight-by-weight dimension count over `ℚ[T^±]`, specializing at `T = v` and
`T = 1`; the lower bound comes from a quantum Shapovalov pairing built from Lusztig's skew
derivations, which at `T = 1` becomes the contravariant form of `L(Λ)`, combined with the
classical Gabber–Kac theorem via `serreAssocQuotientEquiv`. Modules (`QuantumGroup/{Weight,Sl2,
Verma,Integrable}.lean`, `Sl2/SimpleModule.lean`): weight spaces and their independence;
`U_q(sl₂)` identities (`E_mul_F_pow_sub`) and simple modules `Sl2.simpleRep` (irreducible);
quantum Verma modules `VermaModule.equivSerreQuotient : 'f/J ≃ M_q(Λ)`, weight spaces,
unique maximal submodule, `IrreducibleModule` (= `L_q(Λ)`, `isSimpleModule`); `IsIntegrable`,
`FPowQuotient.isIntegrable` (`L̃_q(Λ)`), `IrreducibleModule.isIntegrable` (Λ dominant). The
category `𝒪_int` (`QuantumGroup/CategoryOInt.lean`; [HK] Def. 3.2.3, `IsCategoryOInt`), maximal
weights (`IsCategoryOInt.exists_maximal`) and [HK] Cor. 3.4.8: an integrable highest weight module
of highest weight `Λ` has `Λ` dominant and is `≅ L_q(Λ)` (`nonempty_equiv_irreducibleModule_of_span`),
and every simple module in `𝒪_int` is `≅ L_q(Λ)`, `Λ` dominant
(`IsCategoryOInt.exists_nonempty_equiv_of_isSimpleModule`; `v` transcendental). [HK] Lemma 3.5.3
(`QuantumGroup/HighestWeightSplitting.lean`, `exists_isCompl_span_of_maximal`): in an integrable
module, the submodule generated by a nonzero vector of maximal weight `Λ` is `≅ L_q(Λ)` and has a
complement, through the `ρ`-twisted dual (`RhoDual`) and adjoints of contravariant pairings
(`adjointHom`). [HK] Thm. 3.5.4 (`QuantumGroup/CompleteReducibility.lean`): every module in
`𝒪_int` is semisimple (`IsCategoryOInt.isSemisimpleModule`) and `≅ ⊕ⱼ L_q(Λⱼ)` with all `Λⱼ`
dominant (`IsCategoryOInt.exists_linearEquiv_dfinsupp`), by HK's induction on the dimension of a
finite-dimensional `Eᵢ`- and `K_μ`-stable subspace; `𝒪_int` is closed under submodules
(`IsCategoryOInt.submodule`). Braid
action (`BraidAction*.lean`, Lusztig's `T''_{i,1}`): `rankOneBraidEquiv` (rank one), relations
(a)–(d) involving `i` and the mixed ones `braidEi_mul_braidFj_sub`.
`BraidAction/Isolated.lean` constructs `isolatedBraidEquiv` at an isolated Dynkin node in
arbitrary ambient rank, with an explicit two-sided inverse; `isolatedBraid_comp_comm` proves
commutation of these isolated-node braid maps. Only a nonzero parameter is required for this
bounded result. It also proves orthogonal-generator and mixed commutator identities directly
from the presentation. `BraidAction/Coupled.lean` proves the diagonal mixed commutator
`[Tᵢ(Eⱼ), Tᵢ(Fⱼ)]` for the existing candidate images at a directed edge `aᵢⱼ = -1`, with
the reflected toral right-hand side. The ambient rank and reverse entry `aⱼᵢ` are unrestricted;
the hypotheses explicitly require `v ≠ 0` and `vᵢ - vᵢ⁻¹ ≠ 0`. This is one genuine
coupled-node presentation relation, not a general braid automorphism.
`BraidAction/CoupledMixed.lean` also proves the fully coupled off-diagonal relation
`[braidEj i j, braidFj i l] = 0` for distinct `j,l` with `aᵢⱼ = aᵢₗ = -1`, under
the same parameter hypotheses; reverse entries and entries between `j,l` are unrestricted.
`BraidAction/CoupledSerre.lean` proves the transformed positive Serre relation for the
ordered pair of actual images `braidEi i`, `braidEj i j` when `aᵢⱼ = -1`, with
`[NeZero v]` and `vᵢ - vᵢ⁻¹ ≠ 0`; the reverse entry is unrestricted. This is one
ordered defining relation, not preservation of every Serre relation at that edge.
`BraidAction/CoupledSerreReverse.lean` proves the reverse positive ordered relation
when both directed Cartan entries are `-1`, with the correct parameter `vⱼ`;
the symmetrizer identity proves `dᵢ = dⱼ` rather than assuming it.
`BraidAction/CoupledSerreNegative{,Reverse}.lean` constructs the actual coefficient-linear
quantum Chevalley involution (`Eᵢ ↔ Fᵢ`, `K_μ ↦ K_{-μ}`), without a nonzero-parameter
premise. Its proved scalar factors on the braid candidates give both negative ordered
Serre relations: the forward one at a directed `-1` edge and the reverse one at a mutual
`-1` edge, with the same nonzero-parameter and denominator hypotheses as the positive results.
`BraidAction/A2.lean` assembles **all** defining relations into the actual quotient lift
`a2Braid` when the index type consists of exactly two distinct nodes with mutual Cartan
entries `-1`. It constructs `a2BraidInv` explicitly, proves both composition identities,
and obtains the genuine algebra equivalence `a2BraidEquiv`. The field and root-datum lattice
remain arbitrary; the parameter assumptions are `[NeZero v]` and `vᵢ - vᵢ⁻¹ ≠ 0`.
No faithful action, lattice separation or relation package is assumed. Its product-reversal
anti-involution works in arbitrary rank; its coupled automorphism theorem is specifically
rank-two A₂. `BraidAction/A2Relation.lean` proves the actual length-three relation
`Tᵢ Tⱼ Tᵢ = Tⱼ Tᵢ Tⱼ` for both quotient algebra homomorphisms and equivalences.
It checks every `E,F,K_μ` generator, including arbitrary lattice elements outside the
coroot span; equality of symmetrizer entries and the swapped denominator condition are
derived. It retains precisely the two-node, arbitrary-field/lattice hypotheses above.
`BraidAction/Star.lean` constructs actual `starBraidEquiv` at the centre of any simply-laced
star, including infinite stars: every other node is a mutual `-1` neighbour and distinct
leaves are orthogonal. It proves the missing neighbour commutation relations, all quotient
relations and both inverse identities. `a3MiddleBraidEquiv` is the explicit A₃ specialization.
The field and root-datum lattice remain arbitrary, but this argument additionally assumes
`vᵢ + vᵢ⁻¹ ≠ 0`, independently of `vᵢ - vᵢ⁻¹ ≠ 0`; necessity is not claimed. This is
not an automorphism theorem for arbitrary simply-laced graphs or a full A₃ braid action.
`BraidAction/PathSerre.lean` proves both ordered positive and negative transformed Serre
relations between a neighbour and an untouched non-neighbour joined along a three-vertex
path, in arbitrary ambient rank. These use the actual quotient and the outer node's
Serre parameter/degree; symmetrizer equality is derived where needed. The forward argument
assumes `vᵢ + vᵢ⁻¹ ≠ 0`, a bound on parameter generality that does not obstruct the generic
classical target. These close the connected mixed-pair cases needed beyond whole-star
graphs. `BraidAction/SimplyLaced.lean` now assembles the actual quotient automorphism
`simplyLacedBraidEquiv` and its explicit reversal-conjugate inverse, with both compositions
proved on every generator. Centre edges are zero or mutual simple edges, distinct centre
neighbours are orthogonal, and neighbour/non-neighbour edges are zero or mutual simple
edges; entries between two untouched nodes are unrestricted. These local hypotheses cover
classical finite-type simply-laced diagrams, without assuming finite rank or characteristic
zero. Both parameter sum and difference nonvanishing are explicit. Triangles through the
chosen node are not covered.
`BraidAction/SimplyLacedRelations.lean` proves orthogonal-node commutation and adjacent-node
length-three braid relations for these actual automorphisms and quotient homomorphisms.
Every extra `E,F` generator, common neighbours of orthogonal centres, and arbitrary `K_μ`
are included. Both centres retain their local Cartan and scalar hypotheses; there is no
two-node exhaustion, finite-rank, or coroot-span assumption.
`BraidAction/Artin.lean` packages the triangle-free simply-laced result as a genuine
`PresentedGroup` with length-two/three relators and no involution relations, universal lift
and uniqueness, and an actual `artinHom`/`artinAction` on the quantum quotient. Forward and
inverse generator formulas cover all `E,F,K_μ` and fix coefficients. Exponent sum proves
the abstract generators are not involutions; faithfulness of the quantum action is not
claimed. Rank, valency and toral lattice remain unrestricted, with both parameter sum and
difference conditions explicit. Higher braid lengths and triangle cases remain outside scope.
`BraidAction/DegreeTwo.lean` proves the actual diagonal mixed commutator for `aᵢⱼ = -2`,
both degree-two candidate expansions, and the symmetrizer-correct reflected toral exponent.
Ambient rank and the reverse Cartan entry are unrestricted; only `v ≠ 0`,
`qᵢ - qᵢ⁻¹ ≠ 0` and `qᵢ + qᵢ⁻¹ ≠ 0` are assumed, with no nonvanishing condition at `j`.
This is a higher-edge automorphism prerequisite, not the automorphism or length-four relation.
`BraidAction/HigherMixed.lean` proves actual coupled off-diagonal zero commutators at outgoing
entry pairs `(-2,-1)`, `(-1,-2)` and `(-2,-2)`. Only `v ≠ 0` is needed; reverse entries,
entries between target nodes, ambient rank and characteristic remain unrestricted.
At singular quantum factorials these are identities for the totalized candidates, not
automorphism assertions. No nonzero sum/difference or transformed-relation premise is assumed.
`BraidAction/HigherSerre.lean` proves the centre-first positive and negative cubic Serre
relations at directed `-2` edges, with the correct `qᵢ` parameter and Chevalley factor
`qᵢ⁻²` on the neighbor. Only `v ≠ 0` is required; no quantum sum/difference is cancelled.
The reverse entry and ambient rank remain unrestricted for those centre-first relations.
`BraidAction/HigherSerreReverse.lean` proves both neighbor-first quadratic relations at
mutual entries `(-2,-1)`, deriving `qⱼ = qᵢ²` from the symmetrizer. An explicit polynomial
certificate uses the original cubic and quadratic relations. Only `v ≠ 0` is required;
quantum sum/difference nonvanishing is not assumed. Higher degrees, other target pairs and
automorphism assembly remain separate.
`BraidAction/DoubleEdge.lean` constructs the genuine quotient automorphism at the outgoing
`-2` centre of an exact two-node `(-2,-1)` diagram, with explicit inverse generator formulas
and both composition identities. Its positive/negative neighbor recovery identities allow
arbitrary ambient rank and unrestricted reverse entry. The automorphism retains arbitrary
field and toral lattice, with `v ≠ 0` and centre quantum sum/difference nonzero.
`BraidAction/DoubleEdgeOther.lean` proves the simple-side neighbor-first cubic relations
in arbitrary ambient rank and constructs the other exact-two-node automorphism with its
explicit inverse and both compositions. Its centre difference nonvanishing is explicit
and follows from the first node's sum/difference hypotheses by the parameter-square identity.
`BraidAction/DoubleEdgeRelation.lean` proves the actual length-four equality for both published
quotient homomorphisms and algebra equivalences, checking all four Chevalley generators and
every toral lattice generator. Two normal-ordering certificates, Chevalley transport and the
proved inverse identities supply the generator equalities. The scope is exactly two distinct
nodes with entries `(-2,-1)`, arbitrary field and root-datum lattice, `v ≠ 0`, and short-node
quantum sum/difference nonzero; the other denominator follows from `qⱼ = qᵢ²`.
Connected double-edge constructions and named-family assembly are supplied below.
Triple-edge automorphisms and the length-six relation are supplied below.
`BraidAction/DoublePathSerre.lean` proves both ordered positive/negative transformed Serre
relations for a connected double-edge path, in arbitrary ambient rank. The forward relation
uses entries `aᵢⱼ=-2`, `aⱼᵢ=-1`, `aⱼₗ=-1`, `aᵢₗ=0`, derives `qⱼ=qᵢ²`, and explicitly
requires `(1+qᵢ⁻⁴)(1+qᵢ⁻²+qᵢ⁻⁴) ≠ 0`. The reverse relation only requires `v ≠ 0`,
`aᵢⱼ=-2`, `aₗⱼ=-1`, `aᵢₗ=0`. A degree-seven original-Serre certificate and the genuine
Chevalley involution prove the relations, not an assumed braid map. The extra forward scalar
condition bounds optional parameter generality, not the classical generic programme; necessity
is not claimed. These supply terminal double-node assembly prerequisites, not an assembled map.
`BraidAction/TerminalDouble.lean` assembles the actual quotient automorphism at a terminal
outgoing `-2` node, with explicit reversal-conjugate inverse and both compositions. Ambient rank
and toral lattice are arbitrary; all other centre edges vanish, and edges from its distinguished
neighbour to untouched nodes are zero or mutual simple. Untouched–untouched entries remain
unrestricted. The centre quantum sum/difference and forward path cyclotomic factor are explicitly
nonzero. This includes the terminal orientation of pinned Mathlib's literal `C n`, not the
nonterminal outgoing `-2` node in literal `B n` for `n ≥ 3`.
`BraidAction/TerminalDoubleOther.lean` constructs the opposite terminal `(-1,-2)` automorphism,
with explicit reversal-conjugate inverse and both compositions. A degree-five original-Serre
certificate proves the missing connected relation with the derived identity `qᵢ=qⱼ²`.
The centre quantum sum and difference are explicitly nonzero. Rank, toral lattice and
untouched–untouched entries remain unrestricted; next edges are zero or mutual simple.
This covers the literal B-chain terminal orientation, not its adjacent nonterminal double centre.
`BraidAction/NonterminalDouble.lean` constructs a genuine nonterminal double-edge
automorphism with explicit reversal-conjugate inverse and both compositions on every
generator, including all toral elements. An original-Serre degree-five certificate proves
commutation of the orthogonal outgoing degree-two and degree-one neighbour images.
Centre edges may be zero, mutual simple or either double orientation; distinct neighbours
are orthogonal, at most one centre entry is outgoing `-2`, and neighbour–untouched edges
are zero or mutual simple. Rank, toral lattice and untouched–untouched entries are unrestricted.
The parameter, centre quantum difference/sum, forward path factor and `qᵢ⁴+qᵢ²+1`
are explicitly nonzero. `BraidAction/HigherDoubleRelation.lean` proves the actual higher-rank
length-four equality for these quotient maps and algebra equivalences, including external
E/F generators attached to either side and every toral generator. Its `HigherDoubleData`
packages only the existing local graph/scalar hypotheses; external classification is derived,
and the symmetrizer gives `qⱼ=qᵢ²`. New original-Serre certificates handle both external sides,
with opposite-algebra transport for negative generators. The hypotheses admit the classical
B/C/F double-pair chains at generic parameters, without rank-two exhaustion or a toral
coroot-span restriction.
`BraidAction/OrthogonalGeneral.lean` proves length-two commutation for actual quotient
maps with the explicit Lusztig generator formulas, in arbitrary Cartan degrees and with
arbitrary common neighbours. Every E/F and toral generator is covered. This conditional
identity requires no parameter cancellation or map-existence assertion at exceptional
parameters. Published constructors instantiate it under their actual hypotheses and agree
on their overlap.
`BraidAction/NextEdge.lean` constructs the missing simple-centre map at `i--j==l`, with
all quotient relations, explicit reversal-conjugate inverse and both composition identities.
An original-Serre degree-seven certificate proves the forward cubic relation; the reverse
relation holds in every degree with independent parameters. Both E/F signs and every toral
generator are covered. Centre edges are zero or mutual simple, neighbours are orthogonal,
and forward neighbour-to-untouched entries are zero, -1 or -2 without an extra reverse bound.
The field, rank and torus are arbitrary, with explicit nonzero parameter and centre quantum
difference/sum and `qᵢ⁴+qᵢ²+1`. The actual map instantiates orthogonal commutation.
`BraidAction/ThreeLocalArtin.lean` proves length three including degree-two external
neighbours using an eight-context original-Serre certificate. It assembles actual compatible
automorphisms at every node satisfying `ThreeNextData ∨ HigherDoubleData`, proving all
length-two/three/four relations and the resulting algebra-automorphism-valued Artin action.
These hypotheses are graph/scalar data, not assumed maps or target relations. Every E/F
and arbitrary toral generator has the required formula; external unequal symmetrizers remain.
The new simple/double presentation imposes length three only for mutual -1 entries and no
involutions. `BraidAction/Families.lean` constructs the actual named actions for literal
pinned Mathlib Bₙ/Cₙ at every natural rank (including the rank-zero/one degeneracies) and F₄.
All graph fields and double-edge orientations are proved. Nonzero infinite-order parameters
discharge the local scalar restrictions over any field, retaining arbitrary compatible Cartan
data, positive symmetrizers and root-datum toral lattices. The named homomorphisms/actions
carry every E/F/K generator formula. Triple edges (`G₂`, including length six and the
named action `artinHom_G₂`) are treated separately below; unsupported local graphs and action faithfulness remain open; this is not
unrestricted symmetrizable assembly.
`BraidAction/TripleEdge.lean` and `TripleExpansion.lean` prove actual cubic candidate expansions,
the odd-degree Chevalley factor, and both centre-first quartic Serre relations. At entries
(-3,-1), symmetrizer compatibility derives qⱼ = qᵢ³; an explicit eleven-term certificate in
the original Serre relations proves both neighbor-first quadratic relations with the explicit
additional hypothesis qᵢ⁴ + 1 ≠ 0. This is a boundary of the reconstructed proof, not a
necessity claim. Ambient rank, compatible toral lattice and field characteristic remain
unrestricted. This file claims no G₂ automorphism or length-six action; the length-six relation
and the G₂ action are proved in `BraidAction/TripleEdgeRelation.lean` and
`BraidAction/TripleEdgeArtin.lean` (below).
`BraidAction/Diagonal.lean` proves the diagonal relation
`[Tᵢ(Eⱼ), Tᵢ(Fⱼ)] = (K_{sᵢ j̃} - K_{-sᵢ j̃})/(vⱼ - vⱼ⁻¹)` (`braidEj_mul_braidFj_sub`) for
**every** Cartan entry `aᵢⱼ`, in arbitrary ambient rank, assuming only `v ≠ 0`,
`vᵢ - vᵢ⁻¹ ≠ 0` and `[r]ᵢ! ≠ 0` (`r = -aᵢⱼ`); this includes the degree-three (G₂) case.
The proof (reconstructed, not taken from a source) writes `Tᵢ(Eⱼ)`, `Tᵢ(Fⱼ)` as iterated twisted
commutators `X r`, `Y r`, shows by a two-index induction that every `[X n, Y m]` (`n ≤ m`) is a
single monomial in `Fᵢ, K̃ᵢ^{±1}, K̃ⱼ^{±1}`, and evaluates the diagonal coefficient
`(-1)^r vᵢ^{-r} ([r]ᵢ!)²`; no Serre relation is used. The abstract computation
(`BraidDiagonal.Hyp.comm_self`) is stated for any algebra satisfying the relevant relations.
The same recursion gives `braidEj_commute_braidFj`: `[Tᵢ(Eⱼ), Tᵢ(Fₗ)] = 0` for distinct
`j, l ≠ i` and arbitrary Cartan entries, assuming only `v ≠ 0`. Thus relations (b)–(d) are
preserved by the candidate `Tᵢ` in every degree.
`BraidAction/Recovery.lean` proves, in every degree, that `Tᵢ` maps the reversal-conjugate
candidates for `Tᵢ⁻¹(Eⱼ)`, `Tᵢ⁻¹(Fⱼ)` back to `Eⱼ`, `Fⱼ` (`serreAux_braidEi_braidEj`,
`serreAux_braidFi_braidFj`), and the centre-first transformed Serre relations
`S_{1-aᵢⱼ}(Tᵢ Eᵢ, Tᵢ Eⱼ) = 0` for `E` and `F` (`qSerre_braidEi_braidEj`,
`qSerre_braidFi_braidFj`; only `v ≠ 0`, `vᵢ - vᵢ⁻¹ ≠ 0`). `BraidAction/General.lean` assembles
**`braidEquiv`**: for any node of any Cartan datum (arbitrary rank, field and root-datum lattice,
`v ≠ 0`, `vᵢ - vᵢ⁻¹ ≠ 0`, `[-aᵢⱼ]ᵢ! ≠ 0`), `Tᵢ` is an algebra automorphism with explicit
reversal-conjugate inverse as soon as the neighbor-first transformed Serre relations
`S(Tᵢ Eₗ, Tᵢ Eₘ) = 0`, `l ≠ i` (`TransformedSerre`) hold. `BraidAction/TripleEdgeBraid.lean`
instantiates it at the triple node of an exact `G₂` datum (`tripleEdgeBraidEquiv`, with the
extra `vᵢ⁴ + 1 ≠ 0` of `TripleEdge.lean`).
`BraidAction/NeighborSerreDegreeOne.lean` treats a node with `aᵢⱼ = -1` and arbitrary
`aⱼᵢ = -s` (arbitrary ambient rank): with `p = vⱼ`, `X = Tᵢ(Eⱼ)`, one has
`X Tᵢ(Eᵢ) - vᵢ⁻¹ Tᵢ(Eᵢ) X = Eⱼ`, so peeling the `p⁻ˢ` twisted commutator first gives
`S_{s+1}(X, Tᵢ Eᵢ) = serreAux p p s X Eⱼ` (`degreeOne_qSerre_braidEj_braidEi_eq_serreAux`),
a positive-part element; the negative relation follows by the Chevalley involution
(`degreeOne_qSerre_braidFj_braidFi`). For an exact two-node datum, `degreeOneBraidEquiv`
builds `Tᵢ` from `vᵢ - vᵢ⁻¹ ≠ 0` and the single `U⁺` identity `serreAux p p s X Eⱼ = 0`.
`BraidAction/TripleEdgeOther.lean` proves that identity for `s = 3` by a 23-term certificate
in the original Serre relations (`tripleEdgeOther_originalSerre_certificate`) and constructs
the automorphism at the other (long) node of `G₂` (`tripleEdgeOtherBraidEquiv`), with the
extra hypothesis `vᵢ² + 1 ≠ 0` (equivalently `p⁶ + 1 ≠ 0`) cancelled from the certificate;
necessity is not claimed. The identity is not proved for general `s` (it is the Serre relation
for `s = 1` and follows from the certificate of `DoubleEdgeOther.lean` for `s = 2`).
`BraidAction/GeneralRelations.lean`: `braidHom` has the generator formulas
(`braidHom_hasBraidGeneratorImages`), hence agrees with every earlier local construction
(`braidHom_eq`) and satisfies the constructor-independent length-two (`braidEquiv_comm`) and
simple-edge length-three (`braidEquiv_braid_three`) relations.
`BraidAction/NeighborSerreShort.lean` reduces, for arbitrary entries `r = -aᵢⱼ ≥ 1`,
`s = -aⱼᵢ`, the neighbor-first element `S_{s+1}(Tᵢ Eⱼ, Tᵢ Eᵢ)` to the positive-part element
`[r]!^{-(s+1)} [r] serreAux vⱼ vⱼ s (X r) (X (r-1))` (`twoNode_qSerre_braidEj_braidEi_eq`), and
proves the family `aⱼᵢ = -1` for every `aᵢⱼ` in arbitrary ambient rank
(`shortNode_qSerre_braidEj_braidEi`, `shortNode_qSerre_braidFj_braidFi`), assuming `v ≠ 0`,
`vᵢ - vᵢ⁻¹ ≠ 0` and `[2r-2, r-1]ᵢ ≠ 0`. The positive-part q-commutation
`X r X (r-1) = vᵢ^r X (r-1) X r` is obtained by applying the twisted derivation `ad Eᵢ`
`2r-2` times to `S₂(Eⱼ, Eᵢ)`, with Gaussian-binomial coefficients; the surviving scalar `α`
satisfies `α [r]ᵢ = [2r-2, r-1]ᵢ`. The extra hypothesis holds when `v` is not a root of unity
and for `r ≤ 2`; for `G₂` it is equivalent to `vᵢ⁴ + 1 ≠ 0` given `[3]ᵢ! ≠ 0`, and it cannot be
dropped from the positive-part identity (exact computation over `ℚ(ζ₈)`, not formalized: at
`vᵢ⁴ = -1` the element `X 3 X 2 - vᵢ³ X 2 X 3` is not in the Serre ideal of the free algebra).
`BraidAction/TwoNodeBraid.lean` assembles `shortNodeBraidEquiv` at the short node of any exact
two-node datum with `aⱼᵢ = -1` (uniformly `A₂`, `B₂`, `G₂` and the Kac–Moody pairs `(-r,-1)`),
with no extra hypothesis for `r ≤ 2` (`shortNodeBraidEquiv_of_negA_le_two`) or when `v` is not a
root of unity (`shortNodeBraidEquiv_of_not_root`); for `G₂` it is `tripleEdgeBraidEquiv`
(`shortNodeBraidEquiv_eq_tripleEdgeBraidEquiv`).
`BraidAction/NeighborSerreGeneral.lean` proves the neighbor-first relations for **every** pair
of Cartan entries `r = -aᵢⱼ`, `s = -aⱼᵢ` (`twoNode_qSerre_braidEj_braidEi`,
`twoNode_qSerre_braidFj_braidFi`, arbitrary ambient rank, including `aᵢⱼ = 0`), assuming `v ≠ 0`,
`vᵢ - vᵢ⁻¹ ≠ 0` and `[(s+1) r - 2]ᵢ! ≠ 0`. The positive-part identity
`serreAux vⱼ vⱼ s (X r) (X (r-1)) = 0` (`twoNode_serreAux_top`, abstractly
`TwoNode.serreAux_top_eq_zero`) comes from applying `ad Eᵢ` exactly `(s+1) r - 2` times to
`S_{s+1}(Eⱼ, Eᵢ)`: after the `s = 1` step, each further twisted commutator with `Eⱼ` is carried
to the same twisted commutator with `X r` (`TwoNode.dd_step`, via the Gaussian twisted Leibniz
rule `TwoNode.dd_mul`). The condition reduces to `[2r-2, r-1]ᵢ ≠ 0` for `s = 1` and `[s-1]ᵢ! ≠ 0`
for `r = 1`. `BraidAction/TwoNodeGeneral.lean` assembles `twoNodeBraidEquiv` at either node of
**every** exact two-node datum (both automorphisms for all rank-two Cartan data), with no
hypothesis beyond `v ≠ 0` when `v` is not a root of unity (`twoNodeBraidEquiv_of_not_root`); it
agrees by `rfl` with `shortNodeBraidEquiv`, `degreeOneBraidEquiv` (whose positive-part
hypothesis is now `degreeOne_serreAux_braidEj_eq_zero`) and `tripleEdgeOtherBraidEquiv`. In
higher rank, `TransformedSerre` still needs the pairs `(l, m)` of two nodes other than `i`.
`BraidAction/TripleEdgeRelation.lean` proves the **length-six `G₂` relation**
`Tᵢ Tⱼ Tᵢ Tⱼ Tᵢ Tⱼ = Tⱼ Tᵢ Tⱼ Tᵢ Tⱼ Tᵢ` for any algebra endomorphisms with Lusztig's generator
formulas at the two nodes of an exact two-node datum with entries `(-3,-1)`
(`HasBraidGeneratorImages.six_braid_of_triple_edge`), hence for `braidEquiv`
(`braidEquiv_braid_six_of_triple_edge`) and for `tripleEdgeBraidEquiv`,
`tripleEdgeOtherBraidEquiv` (`tripleEdgeBraidEquiv_braid_six`). The relation needs only `v ≠ 0`,
`vᵢ - vᵢ⁻¹ ≠ 0` and `[3]ᵢ! ≠ 0` (the named automorphisms keep their own extra hypotheses). The
proof reduces to the fixed-point identities `TⱼTᵢTⱼTᵢTⱼ(Eᵢ) = Eᵢ`, `TᵢTⱼTᵢTⱼTᵢ(Eⱼ) = Eⱼ` and their
`F` analogues, each obtained structurally from the lowering identities `Hyp.stepE`/`Hyp.stepF`
of the twisted-commutator family and the degree-one identity at the long node; no
normal-ordering certificate is used. Arbitrary field and root-datum lattice; the fixed-point
identities hold in arbitrary ambient rank.
`BraidAction/GeneralSerre.lean` proves the remaining transformed Serre relations, between two
distinct nodes `l, m ≠ i`: `S_{1-aₗₘ}(Tᵢ Eₗ, Tᵢ Eₘ) = 0` and the `F` analogue
(`outer_qSerre_braidEj_braidEj`, `outer_qSerre_braidFj_braidFj`), in arbitrary rank, assuming
only `v ≠ 0` and `[(1 - aₗₘ)(-aᵢₗ) + (-aᵢₘ)]ᵢ! ≠ 0`: the iteration lemma `TwoNode.dd_serreAux`,
started at `Z = Eₘ`, carries the original Serre element `S_{1-aₗₘ}(Eₗ, Eₘ)` by `ad Eᵢ` to a
nonzero multiple of `S_{1-aₗₘ}(X r, Y t)` (only the top term of the Leibniz expansion survives).
Hence `TransformedSerre` holds at every node of every Cartan datum under the explicit
q-factorial hypotheses `BraidSerreGeneric` (`transformedSerre_of_braidSerreGeneric`), and
**`braidEquivOfGeneric`** is Lusztig's `Tᵢ` as an algebra automorphism at any node of any Cartan
datum (arbitrary rank, field and root-datum lattice), with explicit reversal-conjugate inverse;
`braidEquivOfNotRoot` needs only `v ≠ 0` not a root of unity. The length-two and simple-edge
length-three relations of `GeneralRelations.lean` apply to it.
`BraidAction/TripleEdgeArtin.lean` packages the **`G₂` braid group action**: the Artin group
`TripleEdgeArtinGroup i j = ⟨i, j | ijijij = jijiji⟩` (no involution relators;
`generator_sq_ne_one`) acts on `U` by algebra automorphisms via `braidEquiv` at both nodes
(`tripleEdgeArtinHomOfBraid`), via the named `tripleEdgeBraidEquiv`/`tripleEdgeOtherBraidEquiv`
(`tripleEdgeArtinHom`), and, for `v` not a root of unity, via `twoNodeBraidEquiv_of_not_root`
(`tripleEdgeArtinHom_of_not_root`), with every E/F/K generator formula. For Mathlib's literal
`CartanMatrix.G₂` (node `0` short, `a₀₁ = -3`) `artinHom_G₂`/`artinAction_G₂` need only
`v ≠ 0` not a root of unity, over any field, compatible Cartan datum and root-datum lattice.
Faithfulness is not asserted.
**PBW bases, rank two** (`PBW/RankTwoA2.lean`, `PBW/RankTwoRootVectors.lean`; [Jan] 8.21–8.24,
[Lus] 40.1–40.2). For an exact two-node `A₂` datum, the ordered monomials
`Eᵢ^a Tᵢ(Eⱼ)^b Eⱼ^c` in the root vectors along `sᵢ sⱼ sᵢ` span `U⁺ = ⟨Eₗ⟩`
(`span_a2PBWMono`, only `v ≠ 0`) and, for `v` not a root of unity, are linearly independent
(`linearIndependent_a2PBWMono`), giving `a2PBWBasis`; `a2PBWMono_eq_rootVectors` and
`a2PBWBasis_apply_braidEquiv` identify the basis vectors with monomials in `Eᵢ`, `Tᵢ(Eⱼ)`,
`TᵢTⱼ(Eᵢ)` for the actual automorphisms. Proof (reconstructed): the straightening formulas are
realised as operators on `k[ℕ³]` satisfying the Serre relations, giving a representation of `'f`
that kills the Serre ideal and intertwines with left multiplication on the monomials; with
`plusHom_eq_zero_iff` (`U⁺ ≅ 'f ⧸ J`) this gives independence, without the form or a dimension
count. For `A₁ × A₁`, `A₂`, `B₂` and `G₂` every root vector `Tᵢ₁⋯Tᵢₖ₋₁(Eᵢₖ)` along the
alternating reduced word of `w₀` lies in `U⁺`, with explicit formulas in the twisted commutators
`X n` (`a1a1_rootVector_two`, `a2_rootVectors_mem_adjoin`, `b2_rootVectors_mem_adjoin`,
`g2_rootVectors_mem_adjoin`); the `B₂` fixed point `TᵢTⱼTᵢ(Eⱼ) = Eⱼ` (`b2_rootVector_four`) is
obtained structurally from the lowering identities. `PBW/RankTwoB2.lean` does the same for `B₂`
(`aᵢⱼ = -2`, `aⱼᵢ = -1`): the ordered monomials `Eᵢ^A Tᵢ(Eⱼ)^B (TᵢTⱼEᵢ)^C Eⱼ^D` span `U⁺`
(`span_b2PBWMono`, `vᵢ - vᵢ⁻¹ ≠ 0`, `[2]ᵢ! ≠ 0`) and are independent for `v` not a root of unity
(`linearIndependent_b2PBWMono`, `b2PBWBasis`, `b2PBWBasis_apply_braidEquiv`), via the
straightening relations `f x = x f - (p-1) y²`, `y x = p⁻¹ x y` (`B2PBW.Rel`) and operators on
`k[ℕ⁴]`. **Root vectors in arbitrary rank** (`PBW/RootVectors.lean`,
`PBW/RootVectorsQuantum.lean`, `GroupTheory/Coxeter/RankTwoParabolic.lean`; [Jan] 8.20–8.21,
[Lus] Lemma 40.1.2, Prop. 40.1.3): for `T_w = cs.braidLift Tᵢ` (Matsumoto) with
`Tᵢ = braidEquivOfGeneric` and any Coxeter group `W` with the Coxeter matrix of `D` (e.g. the Weyl
group of a realization), if `ℓ(w sᵢ) > ℓ(w)` then `T_w(Eᵢ) ∈ U⁺` (`braidLift_E_mem_adjoin`) and
`T_w(Eᵢ) = Eⱼ` when `w sᵢ = sⱼ w` (`braidLift_E_eq`); hence the root vectors
`T_{i₁}⋯T_{iₙ₋₁}(E_{iₙ})` along every reduced word lie in `U⁺`
(`rootVector_mem_adjoin_of_isReduced`), in particular along reduced words of `w₀`
(`exists_longestElement_rootVectors_mem_adjoin(_of_isFiniteCartan)`), with `_of_not_root` versions.
Hypotheses: those of `braidArtinHom`, for every Cartan datum ([Lus] 40.1.3). The proof (reconstructed) is an abstract induction on `ℓ(w)` for any braid-liftable
family of algebra automorphisms (`CoxeterSystem.braidLift_apply_mem_adjoin`),
through `w = w' u`, `w' ∈ W^{i,k}`, `u` alternating in `W_{i,k}`, reduced to the rank-two
property `CoxeterMatrix.RankTwoRootProperty` (`rankTwoRootProperty_braidEquivOfGeneric`, from the
`A₁ × A₁`, `A₂`, `B₂`, `G₂` computations in both orientations, and for `aᵢⱼ aⱼᵢ ≥ 4` from
`PBW/RankTwoInfinite.lean`: [Lus] Lemma 40.1.1 for `h(i,j) = ∞`,
`alternatingWord_prod_E_mem_adjoin_of_four_le`, following Lusztig's proof with the twisted
commutators `X n` and the lowering identity `exists_map_rankTwoXm`, cf. [Lus] 37.2.5). In finite type the diagram hypotheses are
derived from `Matrix.IsFiniteCartan` (`_of_isFiniteCartan`, via
`Matrix.IsFiniteCartan.braidOuterCondition` below). **Dimensions of `U⁺_ν`**
(`PBW/WeightDimension.lean`, `PBW/KostantDimension.lean`; [Lus] 33.1.3, [Kac] (9.7.2)):
for `v` transcendental over `ℚ`, `dim U⁺_ν = K(ν)`, Kostant's partition function for any
realization of the Cartan matrix over any field of characteristic zero
(`finrank_plusWeightSpace_eq_kostantPartition'`, `U⁺_ν = plusWeightSpace`, the image of the
words of weight `ν`). Proof: the quantum Gabber–Kac dimension count now also gives
`dim J_ν = dim Z_ν` (`LusztigF.mem_serreSpan_of_mem_radical_and_finrank_serreSpan`, `Z_ν` the
classical Serre products), and classically `K(ν) + dim Z_ν = #{words of weight ν}` through
`y ↦ y(f) v_Λ ∈ M(Λ)` and `𝒮 ≅ U(𝔫₋)` (`LusztigF.kostantPartition_add_finrank_serreSpan`,
`finrank_serreSpan_one`: field independence). Hence a family of `K(ν)` elements of `U⁺_ν` is
linearly independent iff it spans (`linearIndependent_iff_span_eq_plusWeightSpace`). The
finite-type root weights, longest-word positive-root enumeration and actual monomial independence
are now proved. `PBW/GenericBasis.lean` combines these with natural-degree Kostant counting to
prove degreewise and global spanning and construct the genuine ordered-monomial basis of `U⁺`
at a transcendental parameter in characteristic zero. This includes type `G₂` under those
parameter hypotheses, without a separate six-variable operator model. Spanning and bases at
arbitrary non-root-of-unity parameters are proved by straightening (see `PBW/FiniteTypeSpan`
below). Canonical bases are constructed by the global-basis route (Kashiwara's §7 induction,
then Lusztig's Ch. 14 comparison) in every rank; see "Global basis of `f`" under "Status and
open threads".
`BraidAction/BraidRelationsGeneral.lean`, `BraidAction/DoubleEdgeGeneral.lean` and
`BraidAction/GeneralArtin.lean` prove braid relations for the general `Tᵢ` in arbitrary rank:
length three at a simple edge when no third node meets both ends, with arbitrary Cartan entries
at the third nodes (`braidEquiv_braid_three_outer`; the outer-node identity
`(ad_b)ʳ (ad_a)ʳ z = [r]! (ad_c)ʳ z`, `TwoNode.three_outer_core`, comes from the Gaussian Leibniz
rule); length four at a `(-2, -1)` edge when each third node `l` has
`(aᵢₗ, aⱼₗ) ∈ {(0,0), (-1,0), (0,-1)}` (`braidEquiv_braid_four`; the constructor-specific
argument of `DoubleEdgeRelation`/`HigherDoubleRelation` transferred to `braidHom`/`braidInvHom`);
length six at a `(-3, -1)` edge with orthogonal third nodes
(`braidEquiv_braid_six_of_orthogonal`). `GroupTheory/Coxeter/ArtinGroup.lean` defines the Artin
group `M.ArtinGroup` of a Coxeter matrix (presented group, `artinLift`), and
**`braidArtinHom`** gives the action `σᵢ ↦ Tᵢ` of the Artin group of
`D.cartanMatrix.coxeterMatrix` on `U` for every Cartan datum satisfying
`LusztigCartanDatum.BraidOuterCondition` (all finite types, see below; any rank), via
`isBraidLiftable_braidEquivOfGeneric` (so Matsumoto's `braidLift` also gives `T_w`); for `v` not a
root of unity, `braidArtinHomOfNotRoot` (`ModuleSymmetry/Braid.lean`) needs no condition at all.
`BraidAction/TriangleRelation.lean` adds triangles: at a simple edge, a third node `l` with
`aᵢₗ = aⱼₗ = -1` (entries `aₗᵢ`, `aₗⱼ` arbitrary) satisfies `TᵢTⱼTᵢ(Eₗ) = TⱼTᵢTⱼ(Eₗ)` and the `F`
analogue (`HasBraidGeneratorImages.three_E_triangle`, `_F_triangle`, from the rank-three
identities `triangle_core_E`/`_F`: an explicit ten-term certificate in the quadratic Serre
relations, assuming `vᵢ + vᵢ⁻¹ ≠ 0`), hence `braidEquiv_braid_three_triangle`;
`BraidOuterCondition.simple` now allows these triangles. `LinearAlgebra/Matrix/Cartan/
BraidOuter.lean` states the condition for a matrix (`Matrix.BraidOuterCondition`) and proves it
for Mathlib's `CartanMatrix.A n`, `B n`, `C n`, `D n`, `E n` (every `n`), `F₄`, `G₂` and every
simply-laced matrix; `BraidAction/FiniteTypeArtin.lean` gives the named actions
`braidArtinHom_A`, ..., `braidArtinHom_G₂` of `(CartanMatrix.X).coxeterMatrix.ArtinGroup` and
`braidArtinHomOfSimplyLaced` (e.g. affine `Ãₙ`, `n ≥ 2`), for `v` not a root of unity, agreeing on
generators with `artinHom_B`, `artinHom_C`, `artinHom_F₄`, `artinHom_G₂`.
`LinearAlgebra/Matrix/Cartan/FiniteRankTwo.lean` derives the diagram facts from positive
definiteness of `diag(d) A` (not from the classification): `aᵢⱼ aⱼᵢ ≤ 3` (`mul_le_three`),
positive principal `3 × 3` minors (`det_three_pos`), no triangles
(`eq_zero_or_eq_zero_of_ne_zero`), `aᵢⱼ aⱼᵢ + aᵢₗ aₗᵢ ≤ 3` at a node with non-adjacent neighbours
(`mul_add_mul_le_three`), hence `Matrix.IsFiniteCartan.braidOuterCondition`; so
`BraidAction/FiniteCartanArtin.lean` gives the Artin action `braidArtinHomOfIsFiniteCartan` for
every Cartan datum of finite type with no diagram hypothesis
(`LusztigCartanDatum.braidOuterCondition_of_isFiniteCartan`).
Module symmetries, rank one (`QuantumGroup/QBinomialSeries.lean`,
`QuantumGroup/ModuleSymmetry/{Strings,Rank1}.lean`; [Lus] 5.1–5.2): `q`-binomial generating
series and the two sum identities behind [Lus] 5.2.2; integrable `U_q(𝔰𝔩₂)`-modules as an
abstract structure `IntegrableSl2` (graded `E, F`, `EF - FE = [n]`, locally nilpotent;
[Lus] 5.1.1), spanning of each weight space by vectors `F^{(j)} η` with `η` primitive
(`IntegrableSl2.mem_strings`, replacing the Casimir decomposition of [Lus] 5.1.3); Lusztig's
`T''_{t}` (`IntegrableSl2.T`, for `t` with `[n, j]_t = [n, j]_q`, e.g. `t = q^{±1}`), its string
formula `T_dF_of_primitive`, `T'_{t⁻¹} T''_t = T''_t T'_{t⁻¹} = 1` (`symmEquiv`, [Lus] 5.2.3(a)),
`T''_t = (-t)ⁿ T'_t` on `Mⁿ` ([Lus] 5.2.3(b)), `T(E m) = -t^{-n} F T(m)`,
`T(F m) = -t^{n-2} E T(m)` (`T_E`, `T_F`), `T(Mⁿ) ⊆ M⁻ⁿ` and naturality (`map_T`), for `q`
nonzero and not a root of unity. Compatibility with `U` (`QuantumGroup/ModuleSymmetry/{Rank1Formula,Integrable}.lean`):
for an integrable `U`-module `M` (`v` not a root of unity) and a node `i`, `M` with `Eᵢ`, `Fᵢ`
and the grading by `⟨i, ·⟩` is an `IntegrableSl2` (`nodeSl2`); its `T''` maps `M^Λ` to `M^{sᵢΛ}`
(`nodeSl2_T_mem_weightSpace`) and satisfies `Tᵢ(u m) = Tᵢ(u) Tᵢ(m)` for every algebra
endomorphism `Tᵢ` of `U` with Lusztig's generator formulas (`nodeSl2_T_smul`; [Lus] 37.1.2,
[Jan] 8.13). For `Eⱼ` the identity is stable under `Fᵢ`, and on primitive vectors it reduces to
the rank-one formula `T = (-1)^p vᵢ^p Σ_s (-1)^s vᵢ^{-s} E^{(r-s)} F^{(p-s)}` on short strings
(`IntegrableSl2.T_eq_psi_of_mem`, again from the `QBinomialSeries` identity), not Jantzen's
computation; `Fⱼ` is the flipped case. `QuantumGroup/ModuleSymmetry/RankTwo.lean`: the braid relations
of lengths 2, 3, 4, 6 for these operators on every integrable module, for any pair of nodes with
`aᵢⱼ aⱼᵢ ≤ 3` and no condition on the other nodes (`nodeSl2_T_comm`, `nodeSl2_T_braid_three`,
`nodeSl2_T_braid_four`, `nodeSl2_T_braid_six`), by conjugation: the common word `W` of length
`mᵢⱼ - 1` is a morphism between the rank-one structures at the two nodes (`nodeSl2_T_conj`).
`QuantumGroup/Faithful.lean`: if `⟨i, Λ⟩` can be made arbitrarily large, an element of `U⁻`
(resp. `U⁺`) acting as zero on all `L̃_q(Λ)` (resp. their twists by the Chevalley involution,
`ChevalleyTwist`) is zero (`minusHom_eq_zero_of_forall_smul_eq_zero`,
`plusHom_eq_zero_of_forall_smul_eq_zero`; no `X`-regularity needed), via the grading of the Serre
ideal (`LusztigF.weightProj_mem_serreIdeal`) and
`Σᵢ U Fᵢ^{⟨i,Λ⟩+1} v_Λ ⊆ ('f_{high})⁻ v_Λ` (`VermaModule.fPowSubmodule_le_map_toVerma`).
**Braid relations for every Cartan datum** (`QuantumGroup/RootDatumHom.lean`,
`QuantumGroup/ModuleSymmetry/Braid.lean`; [Lus] 39.4.3): for `v ≠ 0` not a root of unity, over
any field and root datum, `isBraidLiftable_braidEquivOfNotRoot` (the `Tᵢ` satisfy all braid
relations of `D.cartanMatrix.coxeterMatrix`, no condition on the diagram) and the Artin-group
action `braidArtinHomOfNotRoot`. On `Eᵢ, Eⱼ, Fᵢ, Fⱼ, K_μ` these are the rank-two computations
above (`wordProd_pair`). For a third node `l`, both `X(E_l)`, `Y(E_l)` lie in `U⁺`
(`alternatingWord_apply_mem_adjoin`, rank-two root vector property `pairRoot_mem`), their
difference acts as zero on every integrable module (`wordT_smul`, `wordT_braid`), hence vanishes
by `plusHom_eq_zero_of_forall_smul_eq_zero` for the root datum `freeCoroot R` (free coroots) and
then for `R` along `mapHom (freeCorootHom R)` (morphisms of root data intertwine the `Tᵢ`,
`mapHom_comp_of_hasBraidGeneratorImages`) (`wordProd_E_outer`); `F_l` follows from
`ω Tᵢ ω D_ζ = D_ζ Tᵢ`, `ζᵢ = -vᵢ` (`chevalley_comp_comp_diagHom`, `wordProd_F_outer`). Our own
argument (Lusztig uses quantum Verma identities and complete reducibility).
API change: `braidArtinHomOfNotRoot R hD hv'` (in `GeneralArtin`) → `braidArtinHomOfNotRoot R hv'`.
**Divided powers** (`QuantumGroup/ModuleSymmetry/DividedPowers.lean`; [Lus] 37.1.3): for `v ≠ 0`
not a root of unity, any field and root datum, `Tᵢ(Eⱼ^{(n)}) = Σ_{r+s=an} (-1)^r vᵢ^{-r} Eᵢ^{(s)}
Eⱼ^{(n)} Eᵢ^{(r)}`, the analogue for `Fⱼ^{(n)}`, `Tᵢ(Eᵢ^{(n)}) = (-1)^n vᵢ^{-n(n-1)} Fᵢ^{(n)} K̃_{ni}`,
`Tᵢ(Fᵢ^{(n)}) = (-1)^n vᵢ^{n(n-1)} K̃_{-ni} Eᵢ^{(n)}` and the formulas for `Tᵢ⁻¹ = T'_{i,-1}`
(`braidEquivOfNotRoot_qDivPow_E_ne`, `_F_ne`, `_E_self`, `_F_self`, `braidEquivOfNotRoot_symm_*`).
The `Eⱼ^{(n)}` formula is proved on `i`-lowest vectors of integrable modules (higher-order Serre
vanishing from the ordinary Serre relation and the rank-one formula `T_eq_psi_of_mem`), which
detect `U⁺` (`plusHom_eq_zero_of_smul_lowest`); our argument.
**Modified quantum group** (`QuantumGroup/Modified/Basic.lean`; [Lus] 23.1, 41.1.1): `Modified R v`
(`U̇ = ⊕ ₗU_λ''`, a non-unital `k`-algebra, `v ≠ 0`), with `ₗU_λ'' = U_{λ'-λ''}/N(λ',λ'')` built from
the torus-conjugation weight space (`adWeightSpace`) and the relations
`(K_μ - v^{⟨μ,λ'⟩})u`, `u(K_μ - v^{⟨μ,λ''⟩})`; `Modified.elt` (`π_{λ',λ''}`), `Modified.one`
(`1_λ`), `elt_mul_elt`, `one_mul_one_self`, `one_mul_one_of_ne`, `elt_K_mul`, `elt_mul_K`;
automorphisms induced by pairs `(φ, σ)` with `φ(K_μ) = K_{σμ}` (`Modified.torusAut`,
`Modified.mapHom`, multiplicative: `mapHom_mul`); Lusztig's `Tᵢ` on `U̇` (`Modified.braid`,
`braid_elt`, `braid_one`: `Tᵢ(1_λ) = 1_{sᵢλ}`, inverse `braid_symm_elt` from `T'_{i,-1}`), the
braid relations `Modified.isBraidLiftable_braid` and the Artin-group action
`Modified.braidArtinHom` (`braidArtinHom_mul`), for every Cartan datum and `v ≠ 0` not a root of
unity. Comparison with Lusztig's definition (`QuantumGroup/Modified/Quotient.lean`; [Lus] 23.1.1 (a),
23.1.2): `U = ⊕_χ U_χ` (`isInternal_adWeightSpace`), the weights `χ ≠ λ' - λ''` lie in Lusztig's
relations `Σ (K_μ - v^{⟨μ,λ'⟩})U + Σ U(K_μ - v^{⟨μ,λ''⟩})` (`mem_lusztigRel_of_ne`), and
`Modified.compEquivLusztig : ₗU_λ'' ≃ U ⧸ lusztigRel λ' λ''` (induced by the inclusion), for `v ≠ 0`
not a root of unity.
Commutation formulas ([Lus] 23.1.3; `QuantumGroup/Modified/Commutation.lean`): Gaussian binomials
`qBinomZ` with integer top ([Lus] 1.3.1), [Lus] 3.1.9 on weight vectors of arbitrary `U`-modules
(`qDivPow_E_smul_qDivPow_F_smul`), and in `U̇` `Eᵢ^{(N)} Fᵢ^{(M)} 1_λ = Σ_t [⟨i,λ⟩+N-M; t]ᵢ
Fᵢ^{(M-t)} Eᵢ^{(N-t)} 1_λ` (`Modified.dE_mul_dF`), its `F`/`E` analogue (`Modified.dF_mul_dE`) and
`Modified.dE_mul_dF_of_ne`, for `v ≠ 0` not a root of unity.
**`𝒜`-form and change of rings** (`QuantumGroup/Modified/IntegralForm.lean`; [Lus] 23.2.2, 41.1.2,
41.1.8): over `ℚ(v)`, `𝒜 = ℤ[v, v⁻¹]`, `Modified.aForm` (`𝒜U̇`, the `𝒜`-subalgebra generated by the
`1_λ`, `Eᵢ^{(n)} 1_λ`, `Fᵢ^{(n)} 1_λ`; Lusztig's span descriptions are proved in
`QuantumGroup/Modified/Triangular.lean`, see below);
`braid_mem_aForm`, `braid_symm_mem_aForm` (the `Tᵢ^{±1}` preserve `𝒜U̇`, from the divided-power
formulas); `Modified.braidA` with braid relations `isBraidLiftable_braidA`; for any `𝒜`-algebra `S`
(e.g. a field with `v` a root of unity), `_S U̇ = S ⊗_𝒜 𝒜U̇` with `Modified.braidR S i`
(multiplicative, `braidR_mul`; inverse from `T'_{i,-1}`, `braidR_symm_tmul`), the braid relations
`isBraidLiftable_braidR` and the Artin group action `braidArtinHomR` ([Lus] 41.1.8, by reduction to
`ℚ(v)` and change of rings).
**Triangular description of `𝒜U̇`** (`QuantumGroup/Modified/Triangular.lean`; [Lus] 1.3.1, 23.2.2):
`isLaurent_qBinomZ` (`[m; t]ᵢ ∈ 𝒜` for `m ∈ ℤ`, [Lus] 1.3.1 (d)); monomials `ePow w`, `fPow w` in
divided powers; `Modified.aForm_eq_aFormFE`, `Modified.aForm_eq_aFormEF`, `aFormFE_eq_aFormEF`
([Lus] 23.2.2 (a), (c): `𝒜U̇` is the `𝒜`-span of the `F_w 1_λ E_{w'}` and of the `E_w 1_λ F_{w'}`,
i.e. of the `x⁻ 1_λ x'⁺` and of the `x⁺ 1_λ x'⁻`, `x, x' ∈ 𝒜f`). Proof: every product of divided
powers is reduced to normal form modulo the left ideal `Σ_μ U(K_μ - v^{⟨μ,λ⟩})` with the
commutation formula ([Lus] 23.1.3) and integral coefficients; the other order via the Chevalley
involution on `U̇` (`Modified.omegaAut`).
**Integral root vectors** (`QuantumGroup/Modified/RootVectors.lean`; [Lus] 41.1.3): the map
`Modified.Theta ζ : U̇ → U` (`Θ_ζ(y⁻ x⁺ 1_ζ) = ε(y) x⁺`, zero on the components `ₗU_λ''`, `λ'' ≠ ζ`,
from the triangular decomposition, any field, `v` not a root of unity); `𝒜U⁺ = Modified.aPlus`;
`Modified.mem_aPlus_of_elt_mem_aForm` (`x⁺ 1_ζ ∈ 𝒜U̇ ⇒ x⁺ ∈ 𝒜U⁺`); [Lus] 41.1.3 (a) for `e = 1`
(`Modified.list_braid_qDivPow_E_mem_aPlus`: `T''_{i₁,1} ⋯ T''_{iₙ₋₁,1}(E_{iₙ}^{(t)}) ∈ 𝒜U⁺` for
`s_{i₁} ⋯ s_{iₙ}` reduced) and (b) for `e = -1` (`Modified.list_braid_symm_qDivPow_E_mem_aPlus`, via
`σ T''_{i,1} σ = T'_{i,-1}`, [Lus] 37.2.4), for every Cartan datum.
**The anti-automorphism `ρ̄`** (`QuantumGroup/RhoBar.lean`; [Lus] 26.1.1): `rhoBar R v`, the linear
anti-automorphism of `U` with `ρ̄(Eᵢ) = vᵢ⁻¹ K̃ᵢ⁻¹ Fᵢ`, `ρ̄(Fᵢ) = vᵢ⁻¹ K̃ᵢ Eᵢ`, `ρ̄(K_μ) = K_μ`
(`rhoBar_mul`, involution `rhoBar_rhoBar`), for `v ≠ 0`.
**The bilinear form on `U̇`** (`QuantumGroup/Modified/LeftModule.lean`, `FormFunctional.lean`,
`Form.lean`; [Lus] 26.1.2, issue #160): the left action `Modified.leftAct` of `U` on `U̇`
(`u π_{λ',λ''}(t) = π_{λ'+χ,λ''}(ut)` for `u ∈ U_χ`, [Lus] 23.1.3); `formFunctional ζ : U → k`
(`P_ζ(z) = (1_ζ, z 1_ζ)`, built from the triangular decomposition, with
`P_ζ(ρ(x⁻) y⁻ K_μ) = v^{⟨μ,ζ⟩}(x, y)`, using `ρ(θ_w⁻) = v^{-(ν·ν)/2} θ_{σ(w)}⁺ K̃_ν⁻¹`);
`Modified.form`, with (a) `form_one_mul_mul_one_eq_zero`, (b) `form_leftAct_left`
(`(u x, y) = (x, ρ(u) y)`, `ρ` of [Lus] 19.1.1),
(c) `form_minusHom_leftAct_one`, (d) `form_comm` and uniqueness `eq_form`, over any field with
`v ≠ 0` not a root of unity. [Lus] 26.1.3 (`QuantumGroup/Modified/RightModule.lean`,
`FormRight.lean`): the right action `Modified.rightAct` (`π_{λ',λ''}(t) u = π_{λ',λ''-χ}(tu)`)
and `form_rightAct_left` (`(x u, y) = (x, y ρ̄(u))`), via `formFunctional_rho_E_mul`
(`P_{ζ-αᵢ}(ρ(Eᵢ) u) = P_ζ(u ρ̄(Eᵢ))`, from [Lus] 1.2.13 (a) and 3.1.6). [Lus] 26.1.4
(`QuantumGroup/Modified/FormSigma.lean`): `Modified.sigma` (`σ : U̇ → U̇`,
`π_{λ',λ''}(u) ↦ π_{-λ'',-λ'}(σ u)`, [Lus] 23.1.6; `sigma_leftAct`: `σ(u x) = σ(x) σ(u)`),
`braidReversal_rho` (`σ ρ = ρ̄ σ`) and `form_sigma_sigma` (`(σ x, σ y) = (x, y)`). [Lus] 26.1.5
(`QuantumGroup/Modified/FormPlus.lean`): `form_plusHom_leftAct_one` (`(x⁺ 1_λ, x'⁺ 1_λ) = (x, x')`),
via `formFunctional_braidReversal` (`P_{-λ}(σ z) = P_λ(z)` on `U_0`) and `rho_plusHom_monomial`.
[Lus] 26.1.6 (`QuantumGroup/Modified/FormOmega.lean`): `form_map_chevalleyAut`
(`(ω x, ω y) = (x, y)` for `ω = Modified.map (chevalleyAut R v)`, [Lus] 23.1.6), via
`chevalley_rho` (`ω ρ = ρ ω`) and `map_leftAct`. Elementary identities for `u 1_λ`
(`QuantumGroup/Modified/LeftActOne.lean`): `leftActOne`, `leftAct_mul_right` (`u (x y) = (u x) y`),
`leftActOne_mul_leftActOne`, `form_one_mul` (`(1_ν x, y) = (x, 1_ν y)`), `one_mul_leftAct_rho_E`,
`one_mul_leftAct_rho_F`; `F_mem_adWeightSpace`, `pow_mem_adWeightSpace` and
`list_prod_E_mem_adWeightSpace`, `list_prod_F_mem_adWeightSpace` for every parameter `v`. [Lus] 26.2.2
(`QuantumGroup/Modified/FormLimit.lean`): `IrreducibleModule.isContravariant_tensorForm` (the form
`(x ⊗ x', y ⊗ y') = (x, y)_Λ (x', y')_{Λ'}` on `ʷL_q(Λ) ⊗ L_q(Λ')`, `ʷ` the twist by `ω`, is
`ρ`-contravariant; `X`-regular root data, where Lusztig assumes `Y`-regular), via
`ChevalleyTwist.isContravariant_form`. [Lus] 26.2.3:
`IrreducibleModule.tendstoAtInfinity_tensorForm` (`(x(ξ_{-Λ} ⊗ η_{Λ'}), y(ξ_{-Λ} ⊗ η_{Λ'})) → (x, y)`
for `x = u 1_ζ`, `y = u' 1_ζ`, as `Λ → ∞` with `Λ' = ζ + Λ`; `ϖ`-adic limits `TendstoAtInfinity`,
`k = A[ϖ⁻¹]`, `ϖ ↦ v⁻¹`), from 26.2.2, 26.1.2 (b), (c) and 19.3.7
(`IrreducibleModule.exists_form_minusHom_sub_mem`, below).
Extension of scalars (`LinearAlgebra/BilinearForm/TensorProduct.lean`, towards transferring
[Lus] 26.3.1 from `ℚ(v)` to larger fields): a left-nondegenerate form stays left-nondegenerate after
base change to any commutative algebra over the field (`LinearMap.BilinForm.eq_zero_of_baseChange_tmul_one_eq_zero`,
`eq_zero_of_baseChange_equiv`). `QuantumGroup/Modified/BaseChange.lean`: for a field extension
`L / K`, `Modified.baseChangeEquiv : L ⊗_K U̇_K ≃ U̇_L` (via the triangular bases of 23.2.1 (b)),
`Modified.form_baseChangeEquiv` (the form on `U̇_L` is the base change of the form on `U̇_K`, by
the uniqueness in 26.1.2), `Modified.form_nondegenerate_of_baseChange` and
`Modified.form_nondegenerate_of_transcendental` (nondegeneracy over `ℚ(v)` implies nondegeneracy
over any characteristic-zero field at any parameter transcendental over `ℚ`, e.g. `X⁻¹`, `(tX)⁻¹`
with `t² = -1` in an algebraic closure of `ℚ(X)`: `transcendental_inv_X`,
`transcendental_inv_mul_X`). Nondegeneracy over `ℚ(v)` itself follows from [Lus] 26.3.1 (a)
(`Modified.eq_zero_of_forall_form_eq_zero`, `R.IsXRegular` and `hY`; see the global-basis thread
below).
**The symmetries `T'_{i,1}`, `T''_{i,-1}`** (`QuantumGroup/ModuleSymmetry/Symmetries.lean`,
`QuantumGroup/Modified/Symmetries.lean`; [Lus] 37.1–37.2, 41.1.1–41.1.3): `braidPrimeEquiv R hv i`
(`T'_{i,1} = ω Tᵢ ω`, [Lus] 37.2.4) and its inverse `T''_{i,-1}`, with Lusztig's values on all
divided powers and on `K_μ` (37.1.3: `braidPrimeEquiv_qDivPow_E_self`, ...,
`braidPrimeEquiv_symm_K`); `T''_{i,1} = T'_{i,1} ∘ D_{cᵢ}` for the diagonal automorphism with
`cᵢⱼ = (-vᵢ)^{⟨i,j'⟩}` (`braidEquivOfNotRoot_eq_braidPrimeEquiv_diagHom`, the last formula of 37.2.4),
`D_c Tⱼ = Tⱼ D_{sⱼ c}` (`diagHom_comp_of_hasImages`), hence words in `T'_{i,1}` (resp. `T''_{i,-1}`)
are words in `T''_{i,1}` (resp. `T'_{i,-1}`) composed with diagonal automorphisms with scalars
`±v^m` (`exists_list_braidPrime_eq`, `exists_list_braidPrime_symm_eq`). On `U̇`:
`Modified.braidPrime` (`T'_{i,1}`, with `T'_{i,1}(1_λ) = 1_{sᵢλ}`; inverse `T''_{i,-1}`), preserving
`𝒜U̇` (`braidPrime_mem_aForm`, `braidPrime_symm_mem_aForm`). [Lus] 41.1.3 (a) for `e = -1`
(`Modified.list_braidPrime_symm_qDivPow_E_mem_aPlus`) and (b) for `e = 1`
(`Modified.list_braidPrime_qDivPow_E_mem_aPlus`), so 41.1.3 holds in all four cases.
**Triangular basis of `U̇`** (`QuantumGroup/Modified/TriangularBasis.lean`; [Lus] 23.2.1 (b)): the
maps `Modified.Phi ζ : U̇ → U⁻ ⊗ U⁺` (`π_{λ',ζ}(y⁻ x⁺) ↦ y⁻ ⊗ x⁺`, zero on the other components) and
`Modified.triangularBasis`: for bases `(bᵢ)` of `U⁻`, `(b'ⱼ)` of `U⁺` consisting of weight vectors,
the `bᵢ 1_λ b'ⱼ = π_{λ-|bᵢ|,λ-|b'ⱼ|}(bᵢ b'ⱼ)` (`λ ∈ X`) form a basis of `U̇` (any field, `v` not a root
of unity). **`U̇ 1_ζ` and Verma modules** (`QuantumGroup/Modified/TensorVerma.lean`; [Lus] 23.1.4,
23.3.1 (c)): `Modified.weightAct` (`π_{λ',ζ}(u) ↦ u m` on a vector `m` of weight `ζ`) and
`Modified.vermaTensorEquiv : U̇ 1_{Λ'-Λ} ≃ ʷM_Λ ⊗ M_{Λ'}`, `u 1_{Λ'-Λ} ↦ u (ξ ⊗ η)`
(`smul_vermaTensorHwv_eq_zero_iff`, `surjective_smul_vermaTensorHwv`), any field, `v` not a root of
unity; Lusztig works over `ℚ(v)`. Over `ℚ(v)` it restricts to a bijection from `𝒜U̇ 1_ζ`
onto `ʷ𝒜M_Λ ⊗_𝒜 𝒜M_{Λ'}` ([Lus] 23.3.2 (a); `QuantumGroup/Modified/TensorVermaIntegral.lean`:
`Modified.leftActOne_mem_aForm_iff`, `vermaTensorEquiv_mem_iff`; `𝒜M_Λ = Modified.vermaLattice`,
stable under the `Eᵢ^{(n)}` by `qDivPow_E_smul_mem_vermaLattice`; `Fᵢ^{(n)}` on tensor products,
`TensorModule.qDivPow_F_smul_tmul`). **`𝒜`-basis of `𝒜U̇`**
(`QuantumGroup/Modified/IntegralBasis.lean`; [Lus] 23.2.2 (b)): projections `projW χ : U → U_χ`,
`𝒜U⁻ = Modified.aMinus`, and `Modified.aTriangularBasis`: if moreover
`bᵢ ∈ 𝒜U⁻`, `b'ⱼ ∈ 𝒜U⁺` and the monomials `F_w`, `E_w` in divided powers have `𝒜`-coordinates (so the
two bases are `𝒜`-bases of `𝒜U⁻ ≅ 𝒜f ≅ 𝒜U⁺`), the `bᵢ 1_λ b'ⱼ` form an `𝒜`-basis of `𝒜U̇`.
The constructor is general; an unconditional finite-type instance now appears in
`IntegralBasisPBWAll.lean` below. Lusztig uses the canonical basis of `f` ([Lus] 14.4); both
versions are proved: with integral PBW bases (`aTriangularBasisPBWAll`, finite type) and with
the canonical basis (`Modified.aTriangularBasisCanonical`,
`CrystalBasis/Global/CanonicalTriangular.lean`, every Cartan datum with finite index set). Integral `A₂` straightening
(`QuantumGroup/PBW/IntegralA2.lean`): for `α, β` with the `A₂` Serre relations and `γ = αβ - q⁻¹βα`,
`β^{(Q)} α^{(P)} = Σ_n (-1)ⁿ q^{(P-n)(Q-n)+n} α^{(P-n)} γ^{(n)} β^{(Q-n)}`
(`A2Integral.qDivPow_mul_qDivPow_eq_sum`, cf. [Lus] 42.1.2 (b), our argument), so the
`Λ`-combinations of the `α^{(a)} γ^{(b)} β^{(d)}` are stable under left multiplication by the
`α^{(n)}`, `β^{(n)}` (`qDivPow_α_mul_mem`, `qDivPow_β_mul_mem`). **Integral PBW bases, simply-laced
type** (`QuantumGroup/Modified/IntegralPBW.lean`; [Lus] 41.1.4, 41.1.7, `e = 1`): divided-power PBW
monomials `Modified.pbwDiv` (`CoxeterSystem.pbwDivMonomial` with context lemmas), `𝒜`-linearly
independent along reduced words (`linearIndependent_pbwDiv`); for simply-laced Cartan data their
`𝒜`-span `𝒜U⁺(w, 1)` does not depend on the reduced expression (`span_pbwDiv_of_isReduced`, 41.1.4
(b)) and is stable under `Eᵢ^{(t)}` for left descents `i` (`qDivPow_E_mul_mem_span_pbwDiv`, 41.1.4
(c)); in finite simply-laced type `𝒜U⁺(w₀, 1) = 𝒜U⁺` (`span_pbwDiv_longest_eq`,
`coe_span_pbwDiv_longest`, 41.1.7); hence an explicit triangular `𝒜`-basis of `𝒜U̇` in
simply-laced finite type (`QuantumGroup/Modified/IntegralBasisPBW.lean`: `pbwPlusBasis`,
`pbwMinusBasis`, `aTriangularBasisPBW`, the elements `ω(E_c) 1_λ E_{c'}`; the hypotheses of
23.2.2 (b) are checked for these bases). **`e = -1` and `T'_{i,1}`, `T''_{i,-1}`**
(`QuantumGroup/PBW/IndependenceSymm.lean`, `QuantumGroup/Modified/IntegralPBWSymm.lean`,
`QuantumGroup/Modified/IntegralPBWPrime.lean`; [Lus] 40.1.3, 40.2.1, 41.1.4, 41.1.7, 42.1.2, 42.1.4):
the root vectors for `T'_{i,-1} = Tᵢ⁻¹` lie in `U⁺` (`rootVector_symm_mem_adjoin_of_not_root`) and
their ordered monomials are linearly independent (`linearIndependent_pbwMonomial_symm_of_isReduced`,
every Cartan datum; via `eq_zero_of_sum_F_pow_K_mul`); Lusztig's 42.1.2 (b) as printed
(`A2Integral.qDivPow_mul_qDivPow_eq_sum_lusztig`, from the straightening at `v⁻¹`); the monomials
`E_h^c = E_{i₁}^{(c₁)} T'_{i₁,-1}(E_{i₂}^{(c₂)}) ⋯` of 42.1.4 (`Modified.pbwDivSymm`) are
`𝒜`-independent (every Cartan datum) and, in simply-laced type, span `𝒜U⁺(w, -1)` independently of
the reduced expression (41.1.4 (a), `e = -1`: `span_pbwDivSymm_of_isReduced`), with 41.1.4 (c)
(`qDivPow_E_mul_mem_span_pbwDivSymm`) and 41.1.7 (`coe_span_pbwDivSymm_longest`); the monomials for
`T'_{i,1}` (`pbwDivPrime`, 41.1.4 (a), `e = 1`) and `T''_{i,-1}` (`pbwDivPrimeSymm`, 41.1.4 (b),
`e = -1`) are `±v^m` multiples of those for `T''_{i,1}`, `T'_{i,-1}` (37.2.4), hence independent with
the same spans (`span_pbwDivPrime`, `span_pbwDivPrimeSymm`, `span_pbwDivPrime_of_isReduced`,
`span_pbwDivPrimeSymm_of_isReduced`, `coe_span_pbwDivPrime_longest`,
`coe_span_pbwDivPrimeSymm_longest`). So 41.1.4 and 41.1.7 hold for both signs of `e` in
simply-laced type. **Integral `B₂` straightening** (`QuantumGroup/PBW/IntegralB2.lean`, our own
derivation): for `e, f` with the `B₂` Serre relations (`e` short, parameter `q`; `f` long, `p = q²`),
`y = ef - p⁻¹fe`, `X = [2]⁻¹(ey - ye)`, `f^{(s)} e^{(r)} = Σ_n (-1)ⁿ q^{(r-n)(2s-n)} e^{(r-n)} W_{n,s}`
with `W_{n,s} = Σ_m q^{2(n-m)(s-m)+2m} X^{(n-m)} y^{(2m-n)} f^{(s-m)}`
(`B2Integral.qDivPow_f_mul_qDivPow_e`) and `f^{(s)} X^{(r)} = Σ_n (-1)ⁿ p^{-n(r-n)} ν_n X^{(r-n)}
y^{(2n)} f^{(s-n)}` (`B2Integral.qDivPow_f_mul_qDivPow_X`), both from one two-term identity
(`B2Integral.straighten`); hence the `Λ`-combinations of the `e^{(a)} X^{(b)} y^{(c)} f^{(d)}` are the
subring generated by `Λ` and the `e^{(n)}`, `f^{(n)}` (`B2Integral.coe_orderedSpan_eq_genRing`).
**Integral PBW bases without triple edges** (`QuantumGroup/Modified/IntegralPBWB2.lean`; [Lus] 41.1.4
(b), (c), 41.1.7, `e = 1`): for `aᵢⱼ = -2`, `aⱼᵢ = -1` both words `ijij`, `jiji` give the integral
form of the rank-two subalgebra (`span_pbwDiv_b2`, `span_pbwDiv_b2_rev`, the latter in the opposite
algebra), so braid moves preserve `𝒜U⁺(w, 1)` whenever no `aᵢⱼ aⱼᵢ = 3`
(`braidInvariant_of_mul_ne_three`); the conclusions of 41.1.4 (b), (c) and 41.1.7 follow from braid
invariance alone (`*_of_braidInvariant`) and hold without triple edges
(`span_pbwDiv_of_isReduced_of_mul_ne_three`, `qDivPow_E_mul_mem_span_pbwDiv_of_mul_ne_three`,
`span_pbwDiv_longest_eq_of_mul_ne_three`, `coe_span_pbwDiv_longest_of_mul_ne_three`).
**Both signs and all four braid-operator conventions without triple edges**
(`PBW/IntegralB2Opposite.lean`, `Modified/IntegralPBWB2Symm.lean`): reversing the B₂ relations and
inverting `q` rescales the middle root vectors by Laurent units, so the opposite relations also
imply integral spanning (`B2Integral.coe_orderedSpan_eq_genRing_of_op`). Reversal conjugates the
braid operators to their inverses; hence both inverse-braid words span the integral rank-two
subalgebra (`span_pbwDivSymm_b2`, `span_pbwDivSymm_b2_rev`, `span_pbwDivSymm_b2_braid`).
`BraidInvariantSymm` and `braidInvariantSymm_of_mul_ne_three` give 41.1.4 (a), (c), and 41.1.7 for
`e = -1` (`span_pbwDivSymm_of_isReduced_of_mul_ne_three`,
`qDivPow_E_mul_mem_span_pbwDivSymm_of_mul_ne_three`,
`coe_span_pbwDivSymm_longest_of_mul_ne_three`). The `T'_{i,1}` and `T''_{i,-1}` variants follow by
unit rescaling (`span_pbwDivPrime_of_isReduced_of_mul_ne_three`,
`span_pbwDivPrimeSymm_of_isReduced_of_mul_ne_three`, and the corresponding longest-element and
left-descent theorems). These results include finite types `B`, `C`, and `F`, and do not require
finite type except for longest-element spanning. All four conventions now also include triple
edges, as described below. Canonical-basis, bilinear-form and quantum Frobenius results
remain separate from this span extension.
**Normalized `G₂` commutation input** (`PBW/IntegralG2Basic.lean`,
`IntegralG2Commuting{AB,BC,CD}.lean`, `IntegralG2Commuting.lean`, `IntegralG2Relations.lean`):
all fifteen pair relations for the six root vectors `e, A=x₃/[3]!, B=x₂/[2], C=z/[3]!, D=x₁, f`
are derived from the two Serre relations and assembled in `G2Integral.Rel`
(`rel_of_serre`, `rel_of_not_root`). The auxiliary scalar restrictions disappear at every
nonzero non-root-of-unity parameter, in arbitrary field characteristic. `altVec_g2_normalized`
identifies these with the actual braid root vectors. `IntegralG2Divided.lean` proves the five
adjacent divided-power commutations and the formulas `Ad_e`, `bd_e`, `Cd_e`, `Dd_e`, `fd_e`
for right multiplication by `e`; the middle short-root formula has three terms. The generic
`B2Integral.straighten_param` permits any leading commutation scalar, including inverse powers.
`IntegralG2ShortPair.lean` additionally proves arbitrary divided-power straightening for the
short-short pairs `B,e` and `D,B` (`qDivPow_b_mul_qDivPow_e`, `qDivPow_D_mul_qDivPow_b`).
Their coefficients belong to every subring containing `q` and `q⁻¹` (`short_pair_coeff_mem`),
using the explicit Laurent factors `q^{2j} + 1 + q^{-2j}` rather than inverse quantum integers.
`IntegralG2LongPair.lean` proves the long-long pairs `C,A` and `f,C`
(`qDivPow_C_mul_qDivPow_A`, `qDivPow_f_mul_qDivPow_C`), with Laurent coefficient membership
`long_pair_coeff_mem`. The cubic short-root correction has factors `[3j+1][3j+2]`; the apparent
`[3]` denominator cancels against `[3n+3] = [3][n+1]_{q³}`.
`IntegralG2Adjoint.lean` and `IntegralG2AdjointMonomial.lean` prove the scalar five-term
recurrence (`adjoint_scalar`), Laurent coefficient membership (`adjointCoeff_mem`), and
right multiplication by `e` of every five-root ordered tail monomial (`M5_e`), including
zero-exponent boundaries. `IntegralG2AdjointCoeff.lean` proves the full incoming-coefficient
recurrence with all missing-predecessor cases (`adjointCoeff_recurrence`).
`IntegralG2AdjointSum.lean` assembles the finite five-index sum, proves its initial value and
right-`e` recurrence (`adjointSum_zero`, `adjointSum_e`), and derives arbitrary
`f^{(s)}e^{(r)}` straightening (`qDivPow_f_mul_qDivPow_e_sum`) with Laurent coefficients
(`adjoint_straightening_coeff_mem`). The sum vanishes beyond `n = 3s`.
`IntegralG2RootMembership.lean` proves every normalized root divided power belongs to the
subring generated by the simple-root divided powers and Laurent scalars (`qDivPow_roots_mem`),
using triangular inversion and induction on root height. Consequently, the ordered integral
span is contained in that subring (`orderedSpan_le_genRing_all`). The unrestricted versions
`adjointSum_mem_all` and `qDivPow_roots_mem_all` retain `q = ±1`; original APIs remain available.
`IntegralG2MixedOne.lean` gives finite adjoint strings and identities for `D e^{(r)}`,
`C e^{(r)}`, `f B^{(r)}`, `D^{(r)} A`, `f A^{(r)}`, and `f^{(r)} A`. `IntegralG2Span.lean` proves each
lies in the integral ordered span, as does arbitrary `f^{(s)}e^{(r)}`, and proves stability
under left multiplication by every `e^{(r)}`. These mixed formulas have one exponent
fixed at one; they do not settle the unrestricted two-exponent mixed pairs.
`G2SquareKernel.lean` gives an arbitrary-two-exponent field identity for `C^{(s)}e^{(r)}`
(`qDivPow_C_mul_qDivPow_e_field_sum`), using a sparse two-transition numerator recurrence.
Its support satisfies both root-weight constraints and vanishes after `n = 3s`.
`G2SquareCancellation.lean`, `G2SquareNewton.lean`, and `G2SquareDivisibility.lean`
prove the integral polynomial cancellation through cyclotomic blocks. `G2SquareRecurrence.lean`
proves the normalized quotient recurrence, including support boundaries.
`G2SquareLaurent.lean` specializes the quotient at `q⁻²` with integer Laurent exponents;
no division by `q² - 1` is used. `G2SquareIntegral.lean` identifies this expression with the
actual normalized sparse coefficient (`squareCoeff_eq_squareScalar`), proves its membership
in any subring containing `q,q⁻¹` (`squareCoeff_mem`), and proves arbitrary
`C^{(s)}e^{(r)}` belongs to the ordered integral span (`qDivPow_C_mul_qDivPow_e_mem`).
The coefficient identification needs `q ≠ 0` and nonzero positive `[n]_q`; the ordered-span
statement additionally uses `Rel` and nonzero positive `[n]_(q³)` for the field expansion.
`G2SquareTransports.lean` factors the square proof through its five required four-root
relations (`SquareRel`), preserving the original `Rel` APIs. The shift to `B,C,D,f`
and the opposite interval `D,C,B,A` both have parameter `q`; they yield arbitrary
`f^{(s)}B^{(r)}` and `D^{(s)}A^{(r)}` in the original six-root ordered integral span
(`qDivPow_f_mul_qDivPow_b_mem`, `qDivPow_D_mul_qDivPow_A_mem`). These are interval
transports, not a full six-root symmetry; the `G₂` integral braid move itself is proved below
(`span_pbwDiv_g2_braid`, `braidInvariant`).
`G2DERecurrence.lean` specializes the four-root tail recurrence and checks the `D,e`
product at `(s,r)=(2,2)` with integral coefficients. `G2DECancellation.lean` constructs a
division-free polynomial satisfying the complete four-correction recurrence for every
index. `G2DELaurent.lean` identifies its Laurent evaluator with `deScalar` and proves
`deScalar_mem` for all `a,b,c`, without inverting quantum integers in the coefficient
subring. `G2DEIntegral.lean` proves all four incoming transitions with their natural-number
boundary guards and identifies the normalized sparse coefficients as
`q^(d(a-c)) deScalar q a b c` on `n=2a+b+c`, `s=a+b+2c+d`, zero off these weights.
Evaluation gives the actual ambient divided-adjoint recurrence and finite-sum equality.
`qDivPow_D_mul_qDivPow_e_mem` then proves unrestricted `D^{(s)}e^{(r)}` membership
in the existing ordered integral span, without assuming closure or PBW independence.
`G2FAMixed.lean` checks the normalized `f^(2) A^(2)` product with eight Laurent-integral
ordered terms (`qDivPow_f_two_mul_qDivPow_A_two_mem`). This is a bounded normalization
check, not unrestricted `f,A` straightening.
`G2SpanClosure.lean` proves full multiplicative closure (`orderedSpan_mul`) and
`orderedSpan_eq_genRing`: the existing six-root ordered additive span equals the underlying
additive subgroup of the subring generated by Laurent coefficients and the two simple-root
divided-power families. It uses `orderedSpan_mul_e` and `orderedSpan_mul_f` from `G2FAIntegral` in
subring-closure induction, not an assumed closure or independence theorem. The hypotheses are
`Rel`, a nonzero parameter, nonzero positive quantum integers at `q` and `q³`, and a coefficient
subring containing `q,q⁻¹`; in particular `q = ±1` is retained.
`Modified/IntegralPBWG2.lean` identifies both actual six-letter `pbwDiv` spans over
`ℤ[v,v⁻¹]` with the existing two-simple-root integral subalgebra in `U` over `ℚ(v)`:
`span_pbwDiv_g2` and `span_pbwDiv_g2_rev`. Exact normalized braid roots, with the
reverse word in the opposite algebra, give the local equality `span_pbwDiv_g2_braid`.
These hold in arbitrary ambient root data at a pair with Cartan entries `-3,-1`.
`Modified/IntegralPBWGlobal.lean` transports this equality through arbitrary prefix/suffix
contexts using the actual braid automorphisms. `braidInvariant` now holds without a
no-triple-edge hypothesis. `span_pbwDiv_of_isReduced_all` and
`qDivPow_E_mul_mem_span_pbwDiv_all` give reduced-word invariance and left-descent stability
for arbitrary Coxeter groups. `span_pbwDiv_longest_eq_all` and
`coe_span_pbwDiv_longest_all` give integral spanning for a reduced word of the longest
element when the Coxeter group is finite. These extend the existing `pbwDiv` convention
only; all older simply-laced and no-triple-edge APIs remain available.
`Modified/IntegralPBWG2Symm.lean` proves both actual inverse-convention local spans
equal `adjoinPair`: `span_pbwDivSymm_g2` and `span_pbwDivSymm_g2_rev`, hence
`span_pbwDivSymm_g2_braid`. Reversal conjugates the exact inverse operators, and
opposite root normalization uses only Laurent units, without changing factor order.
`Modified/IntegralPBWGlobalAll.lean` completes global inverse braid invariance
(`braidInvariantSymm`) by transporting the local G₂ equality through arbitrary word contexts.
The existing exact Laurent-unit comparisons `span_pbwDivPrime` and `span_pbwDivPrimeSymm`
then give arbitrary-word braid invariance for both prime conventions
(`span_pbwDivPrime_braidMove`, `span_pbwDivPrimeSymm_braidMove`). Thus the `*_all`
reduced-word, left-descent and finite-longest spanning theorems hold for all four actual
conventions: `pbwDiv = T''_{i,1}`, `pbwDivSymm = T'_{i,-1}`,
`pbwDivPrime = T'_{i,1}`, `pbwDivPrimeSymm = T''_{i,-1}`.
All spans retain Laurent coefficients. Only longest-element spanning requires finite `W`;
no root independence, faithfulness or finite-colour premise is added. Legacy APIs remain.
**Actual integral bases in every finite type** (`Modified/IntegralBasisPBWAll.lean`):
`pbwIntegralSpanBasis` and its `Symm`, `Prime`, `PrimeSymm` variants are `𝒜`-bases of the
original reduced-word spans, with no finite-type restriction. Combined with the accepted
span invariance and same-sign comparisons this completes 41.1.4(a),(b); left-descent
stability 41.1.4(c) was already proved. `pbwIntegralBasis` and its three variants are
`𝒜`-bases of the actual subalgebra generated by `Eᵢ^{(n)}` at a longest word (41.1.7(a)).
The original Chevalley map restricts to `chevalleyIntegralPlusMinus`, giving the four
`pbwIntegralMinusBasis` variants on the subalgebra generated by `Fᵢ^{(n)}`.
`pbwPlusBasisAll` and `pbwMinusBasisAll` give ambient field bases with integral coordinates;
these discharge the general triangular constructor's hypotheses, yielding
`aTriangularBasisPBWAll : Module.Basis _ 𝒜 (aForm R).toSubmodule`, with elements
`ω(E_c) 1_λ E_{c'}`. This is the explicit negative-positive PBW variant of 23.2.2(b),
without simply-laced, assumed closure or assumed integral-basis hypotheses.
**Source boundary:** 41.1.5 defines `θ_h^c` as the inverse image in integral `f` of the
`T'_{i,-1}` monomial; it is not a separate form theorem. 41.1.6 asserts membership in
`ℒ(f)` and congruence modulo `v⁻¹ℒ(f)` to a unique canonical-basis element up to sign.
`Modified/IntegralPBWPreimage.lean` now constructs this preimage in the original
`LusztigF.quotientIntegralForm`: `quotientPlus` is the injective original positive map,
`map_quotientIntegralForm_plus` identifies its integral image, and
`quotientPlus_integralPBWPreimage` proves the exact `pbwDivSymm` formula for every reduced
word. These results require finitely many simple roots for Gabber–Kac, but no finite Weyl
group, longest word, simply-laced assumption or root independence.
`LusztigF/QuotientLattice.lean` constructs the local coefficient ring at infinity with
uniformizer mapping to the **original** `v⁻¹` (`v = RatFunc.X`), compares the radical and
Serre module quotients preserving the original form, and transports the existing
Kashiwara lattice to `f` as `quotientCrystalLattice` (a subset).
`mem_quotientCrystalLattice_iff` proves the homogeneous norm characterization, internally
using the extended root datum, so no ambient-root-independence assumption is needed.
`quotientForm_divided_mul` proves the actual skew-derivation-kernel norm factorization
used in 38.2.3(a); its divided-power factor has residue one, proved rather than assumed.
`quotientForm_integralGenerator_residue` and `quotientIntegralGenerator_mem_lattice` give
actual simple divided-power norm congruences and lattice membership at every node;
`integralPBWPreimage_singleton_mem_lattice` applies this to singleton PBW preimages.
`LusztigF/SkewKernel.lean` proves the left-kernel generation and spanning prerequisite of
38.1.1–38.1.2 and 38.1.6 on the original radical quotient.
`skewDividedGenerator_eq_sum` identifies the explicit recursive adjoints with the source
divided-power sums; `toQuotient_skewGenerator_eq_zero` proves their Serre truncation.
`mem_quotientSkewGenerators_iff` identifies their bounded generated algebra with the
actual left skew kernel, using proved free-algebra spanning and the boson zero-string
projection. `exists_quotientSkewGenerators_decomposition` gives finite string expansions
with coefficients in that algebra, and `quotientForm_divided_mul_of_mem_skewGenerators`
discharges the kernel hypotheses for those coefficients. These results require a finite
simple-root set but not finite Weyl group or ambient-root independence.
`LusztigF/BraidIntersection.lean` proves the exact bounded-generator braid transport of
38.1.3 via the lowering identity of 37.2.5(b), with the `e = -1` convention and reversed
complementary generator. `quotientLDeriv_eq_zero_iff_braid_positive` and
`mem_quotientSkewGenerators_iff_braid_positive` prove the three-space identification of
38.1.6(a). The reverse inclusion uses actual finite skew-string spanning and triangular
directness. `Modified.quotientLDeriv_integralPBWPreimage_cons_zero` proves actual left
skew-kernel membership of every zero-leading adapted tail for arbitrary reduced words;
`integralPBWPreimage_cons` gives the corresponding factorization in the original quotient.
`LusztigF/QuotientComul.lean` descends the original twisted coproduct to the original
radical quotient, proving rather than assuming tensor-form separation and radical descent.
`quotientComul_braid_coideal` proves both tensor-image coideal containments of 38.1.8(a)
for actual braid-related left-kernel vectors, using the accepted bounded-generator
transport to prove right-kernel membership. `quotientSkewProjection_selfAdjoint` proves
self-adjointness of the existing zero-string projection; `projectedQuotientComul_pair`
proves that the actual projected coproduct is adjoint to multiplication on the left kernel.
These coproduct prerequisites feed the restricted braid isometry proved below.
`PositiveComul.lean` proves `comul_plusHom` and `comul_quotientPlus`: the actual full
coproduct of the positive embedding is the original twisted coproduct with toral
insertion on each homogeneous second leg. The free comparison holds over any field
at a nonzero parameter; radical descent uses the existing graded Serre-ideal theorem
over `ℚ(v)` for finite `I`. `comul_quotientPlus_of_finite_strings` gives the exact finite
divided-power string expansion, including every string index and its toral weight.
This supplies the full-versus-positive expansion step of the proof of 38.1.8.
It neither assumes nor proves multiplicativity of the zero-string projected coproduct.
`BraidCoproduct/` proves the finite-cutoff version of the rank-one intertwiner from
37.3.1–37.3.2 on the actual tensor of two Chevalley-twisted Verma modules:
`FullIntertwining.lowestPair_intertwine_all` applies to every quantum-group element
and every tensor vector at a sufficiently large, proved cutoff. The mixed-generator
boundaries and all Cartan factors are retained until their vanishing is proved.
`VermaProjection.vermaQuotientEquiv` identifies the actual vector-space quotient by
its twisted `Eᵢ` image with the left skew kernel; no quotient `U`-module is asserted.
`tensor_coefficient_faithful` and `extract_braid_positive` give actual all-tensor
faithfulness and extraction, not an assumed faithful family.
**Projected braid compatibility 38.1.8(b) is proved** by
`RightStringComparison.projected_braid_compatibility` on the original radical quotient:
`((T p) ⊗ (T p))((P ⊗ P) r x) = (p ⊗ p)((Q ⊗ Q) r y)`, where `T = T''ᵢ,₁`,
`p = quotientPlus`, `r = quotientComul`, `P = quotientSkewProjection`, and
`Q = quotientRev ∘ P ∘ quotientRev`. The hypotheses are `lDerivᵢ x = 0` and the actual
braid-image equality `T(p x) = p y`. Over `ℚ(v)`, this holds for arbitrary
inhomogeneous inputs, a finite simple-root set with decidable equality, and an
arbitrary Cartan/root datum on an additive commutative group. Finite type, root
independence, integrability, expansion, compatibility, faithfulness and isometry
are not premises. The right-string expansion is constructed; its inverse terms
retain `(-1)^n q^(-n(n-1))` and the ordered product `K_{-ni} Fᵢ^(n) K_{sᵢ wt(ν)}`.
Source: [Lus], second printing (1994), printed pp. 293, 297–299.
**Restricted braid isometry 38.2.1 is proved** in
`RestrictedBraidIsometry/Isometry.lean` for the original radical-quotient form.
`restricted_braid_isometry` applies to arbitrary, possibly inhomogeneous left-kernel
vectors and their actual positive `T''ᵢ,₁` images. The inverse `T'ᵢ,₋₁` theorem derives
kernel membership from positivity. No isometry, norm, expansion, finite Weyl group
or root-independence premise is added. Source: [Lus], second printing (1994),
38.2.1, printed pp. 300–301.
`RestrictedBraidIsometry/PBWRecursion.lean` retains actual `Modified.integralPBWPreimage`
and proves `RestrictedBraidConsumer.adapted_tail_pairing`,
`adapted_pbw_pairing_recursion` and `adapted_pbw_norm_recursion` for arbitrary reduced
words, without a tail-kernel premise. These are one-step pairing and norm recursions.
**Full pure-PBW pairing and quotient lattice membership** (`PBW/ProductNorm.lean`
and `PBW/ProductNorm/{Realization,Homogeneity,IntrinsicDegree}.lean`):

| Result | Source | Declarations | Hypotheses and status |
|---|---|---|---|
| Full pairing, product norm and infinity-ring residue one | [Lus] 38.2.3, unit-tail specialization and iteration | `PBWProductNorm.pairing`, `orthogonal`, `norm`, `norm_residue` | Original integral preimages of 41.1.5; finite simple-root set, arbitrary reduced word and exponents over `ℚ(v)`; proved |
| Actual realization independence and intrinsic homogeneous degree | [Lus] 41.1.5; realization bridge | `preimage_realization_independent`, `signedDegree_nonneg`, `homogeneous_degree`, `homogeneous_Uw` | Arbitrary Cartan/root datum, no root independence or finite Weyl group; actual integral preimage and free-algebra homogeneous representative, not just a character equality; proved |
| General original quotient crystal-lattice membership | Lattice part of [Lus] 41.1.6 | `mem_lattice_degree` | Same arbitrary reduced-word hypotheses; actual `quotientCrystalLattice` and computed intrinsic degree; proved |

**Actual infinity-local PBW intersection basis** (`PBW/InfinityLattice.lean`):

| Result | Source | Declarations | Hypotheses and status |
|---|---|---|---|
| Coefficient integrality and actual lattice-intersection basis | Direct derivation from integral pairing, orthogonality and unit norms | `PBWInfinityLattice.coefficients_integral`, `intersection_eq_span`, `mem_lattice_iff_mem_span`, `intersectionBasis`, `intersectionBasis_apply` | Original radical quotient over `ℚ(v)`, actual bar-twisted `InfinityLocalRing`, finite simple-root set and arbitrary Cartan/root datum and reduced word; proved for arbitrary finite, possibly inhomogeneous coefficients, including the empty word |

The basis vectors are the original `Modified.integralPBWPreimage` family. This gives
local coordinates on the existing lattice intersected with the PBW field span, without
finite-Weyl-group, longest-word, root-independence, assumed-integrality or assumed-basis
hypotheses. It does not construct a canonical/global basis or prove bar invariance,
balancedness, canonical reduced-word independence or full 41.1.6.

**Finite-longest basis of the entire infinity lattice** (`PBW/LongestInfinityLattice.lean`):

| Result | Source | Declarations | Hypotheses and status |
|---|---|---|---|
| Original PBW field spanning and whole-lattice basis | Direct derivation from integral longest-word spanning and the intersection basis | `PBWInfinityLattice.integral_span_longest`, `field_span_longest`, `intersection_longest_eq_lattice`, `longestBasis`, `longestBasis_apply` | Original radical quotient over `ℚ(v)`; finite simple-root set with decidable equality, Cartan/root datum on an additive commutative group, finite Coxeter group and reduced longest word; proved: an actual `InfinityLocalRing` basis of the entire original lattice with original inverse-PBW evaluation. No canonical/global identification, bar invariance, balancedness, full 41.1.6 or canonical reduced-word-independent representative is asserted |

The extended realization is used internally to separate degrees, and actual preimage
independence transfers the homogeneous representative to possibly nonregular supplied
realizations, beyond the source ambient root-datum conventions.
**Finite-longest signed crystal coverage** (`PBW/Crystal/LongestCoverage.lean`):

| Result | Source | Declarations | Hypotheses and status |
|---|---|---|---|
| Signed coverage, unique exponent/sign and representative-independence | Direct derivation from whole-lattice PBW spanning and the original form | `PBWSignedCrystal.original_PBW_longest_coverage`, `original_PBW_longest_unique_signed_exponent`, `original_PBW_longest_representative_independent` | Original inverse PBW preimages over `ℚ(v)`; finite simple-root set with decidable equality, actual Cartan/root datum, finite Coxeter group and reduced longest word; proved for every actual crystal residue class. Representative-independence requires neither finite Coxeter group nor longest word; it identifies tuples and signs, not word labels |

This supplies full signed residue parametrization before canonical-lift comparison.
No root-independence, regularity or positivity hypothesis is imposed.
**41.1.6, congruence part:** proved (`PBW/Crystal/CanonicalCongruence.lean`,
`PBWSignedCrystal.existsUnique_canonical_congruence`): every PBW element is congruent modulo
`v⁻¹ℒ(∞)` to `±b` for a unique `b ∈ B` and a unique sign, for every reduced word, via
`B = {G(b)}` (`mem_canonicalBasis_iff`). The paragraph below describes the earlier residue results.
No sign `+1`, canonical/global lifts, bar invariance, balancedness or canonical
reduced-word-independent representatives are asserted. The homogeneous norm criterion
is not a construction of a general canonical basis.
No Frobenius compatibility is claimed.
Lentner, arXiv:1406.0865, and arXiv:0811.0209 (two-parameter, specialize) list some of these relations — use them only to check our
own derivations.
**Kashiwara operators** (`QuantumGroup/CrystalBasis/{KashiwaraOperators,Integrable}.lean`;
[HK] §4.1): for an integrable `U_q(𝔰𝔩₂)`-module (`IntegrableSl2`, `q` nonzero, not a root of
unity) the string decomposition `IntegrableSl2.stringEquiv : ⨁_{(n,j)} prim(n+2j) ≃ M`
(`(ηₙⱼ) ↦ Σ F^{(j)} ηₙⱼ`, summands zero unless `n + j ≥ 0`; uniqueness
`dF_eq_zero_of_sum_eq_zero`, [HK] Lemma 4.1.1), the Kashiwara operators `eTilde`, `fTilde`
([HK] Def. 4.1.2) with `ẽ F^{(j+1)} η = F^{(j)} η` (`j < p`), `ẽ η = 0`, `f̃ F^{(j)} η = F^{(j+1)} η`,
`ẽ Mⁿ ⊆ M^{n+2}`, `f̃ Mⁿ ⊆ M^{n-2}`, naturality (`map_eTilde`, `map_fTilde`; [HK] Prop. 4.1.3 (2)),
`flip_eTilde` (interchanging `E`, `F` exchanges `ẽ`, `f̃`) and `eTilde_eq_zero_iff`
(`ẽ m = 0 ↔ E m = 0`). For integrable `U`-modules: `kashiwaraE`, `kashiwaraF` (through
`nodeSl2`), `ẽᵢ M^Λ ⊆ M^{Λ+αᵢ}`, `f̃ᵢ M^Λ ⊆ M^{Λ-αᵢ}` (`kashiwaraE_mem_weightSpace`,
`kashiwaraF_mem_weightSpace`; [HK] Prop. 4.1.3 (1)), commutation with `U`-module maps
(`map_kashiwaraE`, `map_kashiwaraF`). `CrystalBasis/Lattice.lean`: Kashiwara-stable `A`-submodules
(`IsKashiwaraStable`: graded, `ẽ L ⊆ L`, `f̃ L ⊆ L`; any ring `A` acting compatibly), the string
vectors of `u ∈ L` lie in `L` (`mem_of_sum_mem`, [HK] Prop. 4.2.11 (1)), `ẽ u ∈ cL ⇒ ηⱼ ∈ cL` for
`j ≥ 1` (`mem_smul_of_eTilde_mem`, (2)), the operators `eTildeQ`, `fTildeQ` on `L/cL`, and for
`B ⊆ L/cL` with the crystal-base axioms, `u ≡ F^{(k)} ηₖ` with `[ηₖ] ∈ B`, the other `ηⱼ ∈ cL`
(`exists_of_mk_mem`, (3)). `CrystalBasis/StringCounts.lean`: string lengths at one colour
(`exists_string_counts`: `ẽᵃ b = 0 ↔ a > k`, `f̃ᵃ b = 0 ↔ k + a > p`), local nilpotence of `ẽ`.
`CrystalBasis/CrystalBase.lean`: for integrable `U`-modules, `IsCrystalLattice` ([HK] Def. 4.2.2:
free, spanning, weight-graded, stable under all `ẽᵢ`, `f̃ᵢ`), `IsCrystalBase` ([HK] Def. 4.2.3: a
basis `B` of the `A/cA`-module `L/cL` of classes of weight vectors with `ẽᵢB, f̃ᵢB ⊆ B ∪ {0}` and
`f̃ᵢ b = b' ↔ ẽᵢ b' = b`), the crystal `IsCrystalBase.crystal` over
`LusztigCartanDatum.RootDatum.crystalDatum` (for `c` not a unit; weights unique, `IsCrystalBase.wt_eq`),
and `isSeminormal_crystal` ([HK] (4.9), (4.10), Prop. 4.2.11). Any commutative ring `A` and
`c ∈ A` (Kashiwara: `A₀ ⊆ ℚ(q)`, `c = q`). `CrystalBasis/Dimension.lean`: for `A` a principal
ideal domain with fraction field `k` and `c` not a unit, `L ∩ M^Λ` is free of rank `dim M^Λ` and
`B` has `dim M^Λ` elements of weight `Λ` whenever `M^Λ` is finite-dimensional
(`IsCrystalLattice.finrank_latticeWeightSpace`, `IsCrystalBase.card_weight`; [HK] Thm. 4.2.5).
`CrystalBasis/Equiv.lean`: crystal bases are transported along isomorphisms of integrable
`U`-modules (`IsCrystalLattice.of_equiv`, `IsCrystalBase.of_equiv`; [HK] Prop. 4.2.8), via
`map_weightSetProj` (weight projections commute with `U`-module maps).
`CrystalBasis/DirectSum.lean`: direct sums `⊕ⱼ Mⱼ` (`Π₀ j, Mⱼ`, any index type) of integrable
modules are integrable (`isIntegrable_dfinsupp`); crystal bases `(Lⱼ, Bⱼ)` give the crystal base
`(⊕ⱼ Lⱼ, ⊔ⱼ Bⱼ)` (`IsCrystalBase.dfinsupp`, `c` not a unit), and conversely a crystal base of this
form restricts to crystal bases of the summands when the `Lⱼ` are free (`IsCrystalBase.of_dfinsupp`)
([HK] Thm. 4.2.10, stated there for two or countably many summands).
`CrystalBasis/Sl2.lean`: crystal bases at one colour
(`IntegrableSl2.IsCrystalBase`), restriction of crystal bases of `U`-modules to every `nodeSl2`
(`IsCrystalBase.isCrystalBase_nodeSl2`), string bases (`linearIndependent_dF`, `span_dF`: the
`F^{(j)} ηₜ` form a basis of `M` when the `ηₜ` form bases of the primitive spaces) and existence
of crystal bases of every integrable `U_q(𝔰𝔩₂)`-module (`isCrystalBase_stringLattice`, `A ⊆ k`,
`c` not a unit; [HK] Thm. 4.3.1 for finite-dimensional modules). The tensor product rule and the
grand loop are treated below. `CrystalBasis/TensorSl2.lean`:
the tensor product of integrable `U_q(𝔰𝔩₂)`-modules with Kashiwara's coproduct
(`IntegrableSl2.tensor`; graded pieces = eigenspaces of `K ⊗ K`), with the divided powers on pure
tensors (`tensor_dF_tmul`, `tensor_dE_tmul`). `CrystalBasis/{Valuation,TensorStrings}.lean`: orders
of quantum integers and binomials at `q = 0` (`isOnePow_qInt`, `isOnePow_qBinomial`); in a tensor
product of two strings `uᵢ = F^{(i)}η`, `vⱼ = F^{(j)}ζ`, the primitive vectors `w_s`
(`tensor_E_tensorHigh`) and `F`-killed vectors `z_s` (`tensor_F_tensorLow`), with
`F^{(r)} w_s ≡ u_r ⊗ v_s` (`r ≤ a - s`) and `E^{(t)} z_s ≡ u_{a-s} ⊗ v_{b-t}` (`t ≤ b - s`) modulo `ϖ`
(`tensor_dF_tensorHigh_sub`, `tensor_dE_tensorLow_sub`; our own computation).
`CrystalBasis/TensorRule.lean`: `F^{(a+b-2s)} w_s = e z_s` with `e ∈ 1 + ϖA`
(`exists_tensor_dF_tensorHigh_top`, `isOnePow_of_tensor_dF_tensorHigh_top`), hence the whole string
`F^{(r)} w_s` reduces modulo `ϖ` to the string of `u₀ ⊗ v_s` in `B(a) ⊗ B(b)` given by the tensor
rule (`tensor_dF_tensorHigh_sub_tensorIndex`, [HK] (4.12)). `CrystalBasis/TensorCrystal.lean`: the
`A`-span `L` of the `uᵢ ⊗ vⱼ` equals the span of the strings `F^{(r)} w_s` (`tensorPieceLattice_eq`,
Nakayama), is graded and stable under `ẽ`, `f̃`, and modulo `ϖ L` the **tensor product rule** holds:
`f̃(uᵢ ⊗ vⱼ) ≡ u_{i+1} ⊗ vⱼ` if `j < a - i`, `≡ uᵢ ⊗ v_{j+1}` otherwise (`fTilde_tensorPiece_sub`),
and the dual rule for `ẽ` (`eTilde_tensorPiece_sub`) ([HK] Thm. 4.4.3 for Kashiwara's coproduct;
own proof). `CrystalBasis/TensorCrystalBase.lean`: for string bases of `M₁`, `M₂`, the `A`-span
`L₁ ⊗ L₂` of the `F^{(i)}η₁ₜ ⊗ F^{(j)}η₂ₜ'` with the classes of these vectors is a crystal base of
`M₁ ⊗ M₂` (`isCrystalBase_tensorLattice`, any non-unit `c` with `ϖ ∈ cA`), on which `ẽ`, `f̃` act
by the tensor product rule (`nextPos`, `prevPos`, `fTilde_tensorVec_sub`, `eTilde_tensorVec_sub`).
`CrystalBasis/Sl2Structure.lean`: every element of a crystal base at one colour is `f̃ʲ h` for a
unique highest element `h` (`ẽ h = 0`) and `j ≤ ⟨wt h⟩` (`IsCrystalBase.strCls`,
`range_strCls`), each `h` lifts to a primitive vector `η_h ∈ L`, and for `M` finite-dimensional,
`A` local with fraction field `k`, every crystal base is a string lattice:
`IsCrystalBase.eq_stringLattice` (the `η_h` of each weight form a basis of the primitive vectors
and `L = span_A {F^{(j)} η_h}`; [HK] Thm. 4.3.2, uniqueness; own proof via Nakayama).
`CrystalBasis/TensorProductRule.lean`: hence the **tensor product rule for arbitrary crystal bases**
of finite-dimensional integrable `U_q(𝔰𝔩₂)`-modules (`IsCrystalBase.isCrystalBase_tensor`:
`L₁ ⊗ L₂ = span_A {x ⊗ y}` (`IsCrystalBase.tensorLattice_eq`) with `B₁ × B₂` is a crystal base of
`M₁ ⊗ M₂`; [HK] Thm. 4.4.1 for `𝔰𝔩₂`, Kashiwara's coproduct).
Note: with the library's
(Lusztig's) coproduct, the natural lattices are at `v = ∞` (`c = v⁻¹`).
`QuantumGroup/TensorModule.lean`: tensor products of `U`-modules through the coproduct
(`TensorModule k M₁ M₂`, `E_smul_tmul`, `F_smul_tmul`, `K_smul_tmul`), weights of pure tensors
(`tmul_mem_weightSpace`) and integrability of tensor products (`TensorModule.isIntegrable`,
[Lus] 3.5.2 (a); own argument).
`CrystalBasis/TensorIntegrable.lean`: an integrable `U_q(𝔰𝔩₂)`-module is one for `q⁻¹` with the
same `ẽ`, `f̃` (`IntegrableSl2.inv`, `inv_eTilde`, `inv_fTilde`), and under the flip
`x ⊗ y ↦ y ⊗ x` the operators `ẽᵢ`, `f̃ᵢ` of `M₁ ⊗ M₂` (Lusztig's coproduct) are those of
Kashiwara's tensor product of `M₂`, `M₁` at `vᵢ⁻¹` (`TensorModule.flip_kashiwaraE`,
`flip_kashiwaraF`).
`CrystalBasis/Transfer.lean`: crystal bases at one colour are transported along linear
equivalences matching the gradings and the Kashiwara operators, also between `q` and `q⁻¹`
(`IntegrableSl2.IsCrystalBase.of_equiv`).
`CrystalBasis/TensorModuleCrystal.lean`: the **tensor product rule for crystal bases of
integrable `U`-modules** (`TensorModule.isCrystalBase_tensor`; [HK] Thm. 4.4.1): for crystal bases
`(L₁, B₁)`, `(L₂, B₂)` of finite-dimensional integrable modules over a local ring `A` with
fraction field `k`, at a non-unit `c` with `ϖ ∈ cA` in the maximal ideal mapping to `v⁻¹`,
`(L₁ ⊗ L₂, B₁ ⊗ B₂)` (`TensorModule.lattice`, `TensorModule.base`) is a crystal base of
`M₁ ⊗ M₂` (`I` nonempty), with `ẽᵢ`, `f̃ᵢ` given at each node by the `𝔰𝔩₂` rule for `B₂ ⊗ B₁`
at `vᵢ⁻¹` (`TensorModule.isCrystalBase_nodeSl2`).
`CrystalBasis/Boson.lean`: modules over the `q`-boson algebra (`BosonModule`: `e f = q⁻² f e + 1`,
`e` locally nilpotent), the unique string decomposition `m = Σ f^{(n)} mₙ`, `e mₙ = 0`
(`BosonModule.stringEquiv`), Kashiwara's operators `ẽ`, `f̃` with `ẽ f̃ = 1`, naturality, and their
homogeneity for graded families (`map_eTilde_shift`) ([Kas] §3, [Jan] 10.1–10.2; own proof, no
PBW basis). `CrystalBasis/NegativePart.lean`: `U⁻ = 'f ⧸ J` (`NegativePart`) with Kashiwara's
`e'ᵢ = ᵢr` (the operator controlling the strings of `U⁻ v_λ` for `λ ≫ 0` with lattices at `v = ∞`) and `fᵢ` (`LusztigF.bosonE_bosonF`: `e'ᵢ fᵢ = vᵢ² fᵢ e'ᵢ + 1`, a `q`-boson module at `q = vᵢ⁻¹`), the
Kashiwara operators on `U⁻` (`NegativePart.kashiwaraE`, `kashiwaraF`; `ẽᵢ f̃ᵢ = 1`, homogeneity
`kashiwaraE_mem_weightSpace`), and `L(∞)`, `B(∞)` (`latticeInf`, `baseInf`) for any
`A`-algebra structure on `k`.
`QuantumGroup/ContravariantForm.lean`: Lusztig's anti-automorphism `ρ` ([Lus] 19.1.1; `rho`,
`rho_mul`, `rho_rho`), contravariant forms (`IsContravariant`, orthogonality of weight spaces),
the Shapovalov form on `M_q(Λ)` (symmetric via `χ ∘ ρ = χ`, radical `M'_q(Λ)`, unique), the
nondegenerate symmetric contravariant form on `L_q(Λ)` with `(v_Λ, v_Λ) = 1`, unique
(`IrreducibleModule.form`, `eq_smul_form_of_isContravariant`; [Lus] Prop. 19.1.2), and tensor
products of contravariant forms (`TensorModule.isContravariant_form`).
`QuantumGroup/HighestWeightMaps.lean`: universal properties of `M_q(Λ)` and (for `Λ` dominant,
`v` transcendental) `L_q(Λ)` (`VermaModule.lift`, `IrreducibleModule.lift`); adjoints of
`U`-linear maps for nondegenerate symmetric contravariant forms (`adjointHom`); the maps
`Φ : L_q(Λ₁+Λ₂) → L_q(Λ₁) ⊗ L_q(Λ₂)`, `Ψ = Φ*` with `Ψ ∘ Φ = 1` ([HK] (5.6)–(5.8);
`tensorEmb`, `tensorProj`, `tensorProj_tensorEmb`) and the `Fᵢ`-equivariant `S` (`tensorHead`).
`CrystalBasis/HighestWeightLattice.lean`: `L(Λ) = Σ A f̃_{i₁} ⋯ f̃_{iᵣ} v_Λ` and `B(Λ)`
(`IrreducibleModule.lattice`, `base`); the `f̃`-words span `L_q(Λ)` over `k` (`span_fWord`, via
`F_smul_mem_span_kashiwaraF`: `Fᵢ x` is a combination of `f̃ᵢ^{j+1} u`, `u ∈ M^{μ+jαᵢ}`); `L(Λ)` is
graded and `f̃ᵢ`-stable.
`CrystalBasis/TensorPiece.lean`: for `Eᵢ`-primitive `η ∈ M₁`, `ζ ∈ M₂`, the `A`-span of the
`Fᵢ^{(s)} η ⊗ Fᵢ^{(t)} ζ` in `M₁ ⊗ M₂` is `ẽᵢ`, `f̃ᵢ`-stable and they act on it by the rank-one
tensor product rule modulo `ϖ` (`TensorModule.kashiwaraF_piece_sub`, `kashiwaraE_piece_sub`), the
local form of the rule used in the grand loop.
`CrystalBasis/LocalStrings.lean`, `CrystalBasis/LocalTensorRule.lean`: string decompositions by
weights (`exists_sum_dF_weight`); for lattices stable under `f̃ᵢ` and under `ẽᵢ` only on the weights
above `μ` (`j ≥ 0` steps of `αᵢ`), the string vectors of `x ∈ L ∩ M^μ` lie in `L`
(`mem_of_sum_mem_weight`, cf. [HK] Lemma 5.3.1 (1)), `ẽᵢ`, `f̃ᵢ` preserve `x ⊗ y ∈ L₁ ⊗ L₂`
(`TensorModule.kashiwaraF_tmul_mem`), and act on string vectors by the tensor product rule modulo
`ϖ` (`TensorModule.kashiwaraF_tmul_sub_mem`, `kashiwaraE_tmul_sub_mem`; cf. [HK] Lemma 5.3.2).
`CrystalBasis/GrandLoop/`: Kashiwara's grand loop ([HK] §5.3), completed in `Main` below. `Basic`: the inductive
statements `A(r)`, `B(r)`, `C(r)` (`GrandLoop.PropA`, `PropB`, `PropC`) indexed by depth, local
`ẽᵢ`-stability, and the string lemma (`GrandLoop.exists_string`, [HK] Lemma 5.3.1 (2)). `Tensor`:
string data (`GrandLoop.IsStr`, `exists_isStr`) and the tensor product rule on `L(λ₁) ⊗ L(λ₂)` in
bounded depth (`GrandLoop.fT_tmul`, `eT_tmul`; [HK] Lemma 5.3.2 (2)).
`Embedding`: `ẽᵢ`, `f̃ᵢ` preserve `L(λ₁) ⊗ L(λ₂)` in bounded depth (`GrandLoop.fT_mem_LL`) and
`E(r)` (`GrandLoop.PropE`, `propE_succ`; [HK] Prop. 5.3.3). `Head`: `v_λ ∉ ϖ L(λ)`, the map `S`
with `S f̃ᵢ ≡ f̃ᵢ S` (`GrandLoop.Sh_fT_sub_mem`; Lemma 5.3.6), the tensor rule on `f̃`-words
(`fT_fW_tmul`), `f̃_w (v ⊗ v) ≡ v ⊗ f̃_w v` (`fTw_hwv_tmul`; Lemma 5.3.2 (7)) and Lemma 5.3.4
(`fTw_fund`, for a fundamental weight).
`PropA`: `A(r)` (`GrandLoop.propA_zero`, `propA_one`, `propA_add_two`; [HK] Lemmas 5.3.7, 5.3.8,
Prop. 5.3.9), by descending induction on `N` in `ẽᵢ L(μ) ⊆ ϖ^{-N} L(μ)` over the finite set of the
given weight and the fundamental weights. This locally repairs the false ordinary-operator
identification used to justify [HK]'s uniform bound; it does not refute the truncated rank-one
Kashiwara compatibility or Prop. 5.3.9 (see the module docstring and `ERRATA.md`).
`PropB`: `B(r)` (`GrandLoop.propB_zero`, `propB_one`, `propB_add_two`; [HK] Lemma 5.3.11,
Prop. 5.3.12), with `G(r)` (`GrandLoop.PropG`) and `S f̃_w (v ⊗ v) ≡ f̃_w v` (`Sh_fTw_sub`).
`Stable`: the lattices `Λ_λ = {y ∈ U⁻_ν | y v_λ ∈ L(λ)}` (`GrandLoop.stLat`): `Fᵢ L(λ) ⊆
ϖ^{-|ν| dᵢ} L(λ)` in depth `|ν|` (`pow_smul_F_smul_mem`), `Λ_{λ'+λ} ⊆ Λ_λ` by `E(r)`
(`stLat_add_le`), uniform lower and upper bounds by the monomials `θ_w`, and, over a discrete
valuation ring, `Λ_λ` is independent of `λ` for `λ` large (`GrandLoop.exists_stLat_eq`).
`Dual`: on `U⁻_ν` the Shapovalov forms `G_λ` (`GrandLoop.gF`) and Lusztig's form `G_0`
(`GrandLoop.g0`, nondegenerate by quantum Gabber–Kac, `nondegenerate_g0`); for `λ` large the dual
of the stable lattice for `G_λ` equals its dual for `G_0` (`GrandLoop.exists_dual_stLat_eq`). This
independent stable-lattice argument supplies the comparison needed for [HK] Lemma 5.3.15; it does
not derive Exercise 5.13(b) from (a); that reconstruction remains partial (see `ERRATA.md`).
Generic inputs in `DualLattice`
(`exists_pow_smul_mem_of_mem_dual`, `exists_pow_smul_mem_dual`).
`Purity`: the map `S' : M ⊗ V(λ₂) → M`, `x ⊗ y ↦ (v_{λ₂}, y) x` (`GrandLoop.tensorTail`,
`Fᵢ`-equivariant up to `vᵢ^{-⟨i,λ₂⟩}`), and `Ψ(L(λ₁)_{λ₁-ν} ⊗ v_{λ₂}) ⊆ L(λ₁ + λ₂)` for `λ₁`
large (`GrandLoop.tensorProj_tmul_hwv_mem`, the main step of [HK] Lemma 5.3.15), using
`M^∨∨ = M` for finitely generated full lattices over a PID (`DualLattice.dual_dual_of_fg`,
[HK] Lemma 5.3.13).
`Projection`: the generators `f̃_{w₁} v ⊗ f̃_{i u} v` are `f̃ᵢ z` modulo `ϖ` (`fW_tmul_cons_sub_mem`,
[HK] Lemma 5.3.2 (4), (5); cf. Prop. 5.3.5), and **[HK] Lemma 5.3.15**: `Ψ((L(λ₁) ⊗ L(λ₂))_{λ₁+λ₂-ν})
⊆ L(λ₁ + λ₂)` for `λ₁` large (`GrandLoop.tensorProj_mem_lat_of_large`, Nakayama).
`PropC`: **`C(r)`** (`GrandLoop.propC_zero`, `propC_one`, `propC_add_two`; [HK] Prop. 5.3.16), with
`ẽᵢ (v ⊗ y) ≡ v ⊗ ẽᵢ y` (`eT_hwv_tmul_mem`, Lemma 5.3.11 (1)) and `f̃ᵢ ẽᵢ z ≡ z` for `ẽᵢ z ≢ 0`
(`fT_eT_tmul_sub`, Lemma 5.3.2 (4)); the direction `⟸` goes through `λ₁ + Λⱼ` with `λ₁` large
(`propC_backward_of`) and back to `λ` by `S ∘ Φ`.
`PropDFG`: `D(r)` (`GrandLoop.PropD`, `propD_zero`, `propD_succ`; [HK] Prop. 5.3.17), Lemma 5.3.18
(`mem_smul_lat_of_eK`, `mem_lat_of_eK`), `F(r)` (`propF_succ`, Prop. 5.3.19) and `G(r)` (`propG_succ`,
Prop. 5.3.21). `Main`: **the grand loop**, `A(r)`, …, `G(r)` for all `r` (`GrandLoop.allProp`), for a
discrete valuation ring `A ⊆ k = A[ϖ⁻¹]` with `ϖ ↦ v⁻¹`, `v` transcendental, and fundamental weights.
`Existence`: **existence of crystal bases** ([HK] Thm. 5.1.1): `(L(λ), B(λ))` is a crystal base of
`L_q(λ)` for every dominant `λ` (`GrandLoop.isCrystalBase`), with `L(λ)` free over `A` by its weight
decomposition (`GrandLoop.free_lat`) and `B(λ)` linearly independent by `D(r)`
(`GrandLoop.linearIndependent_base`). `DirectSumExistence`: [HK] Thm. 5.1.2, a module
`M ≅ ⊕ⱼ L_q(λⱼ)` has the crystal base `(ψ(⊕ⱼ L(λⱼ)), ψ̄(⊔ⱼ B(λⱼ)))`
(`IsCrystalBase.exists_of_dfinsupp_equiv`, `GrandLoop.exists_isCrystalBase_of_equiv`).
`HighestWeightForm`: polarization of `(L(λ), B(λ))` for the contravariant form with
`(v_λ, v_λ) = 1`: `(L(λ), L(λ)) ⊆ A` ([HK] Lemma 5.1.5, `GrandLoop.formL_mem`),
`(f̃ᵢu, w) ≡ (u, ẽᵢw)` ((5.3), `formL_fK_sub_eK_mem`), `B(λ)` orthonormal modulo `ϖ`
(Lemma 5.1.6, `formL_fW_fW`), `L(λ) = {u | (u, L(λ)) ⊆ A}` (Prop. 5.1.7 (5.4),
`mem_lat_iff_formL_mem`) and, for `A/ϖA` formally real, `L(λ) = {u | (u, u) ∈ A}`
((5.5), `mem_lat_iff_formL_self_mem`); via the string formulas
`IsContravariant.exists_strings` (`(F^{(j)}η, F^{(j)}ζ) = cⱼ(n)(η, ζ)`, `cⱼ(n) ∈ 1 + ϖA`).
`Uniqueness`: a crystal lattice of `L_q(λ)` with `L_λ = A v_λ` is `L(λ)` (`GrandLoop.eq_lat_of_isCrystalLattice`,
[HK] Lemma 5.2.2 (2)), and a crystal base `(L(λ), B)` with `v_λ + ϖ L(λ) ∈ B` has `B = B(λ)`
(`GrandLoop.eq_base_of_isCrystalBase`, [HK] Lemma 5.2.3; our argument uses that `B(λ) ⊆ B` spans).
`DirectSumUniqueness`: [HK] Lemma 5.2.2 (1) (`GrandLoop.exists_sub_smul_hwv_mem_smul_lat`:
`U(λ) = F v_λ`; `GrandLoop.exists_sub_smul_hwv_mem_lat`: `W(λ) = F(q) v_λ + L(λ)`; on weight vectors
`mem_smul_lat_of_eK_of_ne`, `mem_lat_of_eK_of_ne`) and [HK] Lemma 5.2.4 for `⊕ⱼ V(λⱼ)`, any family
(`exists_sub_smul_hwv_mem_smul_dsSum`, `exists_sub_smul_hwv_mem_dsSum`, `GrandLoop.eq_dsSum`;
freeness of `L'` not needed), with the relative criterion `mem_lat_of_kashiwaraE_stable`.
`DirectSumAut`, `DirectSumNormalize`, `CrystalBaseIsomorphism`, `CrystalBaseUniqueness`:
**[HK] Thm. 5.2.1** (`GrandLoop.exists_equiv_of_isCategoryOInt`): for `M` in `𝒪_int` and a crystal
base `(L, B)` of `M` there are dominant `λⱼ` and an isomorphism `⊕ⱼ V(λⱼ) ≃ M` mapping
`⊕ⱼ L(λⱼ)` onto `L` and `⊔ⱼ B(λⱼ)` onto `B`, with any number of summands. The form with a given
isomorphism `ψ : ⊕ⱼ V(λⱼ) ≃ M` is `GrandLoop.exists_equiv_of_isCrystalBase`
(`GrandLoop.exists_autEquiv_of_isCrystalBase` for `M = ⊕ⱼ V(λⱼ)`), under the hypothesis that each
summand lies below finitely many summands (`GrandLoop.summandsAbove`; automatic for finite `J`,
and for `M` in `𝒪_int` by `GrandLoop.finite_summandsAbove_of_isCategoryOInt`). The automorphisms
`GrandLoop.autEquiv` extend linear automorphisms of the span of the `v_{λⱼ}` of one weight;
`GrandLoop.exists_normalize` moves these `v_{λⱼ}` onto lifts of elements of `B`, and
`GrandLoop.IsSplit.exists_pullback` splits off the summands of a maximal weight among the remaining
ones. [HK] repeat this step; with infinitely many summands the repetition is a Zorn's lemma
argument on partial splittings (`GrandLoop.SplitStage`, `GrandLoop.exists_isLatticeIso`). The
strategy is [HK]'s, with projections onto summands in place of complements; the details are ours.
`CrystalDecomposition`: **the crystal of a crystal base in `𝒪_int`** ([Kas] §4.5, (4.6)): for `M`
in `𝒪_int` with a crystal base `(L, B)`, the crystal of `B` is isomorphic to the disjoint union
`⊔ⱼ B(λⱼ)` of the crystals of the `L_q(λⱼ)`, and its highest weight elements are exactly the images
of the `u_{λⱼ}`, of weight `λⱼ` (`GrandLoop.exists_crystalEquiv_sigma_of_isCategoryOInt`); hence it
is normal relative to the path model (`GrandLoop.isNormal_crystal_of_isCategoryOInt`, `_'` for the
standard real realization, `_ratFunc` over `ℚ(v)` with no hypothesis left). Ingredients: an
isomorphism of crystal bases ([HK] Def. 4.2.9 (2)) induces an isomorphism of crystals
(`IsCrystalBase.crystalEquivOfEquiv`), and the crystal of `(⊕ⱼ Lⱼ, ⊔ⱼ Bⱼ)` is `Crystal.sigma`
of the crystals of the `(Lⱼ, Bⱼ)` (`IsCrystalBase.sigmaCrystalEquiv`). The same theorem returns the
module isomorphism `⊕ⱼ L_q(λⱼ) ≅ M` ([HK] Thm. 5.2.1). `QuantumGroup/CategoryOIntTensor.lean`:
`L_q(Λ)` lies in `𝒪_int` for dominant `Λ` (`IrreducibleModule.isCategoryOInt`) and `𝒪_int` is
closed under tensor products (`TensorModule.isCategoryOInt`, via the weight pieces
`M₁_{Λ₁} ⊗ M₂_{Λ₂}`). `GrandLoop/TensorDecomposition.lean`: **[Kas] Prop. 4.2**
(`GrandLoop.nonempty_tensor_equiv_dfinsupp`): for dominant `μ`, `ν`,
`L_q(μ) ⊗ L_q(ν) ≅ ⊕_b L_q(ν + wt b)` as `U`-modules, over the `b ∈ B(μ)` with
`εᵢ(b) ≤ ⟨i, ν⟩` for all `i`. Kashiwara's `V(λ) ⊗ V(μ)` corresponds to `L_q(μ) ⊗ L_q(λ)` here,
since the library's coproduct is Lusztig's. The theorem is stated under the grand-loop hypotheses
(`v` transcendental, a discrete valuation ring `A` with `ϖ ↦ v⁻¹`, fundamental weights);
`GrandLoop.nonempty_tensor_equiv_dfinsupp_ratFunc` is Kashiwara's setting `ℚ(v)` with no
hypothesis left. Ingredients: the tensor product rule
(`TensorModule.isCrystalBase_tensor_integrable`, `TensorModule.nonempty_crystalEquiv_integrable`),
the crystal decomposition above, and the highest weight elements of a tensor product of crystals
(`Crystal.exists_equiv_isHighestWeight_tensor`, from [Kas] Lemma 4.1).
`CrystalBasis/StringComparison.lean`, `GrandLoop/{InfinityString,InfinityCompare}`: towards `B(∞)`
([Jan] 10.4–10.9 in this library's conventions). For `x = Σⱼ Fᵢ^{(j)} ηⱼ` with small components
`f̃ᵢ Fᵢ^{(a)} x ≡ Fᵢ^{(a+1)} x` (`IntegrableSl2.IsKashiwaraStable.fTilde_dF_sub_mem`); `ᵢr ∘ rⱼ = rⱼ ∘ ᵢr`
(`LusztigF.lDeriv_rDeriv`); `Eᵢ^m (y⁻ v_λ) = cᵢ^m (rᵢ^m y)⁻ v_λ` for `ᵢr(y) ∈ J`
(`GrandLoop.E_pow_ev_of_lDeriv`); for homogeneous `u ∈ U⁻` and `⟨i, λ⟩` large,
`π_λ(f̃ᵢ u) ≡ f̃ᵢ π_λ(u)`, `π_λ(ẽᵢ u) ≡ ẽᵢ π_λ(u)` modulo `ϖ L(λ)` (`GrandLoop.exists_evq_kashiwara_sub_mem`,
[Jan] 10.6 (b)); for all dominant `λ`, `π_λ(L(∞)) ⊆ L(λ)` and `π_λ(f̃ᵢ b) ≡ f̃ᵢ π_λ(b)` on the generators
of `L(∞)` (`GrandLoop.evq_mem_lat_of_mem_latticeInf`, `GrandLoop.evq_fWord_mem_and_sub_mem`; [Jan] Prop. 10.9).
`GrandLoop/InfinityLattice`: for `⟨j, λ⟩ ≥ |ν|`, `π_λ` maps `L(∞)_{-ν}` onto `L(λ)_{λ-ν}` (`GrandLoop.exists_evq_eq`, Nakayama)
and `u ∈ L(∞) ↔ π_λ(u) ∈ L(λ)`, `u ∈ ϖL(∞) ↔ π_λ(u) ∈ ϖL(λ)` on `U⁻_{-ν}` (`mem_latticeInf_iff`, `mem_smul_latInf_iff`;
[Jan] Thm. 10.10 (a)); `ẽᵢ L(∞) ⊆ L(∞)` (`kashiwaraE_mem_latticeInf`, Thm. 10.10 (b)); `0 ∉ B(∞)` (`fWi_notMem`,
Prop. 10.11 (a)).
`GrandLoop/InfinityBase`: `(L(∞), B(∞))` is a crystal base of `U⁻` ([KS97] Def. 2.3.2; [Jan] 10.11, 10.12): `B(∞)` spans
`L(∞)/ϖL(∞)` with distinct elements of one weight independent (`span_BInf`, `coeff_mem_of_sum_fWi_mem`), `ẽᵢ B(∞) ⊆ B(∞) ∪ {0}`,
`f̃ᵢ B(∞) ⊆ B(∞)`, `f̃ᵢ b = b' ↔ ẽᵢ b' = b` (`eQInf_mem_BInf`, `fQInf_mem_BInf`, `fQInf_eq_iff`), and the crystal `B(∞)`
(`crystalInf`, [KS97] Example 3.1.3).
`GrandLoop/InfinityProj`: `π̄_λ : B(∞) → B(λ) ∪ {0}` commutes with `ẽᵢ` where nonzero (`evq_kE_fWi_sub_mem`, [Jan] 10.13) and is
injective on `{b | π̄_λ(b) ≠ 0}` (`fWi_sub_mem_of_fW_sub_mem`, [Jan] Prop. 10.14).
`LusztigF/Reverse`: the anti-automorphism `σ` of `'f` (`rev`; `rᵢ ∘ σ = σ ∘ ᵢr`, `(σx, σy) = (x, y)`, `σ(J) ⊆ J`).
`GrandLoop/InfinityForm`: polarization of `(L(∞), B(∞))` ([Kas91] Prop. 5.1.2): `(L(∞), L(∞)) ⊆ A` (`formU_mem`),
`(f̃ᵢu, w) ≡ (u, ẽᵢw)` (`formU_kF_sub_kE_mem`), `B(∞)` orthonormal modulo `ϖ` (`formU_fWi_fWi`).
`GrandLoop/InfinityStar`: for `A/ϖA` formally real, `L(∞) ∩ U⁻_{-ν} = {u | (u, u) ∈ A}` (`mem_latInf_iff_formU_mem`,
[Kas91] Prop. 5.1.3) and `L(∞)* = L(∞)` for the anti-automorphism `*` of `U⁻` (`starU`, `starU_mem_latInf`, Prop. 5.2.4).
`GrandLoop/InfinityWall`: the Shapovalov forms at a wall (`⟨i, λ⟩ = 0`, `⟨j, λ⟩ ≫ 0`): `G_{zᵂ}(x, y) = (x, y⁰)` (`shapZ_zWall_eq_formU`),
`(π_λ x, π_λ y)_λ ≡ (x, y⁰)` (`exists_form_evq_sub_formU`), and `π_λ(P) ∉ ϖL(λ)` for `P ∈ L(∞) ∖ ϖL(∞)`, `e''ᵢ P = 0` (`evq_notMem_smul_lat`).
`GrandLoop/InfinitySlice`: `((z, ·) ⊗ 1)(y⁻ (x ⊗ y')) = (z, x) y⁻ y'` for `(z, ·)` vanishing below `x` (`TensorModule.prL_minusHom_smul_tmul`).
`GrandLoop/InfinityStarB`: **`B(∞)* = B(∞)`** for `A/ϖA` formally real ([Kas93a] Thm. 2.1.1; `starU_fWi_sub_mem`, `exists_fWi_sub_starU_mem`), from
[Kas93a] Prop. 2.1.2 (`rmulF_sub_mem_of_sub_mem`: `P fᵢ^{(m)} ∈ B(∞)` for `P ∈ B(∞)`, `e''ᵢ P = 0`), proved with `T = Φ ∘ π_{μ+λ}`, the slice formula, the
nonvanishing at a wall, formal reality and the orthonormality of `B(∞)`, without `ℤ`-forms or global bases (our argument).
`GrandLoop/InfinityStarOps`: `ẽᵢ* = * ẽᵢ *`, `f̃ᵢ*` on `U⁻` (`kEs`, `kFs`); for `j ≠ i` they commute exactly with `ẽⱼ`, `f̃ⱼ` (`kE_kEs`, `kF_kEs`, `kE_kFs`, `kF_kFs`;
[Kas93a] Cor. 2.2.2 for `j ≠ i`, here by a direct computation), and `ẽⱼ`, `f̃ⱼ` preserve `ker e''ᵢ`.
`GrandLoop/InfinityPsi`: `*`-string data of `B(∞)` (`exists_starStr`, unique by `eq_of_rmulF_sub_mem`), `εᵢ(π̄_λ b) = εᵢ(b)` (`kE_pow_of_isStr`), and the rule for `ẽᵢ` on
`b = f̃ᵢ*ᵐ b₀`, `ẽᵢ* b₀ = 0` ([Kas93a] Thm. 2.2.1, `j = i`): `ẽᵢ b = f̃ᵢ*ᵐ ẽᵢ b₀` if `φᵢ(b₀) ≥ m`, `f̃ᵢ*ᵐ⁻¹ b₀` otherwise (`kE_rmulF`).
`GrandLoop/InfinityPsiEmb`: **the strict embeddings `Ψᵢ : B(∞) → B(∞) ⊗ Bᵢ`**, `f̃ᵢ*ᵐ b₀ ↦ b₀ ⊗ f̃ᵢᵐ bᵢ`, `u_∞ ↦ u_∞ ⊗ bᵢ` ([Kas93a] Thm. 2.2.1 (i),
[KS97] Thm. 3.2.2 (1); `psiInfHom`, `psiInf_injective`, `psiInf_one`), with image in `B(∞) × {f̃ᵢⁿ bᵢ}` and some `n > 0` for `b ≠ u_∞`
(`psiInf_snd_nonpos`, `exists_psiInf_snd_neg`).
`GrandLoop/InfinityPsiStar`: `*` and `f̃ᵢ* = * f̃ᵢ *` on `B(∞)` (`starInf`, `fsInf`); if `Ψᵢ(b) = b' ⊗ f̃ᵢⁿ bᵢ` then `εᵢ(b*) = n`, `εᵢ(b'*) = 0`, `b = f̃ᵢ*ⁿ b'`
(`psiInf_star`), `Ψᵢ(f̃ᵢ* b) = b' ⊗ f̃ᵢⁿ⁺¹ bᵢ` (`psiInf_fsInf`), `Im Ψᵢ = {b ⊗ f̃ᵢⁿ bᵢ | εᵢ(b*) = 0}` (`exists_psiInf_eq_iff`) and uniqueness of `Ψᵢ`
(`eq_psiInfHom`) ([Kas93a] Thm. 2.2.1 (i)–(iii), [KS97] Thm. 3.2.2).
`Crystal/KashiwaraSaito`: **the Kashiwara–Saito characterization** ([KS97] Prop. 3.2.3): two crystals with the data (1)–(7) (`Crystal.KSData`: weights in `Q₋`,
a unique element `b₀` of weight `0` with `εᵢ(b₀) = 0`, integral `εᵢ`, strict embeddings `Ψᵢ : B → B ⊗ Bᵢ` with image in `B × {f̃ᵢⁿ bᵢ}` and some `n > 0` for `b ≠ b₀`) are
isomorphic when the simple roots are independent (`Crystal.KSData.equiv`; our proof, by induction on word length instead of the infinite tensor product of [KS97]).
`GrandLoop/InfinityKS`: `B(∞)` satisfies them (`ksDataInf`), so any such crystal is `≅ B(∞)` (`equivInf`, `equivInf_b₀`).
`Crystal/Similarity`: `m`-similarities of crystals (`Crystal.Similarity`: weights, `εᵢ`, `φᵢ` times `m`, `ẽᵢ ↦ ẽᵢᵐ`, `f̃ᵢ ↦ f̃ᵢᵐ`; [Kas96] (3.1), (3.2)),
tensor products of similarities, and the scaled Kashiwara–Saito comparison `Crystal.KSData.similarity` (`f̃_w b₀ ↦ f̃_{wᵐ} b₀'`, injective); hence
`GrandLoop.similarityInf`, the similarity `S_m : B(∞) → B(∞)` of [Kas96] Thm. 3.2 (our proof by word induction instead of the infinite tensor product).
`Crystal/TensorPower`: tensor powers `B^{⊗n}` (`Crystal.tensorPow`), refinement `Similarity.powMap`, the string lemma `fIter_replicate` and colour-wise
relations `IsColourRel`. `Crystal/SimilarityComparison`: **Kashiwara's comparison argument** ([Kas96] §4, (4.5)–(4.8)) for abstract crystals with
similarity data (`Crystal.SimilarityData`: seminormal, generated by `b₀`, injective `T_m : B → B^{⊗m}`, unique extremal elements `u_μ` on the orbit of
`Λ` with `εᵢ(u_μ) = 0` for `⟨μ, αᵢ^∨⟩ ≥ 0`): word relations agree (`fWord_eq_fWord_iff`, `fWord_eq_none_iff`) and the crystals are isomorphic
(`existsUnique_equiv`); the choice of `m` "with sufficiently many divisors" is made explicit by refinement (our argument).
`Crystal/Extremal`: in a seminormal crystal generated by `b₀`, every weight of the orbit of `wt b₀` under the simple reflections has a unique element
(`existsUnique_wt_of_orbit`), with `εᵢ = 0` when `⟨μ, αᵢ^∨⟩ ≥ 0` (`ε_eq_zero_of_orbit`, given `CartanDatum.RootSign`, proved for realizations:
`Realization.rootSign_cartanDatum`) ([Kas96] (4.7); our argument via Kashiwara's `Sᵢ`). `Path/Similarity`: Littelmann's `B(Λ)` (realization over `ℝ`)
carries similarity data (`Realization.pathSimilarityData`): stretching factors through concatenation `B(Λ)^{⊗m} ↪ {paths}` (`concatPow`), lifted by
`Similarity.exists_lift`; similarities out of highest weight crystals are injective (`Similarity.injective_of_fWord`).
`Crystal/SimilarityEmbedding` (`Similarity.exists_of_isWeakEmbedding`) and `GrandLoop/HighestWeightSimilarity`: the crystal `crystalHW` of
`(L(λ), B(λ))`, generated by `topHW` (`fWord_crystalHW`), the weak embedding `jHW : B(λ) → B(∞)` (`isWeakEmbedding_jHW`, from `π̄_λ`) and
**[Kas96] Thm. 3.1** `exists_similarityHW` (`S_λ : B(λ) → B(mλ)`), deduced from `similarityInf` as in [Kas96].
`CrystalBasis/TensorIndependence`: pure tensors of basis classes are nonzero and distinct in `(L₁ ⊗ L₂)/ϖ(L₁ ⊗ L₂)` for free lattices, without
finite-dimensionality (`TensorModule.mk_eq_of_tmul_sub_mem`, `mk_tmul_notMem`; our argument via coordinate functionals).
`GrandLoop/HighestWeightTensor`: the strict embedding `B(λ₁ + λ₂) → B(λ₂) ⊗ B(λ₁)`, `u ↦ u ⊗ u` (`tensorHWHom`, from `Φ` and the tensor product
rule; `εᵢ`, `φᵢ` on `B(λ)` from string data, `ε_crystalHW_of_isStr`), `B((n+1)λ) → B(λ)^{⊗(n+1)}` (`powHW`) and the injective similarities
`B(λ) → B(λ)^{⊗(n+1)}` (`exists_similarityPowHW`, [Kas96] proof of Thm. 4.1). `Crystal/MapDatum`: crystals pushed forward along morphisms of Cartan
data (`CartanDatum.Hom`, `Crystal.mapDatum`). `GrandLoop/PathComparison`: **the crystal of `L_q(λ)` is Littelmann's path crystal**
([Kas96] Thm. 4.1): for a realization `P` over `ℝ` and a morphism of Cartan data `ψ` from the root datum to `P`, `ψ_* B(λ) ≅ B(π_{ψ λ})` by a unique
isomorphism `u_λ ↦ π_{ψ λ}` (`existsUnique_equiv_pathCrystal`, from `similarityDataHW` and `pathSimilarityData`); hence `ψ_* B(λ)` is normal
(`isNormal_crystalHW`, via `Crystal.IsNormal.of_equiv`). Hypotheses: those of the grand loop and `A/ϖA` formally real (for `B(∞)`). Such a `ψ` exists for every `X`-regular root datum: `CrystalBasis/RealizationHom`
constructs `LusztigCartanDatum.RootDatum.stdHom` into the standard real realization of the Cartan matrix (extending the root
coordinates from the root lattice by Baer's criterion), giving `existsUnique_equiv_pathCrystal'`, `isNormal_crystalHW'` with no
morphism assumed. `GrandLoop/RatFunc`: all hypotheses hold in Kashiwara's setting `k = ℚ(v)`, `A = ℚ[v⁻¹]_{(v⁻¹)}`, `ϖ = v⁻¹`,
`A/ϖA = ℚ`, for every Cartan datum with finite index set and the root datum `LusztigCartanDatum.extendedRootDatum`
(`Y = ℤ^I × ℤ^I`, `X`-regular with fundamental weights): `existsUnique_equiv_pathCrystal_ratFunc`, `isNormal_crystalHW_ratFunc`.
`Crystal/StrictHomConnected.lean`, `GrandLoop/StrictHom`: [HK] Prop. 4.5.8, a strict morphism
from a crystal generated by a highest weight element to a connected crystal is bijective
(`Crystal.StrictHom.bijective_of_fWord`, `equivOfFWord`), in particular from the crystal `B(λ)` of
`L_q(λ)` (`GrandLoop.crystalHW_strictHom_bijective`, `GrandLoop.crystalHWEquivOfStrictHom`).
`QuantumGroup/ShapovalovLimit.lean`: the Shapovalov form of `M_q(Λ)` pulled back to `'f` is the
member `zᵢ = vᵢ^{-2⟨i,Λ⟩}` of a family of forms `G_z` with `G_z(θᵢx, y) = G_z(x, (Lᵢ - zᵢRᵢ)y)`
(`VermaModule.shapF_θ_mul`, `shapF_eq_shapZ`; from [Lus] Prop. 3.1.6), `G_0` is Lusztig's form
(`form_eq_shapZ_zero`, [Lus] 1.2.13 (a)), and on words of bounded length `G_z ≡ G_0` modulo `zᵢ`
up to a fixed power of `ϖ` (`exists_shapZ_sub_mem`). Hence [Lus] Prop. 19.3.7: `(x⁻ v_Λ, y⁻ v_Λ)` in `L_q(Λ)` converges
`ϖ`-adically to `(x, y)` as `⟨i, Λ⟩ → ∞` (`IrreducibleModule.exists_form_minusHom_sub_mem`;
`k = A[ϖ⁻¹]`, `ϖ ↦ v⁻¹`, which is convergence in `ℚ((v⁻¹))` for `A = ℚ[v⁻¹]_{(v⁻¹)}`). `CrystalBasis/DualLattice.lean`: dual lattices
of bilinear forms, their stability under perturbation (`DualLattice.dual_eq_of_sub`) and
stabilization of decreasing lattices over a discrete valuation ring (`DualLattice.exists_stable`).
These are the inputs for the comparison of `L(λ)` with its dual lattice ([HK] Lemma 5.3.15), whose
printed proof relies on [HK] Exercise 5.13.
`CrystalBasis/TensorCrystalEquiv.lean`: Kashiwara's tensor product rule on classes
(`IntegrableSl2.IsCrystalBase.fTildeQ_tmulQ`, `eTildeQ_tmulQ`; at the `U`-level
`TensorModule.fQ_tmulL`, `eQ_tmulL`) and **the crystal of `B₁ ⊗ B₂` is the tensor product of
crystals** (`TensorModule.nonempty_crystalEquiv`: `crystal (B₁ ⊗ B₂) ≅ Crystal.tensor (crystal B₂)
(crystal B₁)`, factors exchanged by Lusztig's coproduct); `Crystal.equivOfE` (a bijection of
seminormal crystals commuting with the `ẽᵢ` and weights is an isomorphism).
`CrystalBasis/TensorProductRuleIntegrable.lean`: **[HK] Thm. 4.4.1 for arbitrary integrable
modules** (HK state it for `𝒪_int`; no finite-dimensionality), at `c = ϖ` for a local ring `A`
with `k = A[ϖ⁻¹]`, `ϖ ↦ v⁻¹`: `L₁ ⊗ L₂` is a crystal lattice
(`TensorModule.isCrystalLattice_tensor`; freeness from `A`-bases of `L₁`, `L₂`), `B₁ ⊗ B₂` is an `A/ϖA`-basis of its reduction
(`TensorModule.linearIndependent_base`, `span_base_eq_top`), every element of a crystal base is the
class of a string vector (`IsCrystalBase.exists_string`, [HK] Prop. 4.2.11 (3)), the tensor
product rule (`TensorModule.fQ_tmulL_integrable`, `eQ_tmulL_integrable`, from the local rule
`kashiwaraF_tmul_sub_mem` instead of [HK] Thm. 4.4.3), the crystal base
(`TensorModule.isCrystalBase_tensor_integrable`) and its crystal
(`TensorModule.nonempty_crystalEquiv_integrable`: `crystal (B₁ ⊗ B₂) ≅ crystal B₂ ⊗ crystal B₁`).
`Crystal/TensorHighestWeight.lean`: [HK] Cor. 4.4.4 for seminormal crystals
(`Crystal.IsSeminormal.isHighestWeight_tensor_iff`: `b₁ ⊗ b₂` is maximal iff `ẽᵢ b₁ = 0` and
`εᵢ(b₂) ≤ ⟨hᵢ, wt b₁⟩` for all `i`; `isHighestWeight_fst_of_isHighestWeight_tensor`: part (2)).
Remaining for `Tᵢ`: faithfulness of the Artin action (not pursued). [Lus] 41.1.6 is proved
(`PBWSignedCrystal.existsUnique_canonical_congruence`).
At roots of unity the braid relations hold on Lusztig's `_S U̇` (`Modified.isBraidLiftable_braidR`,
[Lus] 41.1.8); for `U` over a field at a root of unity (`braidEquivOfGeneric`, no divided powers)
they are proved under `BraidOuterCondition`.
`LusztigF/Bar.lean` constructs coefficient bar on `RatFunc K` and the semilinear ring
involution on the actual free algebra `'f`, fixing every generator divided power and
divided-power Serre element. Quantum factorials at `X^d` are nonzero for `d > 0`.
`LusztigF/BarQuotient.lean` proves stability of the actual two-sided Serre ideal and
descends bar to the Serre quotient for arbitrary index types. Over `ℚ(X)` and finite
index type, it also descends to the existing form-radical quotient through quantum
Gabber–Kac. Both ring involutions are coefficient-semilinear, compatible with projection,
and fix generator divided powers. These are generic-parameter results, not global bases.
`LusztigF/IntegralForm.lean` embeds `ℤ[X,X⁻¹]` into `ℚ(X)` and constructs the actual
divided-power-generated integral subalgebras in both quotients. They span the generic
algebras over `ℚ(X)` and are bar-stable, with restricted Laurent-semilinear ring involutions.
Serre results allow arbitrary index types; radical construction and spanning use decidable
equality, and radical bar additionally retains finite index. This does not prove freeness,
an integral basis or a scalar-extension isomorphism. Global bases, and with them `𝒜`-bases of
the integral form (the canonical basis, [Lus] Thm. 14.4.3), are constructed in
`CrystalBasis/Global/` (see "Global basis of `f`" under "Status and open threads"). No
arbitrary scalar specialization is inferred.
The radical descent retains the existing radical-equals-Serre-ideal theorem's finite-index
and characteristic-zero/generic-parameter hypotheses.
`Sl2/CrystalLattice.lean` constructs the actual divided-power basis of every type-1
`simpleRep X n 1` over `ℚ(X)`, including `n=0`, with the required inverse-factorial scaling.
It proves a coefficient-semilinear involutive module bar fixing this basis and compatible
with represented `E,F` and `K_μ ↦ K_{-μ}`. It also constructs a free full lattice over the
actual localization `ℚ[X]_(X)`, stable under explicit rank-one Kashiwara string shifts.
The basis is bar-fixed; the local lattice is **not** bar-stable (bar sends `X b₀` to
`X⁻¹ b₀`). `Sl2/GlobalBasis.lean` constructs evaluation at zero and proves its kernel is
`(X)`, identifies the independently defined multiplication image `XL` with the lattice
residue kernel, and constructs the actual quotient basis with descended string operators.
It proves the scalar intersection `ℚ[X,X⁻¹] ∩ A₀ ∩ bar(A₀) = ℚ`, then bijectivity of the
actual projection `L ∩ bar(L) ∩ V_{ℚ[X,X⁻¹]} → L/XL`. Its unique global lifts are exactly
the represented divided powers of the highest vector and are bar-fixed. This is a proved
rational balanced triple for every positive type-1 rank-one module `simpleRep X n 1`,
including `n=0`, not an assumed balancedness interface. The argument is reconstructed independently
of Kashiwara's. This rank-one file asserts nothing in general rank; the general-rank global
bases are in `CrystalBasis/Global/`.
Finite-dimensional quantum `sl₂` exhaustion (`Sl2/Classification/Equivalence.lean`):
`LieLean.QuantumGroup.Sl2.irreducible_iff_equiv_simpleRep` identifies every nonzero finite-dimensional
irreducible representation over any field, for nonzero `v` of infinite multiplicative order,
with some `simpleRep v n σ`, `σ² = 1` ([Jan] Thm. 2.6, same generality). Both signs are retained;
no characteristic-zero or type-1 hypothesis is imposed. The highest vector comes from nilpotence
of `E`, `F` (`Module.End.isNilpotent_of_q_commute`, a determinant argument) and an induction on
the length of `F`-strings (`Sl2.exists_highestVector_of_F_pow_eq_zero`) instead of Jantzen's
Prop. 2.3. Parameter uniqueness
(`Sl2/Classification/Uniqueness.lean`, `LieLean.QuantumGroup.Sl2.simpleRep_equiv_iff`) proves that
`L(n, σ)` and `L(m, τ)` are equivalent exactly when `n = m` and `σ = τ`. Thus the finite-dimensional classification is complete
up to equivalence under the stated generic-parameter hypotheses. Classification of arbitrary
infinite-dimensional simple modules is not claimed. Future simplification: unify the two
q-integer families in
`QBinomial.lean` (`qInt`/`qBinomial` over a field vs `qIntU`/`qBinomialU` over a ring with a
unit; currently linked by `map_qNatU`, `map_qBinomialU`). Quantum target 2 and characters
(`QuantumGroup/Character.lean`, `IrreducibleCharacter/*`; `v` transcendental, `Λ` dominant):
`VermaModule.maxSubmodule_eq_fPowSubmodule` (`M'_q(Λ) = Σᵢ U Fᵢ^{⟨i,Λ⟩+1} v_Λ`),
`FPowQuotient.equivIrreducibleModule` (`L̃_q(Λ) ≅ L_q(Λ)`),
`IrreducibleModule.finrank_weightSpace_eq` (`dim L_q(Λ)_{Λ-ν} = dim L(Λ)_{Λ-ν}`), with `_ratFunc`
versions; proof (reconstructed) by the same specialization argument as quantum Gabber–Kac.


For symmetrizable `A`: `U_q(𝔤)` over `ℚ(v)` (Drinfeld–Jimbo presentation with the realization's
`𝔥`, or Lusztig's `K_μ`), Hopf algebra structure, triangular decomposition; Lusztig's algebra
`f` with its bilinear form and the quantum Serre relations; Lusztig's braid group action `Tᵢ`;
highest-weight modules `L_q(λ)` and equality of characters with `L(λ)` for `λ` dominant
integral; Lusztig's canonical basis / Kashiwara's global basis (proved for `f`, `L_q(λ)` and
`U̇`; see "Global basis of `f`" under "Status and open threads").

### M16. Contragredient Lie superalgebras  `[x]`  ([Kac78])

**[Kac78]** V. G. Kac, *Infinite-dimensional algebras, Dedekind's η-function, classical Möbius
function and the very strange formula*, Adv. Math. **30** (1978), 85–136. Tracking issue #312.

Target: Kac78 Thm. 1 (character formula for integrable highest-weight modules of `G(A, τ)`,
`A` symmetrizable, `aᵢⱼ` even for `i ∈ τ`) and Thm. 2 (a) denominator identity, (c)
`L(Λ) = M(Λ)/Σ U fᵢ^{Λ(hᵢ)+1} v_Λ`. The Weyl group and `ρ` are those of `A`, so with M8 this
gives `ch L_{G(A,τ)}(Λ) = ch L_{𝔤(A)}(Λ)`. Mathlib has no Lie superalgebras: the encoding works in
the enveloping algebra of `G̃(A, τ)`.

Done: `Matrix.Realization.SuperEnveloping` (`KacMoody/Super/Enveloping.lean`; generators,
super-commutator relations, `lift`, `hom_ext`), `Matrix.IsSuperAdmissible`; the tensor-algebra
representation `SuperEnveloping.tensorRep` (`Super/TensorRep.lean`), with `fAlg_injective` (the `fᵢ`
generate a free subalgebra) and `h_injective`; Verma modules `SuperEnveloping.Verma`
(`Super/Verma.lean`; universal property `Verma.lift`, `Verma.toTensorEquiv : M(Λ) ≃ T(V)`, from
`exists_sub_fAlg_mem_vermaIdeal`: `U = fAlg(T(V)) + vermaIdeal Λ`).
Gradings (`Super/Grading.lean`): the parity involution `SuperEnveloping.parity`, the super
commutator `superBracket`, and the weight decomposition `U = ⊕_μ U_μ` (`iSup_weightSpace`,
`iSupIndep_weightSpace`).
Triangular decomposition (`Super/Triangular.lean`): the super Jacobi identity for homogeneous
elements (`superBracket_jacobi`), `ñ₊ = nPlus` (iterated super commutators of the `eᵢ`), the
Chevalley involution `omega` (`ω² = σ`) and `ñ₋ = nMinus = ω(ñ₊)`, the stability statements
`[eⱼ, ñ₊] ⊆ ñ₊`, `[𝔥, ñ₊] ⊆ ñ₊`, `[fₖ, ñ₊] ⊆ ñ₊ + 𝔥` and their `ω`-images, and directness of
`ñ₋ + 𝔥 + ñ₊` (`eq_zero_of_add_add_eq_zero`).
`G̃ = ñ₋ + 𝔥 + ñ₊` inside `U` (`Super/Auxiliary.lean`, `gTilde`): closed under the super
commutator (`superBracket_mem_gTilde`), `ñ₊ ⊆ ⨁_{α ∈ Q₊ \ 0} U_α` and `ñ₋ ⊆ ⨁ U_{-α}`
(`nPlus_le_iSup_weightSpace`, `nMinus_le_iSup_weightSpace`), `G̃ ∩ U_0 = 𝔥`
(`gTilde_inf_weightSpace_zero`) and `[ñ₊ ∩ U_α, ñ₋ ∩ U_{-α}] ⊆ 𝔥` (`superBracket_mem_range_h`).
The maximal ideal `R` meeting `𝔥` trivially (`Super/MaxIdeal.lean`, `maxIdeal`; ideals of `G̃` as
subspaces `I ⊆ G̃` with `[G̃, I] ⊆ I`, `IsIdeal`): `isIdeal_maxIdeal`, `maxIdeal_inf_range_h`,
`le_maxIdeal`, and `σ(R) ⊆ R` (`parity_mem_maxIdeal`).
The bilinear form on `G̃` (`Super/InvariantForm.lean`, towards Kac78 Prop. 1.5): weight
rescalings `wScale`, the projection `hComp : G̃ → 𝔥`, the form
`(x | y) = (π₀x | π₀y) + (π₀[D x, y] | ρ^∨)` (`invForm`, `D = degInv` dividing by `⟨μ, ρ^∨⟩` on
`U_μ`), vanishing off opposite weights (`invForm_eq_zero`), supersymmetry
`(y | x) = (-1)^{|x||y|}(x | y)` (`invForm_swap`), `(eᵢ | fⱼ) = δᵢⱼ εᵢ` (`invForm_e_f`), and the
statement `[x, y] = (x | y) ν⁻¹(μ)` on `G̃_μ × G̃_{-μ}` (`LieEqForm`, closed under `μ ↦ -μ`).
Root spaces (`Super/RootSpace.lean`): `G̃_α`, `α ∈ Q₊ \ {0}`, is spanned by the iterated super
commutators of weight `α` (`gTilde_inf_weightSpace_rootOf`); `G̃_{αᵢ} = K eᵢ`,
`G̃_{2αᵢ} = K [eᵢ, eᵢ]` and `G̃_{mαᵢ} = 0` for `m ≥ 3` (`mem_weightSpace_root`,
`mem_weightSpace_two_root`, `eq_zero_of_mem_weightSpace_nsmul_root`).
`C_μ` for every `μ` (`Super/InvariantFormLie.lean`, `lieEqForm`: `[x, y] = (x | y) ν⁻¹(μ)` on
`G̃_μ × G̃_{-μ}`), by induction on the height as in [Kac] Thm. 2.2, with the super Jacobi identity;
invariance `(x | [y, z]) = ([x, y] | z)` for triples whose middle element has weight `±αₖ`
(`invTriple_of_root`; the repeated odd generator case uses `G̃_{±2αₖ} = K [eₖ, eₖ]`).
Kac78 Prop. 1.5: the form is invariant on `G̃` (`invForm_superBracket`) and its radical is `R`
(`invForm_eq_zero_of_mem_maxIdeal`, `mem_maxIdeal_iff`).
Root spaces `G̃_μ` (`Super/RootPairing.lean`, `gRoot`): homogeneous of parity `∑ kⱼ τⱼ`
(`isHomog_of_mem_gRoot`, `weightParity`), finite-dimensional (`finiteDimensional_gRoot`), with the form inducing a
perfect pairing `G̃_μ/R × G̃_{-μ}/R → K` (`rootPairing`) and dual bases modulo `R`
(`rootBasis`, `rootCobasis`, `invForm_rootBasis_rootCobasis`, `sub_sum_rootBasis_mem_maxIdeal`,
`sub_sum_rootCobasis_mem_maxIdeal`), the input of the Casimir operator (Kac78 §2.3).
Casimir operator (`Super/Casimir.lean`, Kac78 §2.3–2.4): for a `G(A, τ)`-module `V`
(`IsGModule`: `R` acts by `0`) on which each vector is killed by almost all positive root spaces
(`IsPosFinite`), `casimir S hV' = 2 ν⁻¹(ρ) + T_0 + 2 ∑_{α > 0} T_α` commutes with `U(G̃(A, τ))`
(`casimir_smul`, Prop. 2.7; signs telescope by the super Lemma 2.4, `casimirSum_left`) and acts
by `(λ + 2ρ | λ)` on a vector of weight `λ` killed by the `eᵢ` and on the module it generates
(`casimir_apply_of_e_smul_eq_zero`, `casimir_eq_smul_of_forall_eq_smul`). Computation reconstructed.
Integrable modules (`Super/Integrable.lean`, Kac78 §1.2–1.4): the `𝔰𝔩₂`-triples
`(αᵢ^∨, eᵢ, fᵢ)` (`eᵢ` even) and `(αᵢ^∨/2, eᵢ²/2, -fᵢ²/2)` (`eᵢ` odd) in `U(G̃(A, τ))`
(`isSl2Triple`); for a module on which all `eᵢ`, `fᵢ` act locally nilpotently (`IsIntegrable`),
weights are integral, with `⟨λ, αᵢ^∨⟩ ∈ 2ℤ` for odd `eᵢ` (`exists_int_of_modWeightSpace_ne_bot`,
`exists_int_mul_two_of_modWeightSpace_ne_bot`, Lemma 1.2), and weight multiplicities are
`W`-invariant (`rank_modWeightSpace_weylGroup`, cf. Prop. 1.4 (b)).
Serre relations (`Super/Serre.lean`, Kac78 §1.2): for symmetrizable `A` with `aᵢⱼ` even for odd
`eᵢ`, the Serre elements `(ad eᵢ)^{1-aᵢⱼ} eⱼ`, `(ad fᵢ)^{1-aᵢⱼ} fⱼ` lie in `R`
(`serreE_mem_maxIdeal`, `serreF_mem_maxIdeal`), via the super `𝔰𝔩₂` identity
`superBracket_f_adE_succ` and the analogue of [Kac] Lemma 1.5
(`mem_maxIdeal_of_superBracket_f_eq_zero`); `ω(R) = R` (`omega_mem_maxIdeal`).
Adjoint module (`Super/Adjoint.lean`, Kac78 §1.4): the adjoint representation
`adRep : U(G̃(A, τ)) → End(U)` (`adRep x = [x, -]` on `G̃(A, τ)`, `adRep_of_mem_gTilde`), the
adjoint module `Ad` with submodules `G̃(A, τ)`, `R` and the span of the Serre elements, and
integrability of `G̃(A, τ) / N` for every submodule `N` containing the Serre elements
(`isIntegrable_quotient`; via the Leibniz rule for `ad Eᵢ`, `Eᵢ = eᵢ` or `eᵢ²/2`, with
`[eᵢ, [eᵢ, z]] = eᵢ² z - z eᵢ²` for odd `eᵢ`, `superBracket_superBracket_of_odd`).
**Super Gabber–Kac theorem** (`Super/GabberKac/*.lean`): for symmetrizable `A` with `aᵢⱼ` even
for odd `eᵢ`, `R` is the ideal `S` generated by the Serre elements
(`SuperEnveloping.maxIdeal_eq_serreIdeal`), so `G(A, τ)` is presented by the Chevalley generators,
the relations of `G̃(A, τ)` and the Serre relations. Reconstructed super analogue of the proof of
[Kac] §9.11 / [GK], without a PBW theorem for `G(A, τ)`: a minimal-height `x ∈ R_{-β} \ S` gives
`⟨β, αᵢ^∨⟩ ≤ 0` (`sum_mul_le_zero_of_minimal`, integrability of `G̃/S`); the Verma modules
`GVerma` of `G(A, τ)` have kernel `t ↦ f(t) v̄_Λ` equal to `T(V) f⁻¹(R)`
(`GVerma.fAlg_smul_hwv_eq_zero_iff`); `x` gives a syzygy in `⊕ᵢ M̄(-αᵢ) → M̄(0)` that the Casimir
operator forces into the span of lower syzygies (`mem_lowerSyz_of_e_smul_mem`), whence `x ∈ S`
(`mem_serreIdeal_of_minimal`).
Cancellation (`Super/GabberKac/Cancellation.lean`, any GCM and parity): rank-one integrality
(`exists_nat_of_f_smul_eq_zero`); `f⁻¹(R)` is spanned by lifted iterated super commutators
(`mem_span_sLie_of_mem_fPre`), so `J = T(V) f⁻¹(R)` is a two-sided ideal stable under reversal
(`mul_mem_gIdeal`, `rev_mem_gIdeal`); left and right cancellation of generators modulo `J`
(`mem_gIdeal_of_ι_mul_mem'`, `mem_gIdeal_of_mul_ι_mem'`, via `M̄(ρ/2)`), hence injectivity of
`M̄(-αᵢ) → M̄(0)` (`syzComponent_injective`). Reconstructed, without PBW for `G(A, τ)`.
Integrability at a node (`Super/Integrable.lean`, `Super/GabberKac/IntegrableAt.lean`): the
weight-multiplicity results hold for modules integrable at a single node `i` (`IsIntegrableAt`,
`rank_modWeightSpace_reflection_of_isIntegrableAt`); for symmetrizable `A` and admissible `τ`, a
`G(A, τ)`-module generated by vectors killed by powers of `eᵢ` and `fᵢ` is integrable at `i`
(`isIntegrableAt_of_span`, via the Leibniz rule and the Serre relations in `R`), in particular
`M̄(Λ) / U fᵢᵐ v̄_Λ` for every `Λ` and `m` (`GVerma.isIntegrableAt_quotient`).
Weight multiplicities of Verma modules (`Super/GabberKac/{WeightQuotient,VermaWeights,
CasimirExpansion,Character}.lean`, Kac78 §2): additivity of weight multiplicities along submodules
(`finrank_modWeightSpace_eq_add`), the expansion of the character of a module with a Casimir scalar
in Verma characters (`IsCasimirModule.exists_expansion`), and the character identity
`ch M̄(0) · R = 1` with `R` the denominator of `𝔤(A)` (`vermaChar_mul_denominator`,
`vermaChar_eq_kostantSeries`), hence `dim M̄(Λ)_{Λ-β} = K(β)`, Kostant's partition function of
`𝔤(A)` (`GVerma.finrank_modWeightSpace_sub_eq_kostantPartition`), for symmetrizable `A` and
admissible `τ`. Proof reconstructed after [Kac] §10.4, without a PBW theorem for `G(A, τ)`:
`(1 - e^{-αᵢ}) ch M̄(0)` is `rᵢ`-invariant (integrability of `M̄(0) / U fᵢ v̄₀`), and a maximal
weight `β` of `ch M̄(0) · R - 1` would satisfy both `⟨β, αᵢ^∨⟩ ≥ 0` and `(β + 2ρ | β) = 0`
(Casimir expansion of the one-dimensional `M̄(0) / Σᵢ U fᵢ v̄₀`).
Integrable highest-weight modules (`Super/HighestWeight.lean`, **Kac78 Thm. 2 (c)**): for
symmetrizable `A`, admissible `τ` and `Λ` dominant integral for `G(A, τ)` (`⟨Λ, αᵢ^∨⟩ = nᵢ ∈ ℕ`,
`nᵢ` even for odd `eᵢ`), `L̃(Λ) = M̄(Λ) / Σᵢ U fᵢ^{nᵢ+1} v̄_Λ` is integrable
(`GVerma.isIntegrable_fPowQuotient`), nonzero (`GVerma.fPowSubmodule_ne_top`) and irreducible
(`GVerma.isSimpleModule_fPowQuotient`, `GVerma.isCoatom_fPowSubmodule`), via the rank-one formula
`eᵢ fᵢ^{k+1} v = dₖ₊₁ fᵢᵏ v` (`e_smul_f_pow_smul`, `lowerCoeff`), dominance of highest weights in
modules integrable at a node (`exists_nat_of_e_smul_eq_zero_of_isIntegrableAt`) and the Casimir
operator with [Kac] Lemma 10.3 (`KacMoodyAlgebra.dualBilinForm_add_two_rho_ne`). Kac78 derives
Thm. 2 (c) from the character formula; the direct argument is reconstructed.
Character formula (`Super/CharacterFormula.lean`, **Kac78 Thm. 1**): the character
`IsCasimirModule.character` of a module with a Casimir scalar, the analogue of [Kac] Prop. 9.8
(`IsCasimirModule.coeffAt_character_mul_denominator_ne_zero`: the coefficient of `e^ν` in `R ch V`
vanishes unless `(ν + 2ρ | ν) = c` and `ν` lies in the cones, from the Verma expansion and
`ch M̄(0) R = 1`), and for `Λ` dominant integral with `⟨Λ, αᵢ^∨⟩` even for odd `τᵢ`
`e^ρ R ch L̃(Λ) = ∑_{w ∈ W} (-1)^{ℓ(w)} e^{w(Λ + ρ)}`
(`GVerma.exp_rho_mul_denominator_mul_character`), hence `ch L_{G(A,τ)}(Λ) = ch L_{𝔤(A)}(Λ)`
(`GVerma.character_eq_character`). **Kac78 Thm. 2 (a)** in the form
`e^ρ = ch M̄(0) ∑_{w ∈ W} (-1)^{ℓ(w)} e^{wρ}` (`exp_rho_eq_vermaChar_mul_weylAltSum`; the
denominator of `G(A, τ)` is `ch M̄(0)⁻¹ = R`). Kac78's product form of `ch M̄(0)⁻¹` over even and
odd positive roots needs the root multiplicities of `G(A, τ)`, which are not formalized.
Kac78 Thms. 1, 2 are done at this scope.
Associative super Serre presentation (`Super/SerreAssociative.lean`; symmetrizable `A`, admissible
`τ`): the left ideal `T(V) f⁻¹(R)` of the tensor algebra is the two-sided ideal generated by the
super Serre elements `sᵢⱼ = (ad_τ θᵢ)^{1-aᵢⱼ} θⱼ` (`gIdeal_eq_superSerreIdeal`), so
`f(t) v̄_Λ = 0` in `M̄(Λ)` iff `t ∈ (sᵢⱼ)` (`GVerma.fAlg_smul_hwv_eq_zero_iff_mem_superSerreIdeal`)
and the negative part of `G(A, τ)` has the associative presentation `T(V)/(sᵢⱼ)`; with the Verma
weight multiplicities, `K(ν) + dim (T(V)_ν ∩ (sᵢⱼ)) = #{words of weight ν}`
(`kostantPartition_add_finrank_superSerreIdeal`), the classical input for counting the Serre
relations of covering quantum groups at `π = -1`. Proof: the `U`-submodule `(sᵢⱼ) v̄_Λ` of `M(Λ)`
is killed modulo itself by the Serre ideal of `G̃(A, τ)`, which is `R` by super Gabber–Kac.
Super Shapovalov pairing (`Super/ShapovalovPairing.lean`, same hypotheses): `eᵢ` acts on
`f(y) v̄_Λ` through a twisted Verma-type operator on `T(V)` (`GVerma.e_smul_fAlg_smul_hwv`), and
if `y ∈ T(V)_ν` with `νᵢ ≤ ⟨Λ, αᵢ^∨⟩` pairs to zero with all words of weight `ν`, then
`y ∈ (sᵢⱼ)` (`GVerma.mem_superSerreIdeal_of_twistVermaForm_eq_zero`, via irreducibility of
`L̃(Λ)`, Kac78 Thm. 2 (c)); for a Lusztig Cartan datum the twisted pairing is a sign-character
twist of `LusztigF.vermaForm` (`LusztigF.mem_superSerreIdeal_of_shapovalovMap_eq_zero`). The
weight components of `(sᵢⱼ)` are spanned by the products `a sᵢⱼ b`
(`mem_superSerreIdeal_iff_mem_productSpan`, from the generic
`FreeAlgebra.weightProj_mem_productSpan`, `GabberKac/ProductSpan.lean`). These are the classical
inputs of the dimension count of the covering quantum group at `π = -1`. Reconstructed.

## Deferred and scheduled items

D2 was scheduled by the maintainer on 2026-10-22 and is done. D1 was scheduled by the maintainer on 2026-10-14 (issue #180) and is largely done. The notes
record how each item is approached and what it does and does not make possible.

### D1. Canonical basis of `f` and the remainder of [Lus] 41.1.6

*Status.* Scheduled 2026-10-14 (issue #180). The canonical bases of `f`, `L_q(λ)` and `U̇` are
proved, and so are 41.1.6 (`existsUnique_canonical_congruence`) and 14.3.2 (d). Declarations are listed under
"Global basis of `f`" in "Status and open threads".

*Target.* Lusztig's canonical basis `B` of `f`: the elements `b ∈ 𝒜f` with `b̄ = b` and
`b ≡ b̃ mod v⁻¹ℒ(∞)` for `b̃ ∈ B(∞)`. Equivalently, Kashiwara's global basis: the triple
`(𝒜f, ℒ(∞), bar ℒ(∞))` is balanced. With `B`, the remaining assertion of 41.1.6 follows. That
assertion is the congruence of `θ_h^c` to `±b`, for a unique `b ∈ B`, modulo `v⁻¹ℒ(f)`.

*Done.* Over `ℚ(v)`, for every Cartan datum with finite index set:
- Kashiwara's global bases by the induction of [Kas91] §7: `(G.1)` at every weight
  (`negGlobalAt`) and `(G.2)` for every dominant `λ` (`hwGlobalAt`; `X`-regular root data with
  fundamental weights).
- Lusztig's signed basis and canonical basis of `f`, identified with the global basis
  (`mem_signedBasis_iff`, `canonicalBasisAt_eq_range`): [Lus] 14.2.3, 14.2.5 (a), 14.3.1,
  Thm. 14.3.2 (a)–(d), 14.3.3, Thm. 14.4.3 (a)–(e).
- The canonical basis of `L_q(λ)`: [Lus] Thm. 14.4.11 (`canonicalBasisHWBasis`) and Prop. 19.3.3
  (`isNegLaurent_formL_evq_sub`), for `X`-regular root data.
- The canonical basis of `U̇` and its almost orthonormality: [Lus] Thm. 24.3.3, Thm. 25.2.1
  (a)–(d) (`Modified.modifiedCanonicalBasis`, `Modified.aModifiedCanonicalBasis`), Thm. 26.3.1
  (a), (b) (`Modified.form_modifiedCanonical_sub_mem`, `Modified.mem_signedCanonicalBasis_iff`)
  and nondegeneracy of Lusztig's form on `U̇` (`Modified.eq_zero_of_forall_form_eq_zero`), under
  `R.IsXRegular` and the route hypothesis `hY`.
- The PBW side of 41.1.6: PBW elements lie in the lattice (`mem_lattice_degree`) with unit norm
  (`PBWProductNorm.norm`), and in finite type they form a basis of the whole lattice with unique
  signed crystal residues (`PBWInfinityLattice.longestBasis`,
  `PBWSignedCrystal.original_PBW_longest_unique_signed_exponent`).

*Remaining.*
- Done (`CrystalBasis/Global/ModifiedCanonicalTransfer.lean`, `QuantumGroup/YRegular.lean`): the
  transported elements `columnCanonical` satisfy 25.2.1 (a), (b) for every `X`-regular root
  datum with no `hY` (`modTensorAct_columnCanonical`, `modTensorAct_columnCanonical_eq_zero`), and
  `Y`-regularity implies `hY` for `Y` free of finite rank, so the dominant-tensor uniqueness holds
  as printed (`existsUnique_modifiedCanonical_of_isYRegular`). Without `hY` that uniqueness fails
  (affine `A₁` with dependent coroots), so it keeps `hY`; this is a boundary of the
  characterization, not a missing proof. The general basis and form construction via [Lus] 25.2.2 is proved for
  `IsXRegular` without target `hY` (listed under "Status and open threads"): fixed-column and
  integral comparisons, transported integral bar-fixed elements and their rational and integral
  bases, form transport, Thm. 26.3.1 (a), (b), nondegeneracy, and agreement with the old
  construction under its `hY` (`Modified.columnCanonicalBasis_eq_modifiedCanonicalBasis`).
  `IsXRegular` remains a route hypothesis for the printed 26.3.1.

*Approach followed.* The global-basis part of Kashiwara's grand loop was proved for all Cartan
data at once, by induction on the weight ([Kas91] §7.5), not rank by rank (rank-two bar-fixed
lifts do not generalize); Lusztig's Ch. 14 statements were then derived from Kashiwara's `(G.1)`,
and the canonical bases of `L_q(λ)` and `U̇` follow Lusztig's Ch. 14, 19 and 23–26.

*What the remaining part unlocks.*
- 41.1.6 as printed.
- A precise statement of the comparison between canonical bases and indecomposable modules for
  downstream KLR work.

*What it does not unlock.*
- Positivity of structure constants, or the identification of KLR indecomposable projectives
  with `B` in symmetric type: these proofs are geometric and out of scope.
- Nondegeneracy of the Khovanov–Lauda calculus: that route (Kang–Kashiwara, Brundan, Webster)
  does not use canonical bases.

### D2. [Lus] 41.1.9: compatibility of the braid group action with the quantum Frobenius map  `[x]`

*Target.* At a root of unity, the action of the `Tᵢ` on `_S U̇` (already formalized,
`Modified.braidArtinHomR`) is compatible with Lusztig's quantum Frobenius homomorphism.

*Status.* Scheduled 2026-10-22; done. Done: [Lus] Prop. 7.1.5 (b), the higher-order quantum Serre
relations `f_{i,j;n,m;e} = 0` in `f` over `ℚ(v)` for `e = ±1`, `m > an`
(`LusztigF/HigherSerre.lean`: `higherSerre_mem_radical`, `toQuotient_higherSerre`; proved with
the skew derivations `rₕ` in `'f`, not with commutators in `U`), and [Lus] Cor. 7.1.7
(`toQuotient_fDivPow_mul_fDivPow`, Lusztig's proof). [Lus] Lemma 34.1.2 (a), (b),
(c), (e): Gaussian binomials `[a; t]`, `a ∈ ℤ`, at a unit `v` of an integral domain with
`v^{2l} = 1`, `v^{2t} ≠ 1` for `0 < t < l` (`RootOfUnity/GaussBinomial.lean`:
`gaussBinom_eq_zero_of_not_dvd`, `gaussBinom_mul_mul`, `gaussBinom_add_mul_add_mul`,
`pow_sq_add_eq_of_root`; via generating series and the `q`-Vandermonde identity
`qBinomInt_add`, our argument). [Lus] 34.1.3 (a), 34.1.4 (a) (`RootOfUnity/GaussBinomialSums.lean`:
`prod_qBinomialU_mul_root`, `sum_qBinomialU_root`; the latter via the telescoping partial sums
`sum_neg_one_pow_qBinomial`, our argument), and [Lus] 35.1.5 (a) (`gaussBinom_mul_mul_eq_pow`). [Lus] 31.1.1: `_S f = S ⊗_𝒜 𝒜f` for a
commutative `𝒜`-algebra `S`, with the `S`-basis `1 ⊗ b`, `b ∈ B` (`ChangeOfRings/Basic.lean`:
`integralCanonicalBasis`, `baseChangeCanonicalBasis`), generated by the `θᵢ^{(n)}`
(`adjoin_baseChangeGenerator`). [Lus] Prop. 33.2.2 (c): in the quasi-classical case
(`F` of characteristic zero, `(ε^{dᵢ})² = 1`), `_F f` is presented by the quantum Serre relations
at `ε` (`ChangeOfRings/QuasiClassical.lean`: `quasiClassicalEquiv`,
`quasiClassicalHom_eq_zero_iff`); no-odd-cycles assumption not needed. Proof (our argument): the
canonical basis grades `_F f`, and a dimension count against quantum Gabber–Kac, with the
sign twist `finrank_serreSpan_of_sq_eq_one` (`GabberKac/SerreSpanSign.lean`).
Classical limit of `V_𝒜(λ)` (input for Losev–Webster arXiv:1303.1336v3 §3.2, TPC2): for a field
`k` of characteristic zero with `v ↦ 1`, the contravariant form of `V(λ)` restricts to `V_𝒜(λ)`
and its base change to `k ⊗_𝒜 V_𝒜(λ)` is symmetric, contravariant for all divided powers,
weight-orthogonal and nondegenerate (`ChangeOfRings/HighestWeightClassical.lean`:
`classicalForm`, `classicalForm_E_left`, `classicalForm_F_left`, `classicalForm_nondegenerate`;
our argument, by a rank count of Shapovalov matrices against `shapovalovRank_qCoeff`).
[Lus] 2.2.4: the Cartan datum `(I, ∘)`, `i ∘ j = lᵢ lⱼ (i · j)` with `lᵢ` least such that
`l ∣ lᵢ dᵢ` (`Frobenius/CartanDatum.lean`: `LusztigCartanDatum.frobOrder`, `frobOrder_dvd_iff`,
`frobenius`, `frobenius_d`, `frobOrder_mul_cartanMatrix_frobenius`).
[Lus] 2.2.5: the root datum `(Y*, X*)` of type `(I, ∘)` (`Frobenius/RootDatum.lean`:
`frobWeights` = `X* = {ζ ∈ X | lᵢ ∣ ⟨i, ζ⟩}`, `frobRootDatum` on `Y* = Hom(X*, ℤ)` with `i* : ζ ↦
⟨i, ζ⟩/lᵢ` and `j* = lⱼ j'`, `frobDualHom : Y → Y*`), for every `Y` (Lusztig: free of finite rank);
`X`-regularity passes to `(Y*, X*)` (`IsXRegular.frobRootDatum`), and `Y`-regularity for `Y` free
(`IsYRegular.frobRootDatum`).
[Lus] Thm. 35.1.8 over the field `F` of [Lus] 35.2.1: `Fr' : _F f* → _F f`, `θᵢ^{(n)} ↦ θᵢ^{(lᵢn)}`
(`Frobenius/Splitting.lean`: `frobSplit`, `frobSplit_integralGenerator`, `eq_frobSplit`), via the
Serre relations [Lus] 35.2.3 (b) between the `θᵢ^{(lᵢ)}` (`sum_baseGen_frobenius_serre`, from
the identity `sum_frobenius_serre` in `Frobenius/SerreIdentity.lean`, Lusztig's argument) and
Prop. 33.2.2 (c) for `f*`. Lusztig's assumptions 35.1.2 (a), (b) are not needed. [Lus] 35.1.11:
`Fr'` over every `𝒜'`-algebra `R`, `𝒜' = 𝒜/(f_{l'})` as in 35.1.3
(`Frobenius/SplittingGeneral.lean`: `CyclotomicQuotient`, `frobSplitGeneral`,
`frobSplitGeneral_integralGenerator`, `eq_frobSplitGeneral`), by restriction from the fraction
field of `𝒜'` (a domain: `cyclotomicQuotientEval_injective`, `v ↦ e^{2πi/l'}`) and change of
rings. [Lus] Lemma 35.2.2 (`Frobenius/Generators.lean`, `adjoin_frobeniusGenerators`): `_F f` is
generated by the `θᵢ^{(lᵢ)}` and the `θᵢ` with `lᵢ ≥ 2`. [Lus] Prop. 35.3.1
(`Frobenius/DividedPowerCommutation.lean`, `baseGen_frobOrder_mul_baseGen`). [Lus] 35.3.2 (c), (d),
stated through the contravariant form of `Λ_λ` on `_F f` (`Frobenius/HighestWeight.lean`: the
`𝒜`-valued form `frobPair`, its left radical `frobRad` over `F`, a left ideal containing `θᵢ`
when `lᵢ ≥ 2` and `lᵢ ∣ ⟨i, λ⟩`; `Frobenius/RadicalWords.lean`: `baseGen_one_mul_mem_frobRad`,
`θᵢ w ∈ frobRad` for every product `w` of the `θⱼ^{(lⱼ)}`, and `span_frobWords_sup_frobRad`,
`_F f = span(words) + frobRad`), under Lusztig's assumption 35.1.2 (a). Towards 35.4.2
(`Frobenius/PairingRecursion.lean`, our argument): on Frobenius words the form `frobPairBase` is a
unit times the Shapovalov-type pairing `vermaForm` with Gaussian-binomial coefficients
(`exists_frobPairBase_eq_vermaForm`, via `dE_smul_frobVec_sub_mem` and [Lus] 3.1.9); by
[Lus] 34.1.2 (b) these coefficients are classical ones for `(I, ∘)` twisted by a sign character, so
for `y` of weight `ν ≤ (⟨i, λ⟩/lᵢ)ᵢ` with `Fr'(y) ∈ frobRad`, `y` maps to zero in `_F f*`
(`Frobenius/SplittingKernel.lean`: `mem_serreSpan_of_frobSplitHom_mem_frobRad`,
`quasiClassicalHom_eq_zero_of_frobSplitHom_mem_frobRad`, via
`LusztigF.mem_serreSpan_of_shapovalovMap_eq_zero_of_sq_eq_one`). [Lus] Thm. 35.1.7 over the field
`F` of 35.2.1, under 35.1.2 (a) (`Frobenius/Homomorphism.lean`): `Fr : _F f → _F f*` with
`Fr(θᵢ^{(n)}) = θᵢ^{(n/lᵢ)}` if `lᵢ ∣ n` and `0` otherwise (`frob`, `frob_baseGen`, uniqueness
`eq_frob`, `frob_comp_frobSplit`), as `Fr'⁻¹` composed with the projection along the left ideal `K`
spanned by the `θᵢ w`, `lᵢ ≥ 2` (`frobKer`). `_F f = Fr'(_F f*) ⊕ K` and injectivity of `Fr'`
(`isCompl_frobKer`, `frobSplit_injective`) come from 35.3.2 (d) and the kernel statement above on
the extended root datum with `λ` large, in place of the tensor decomposition 35.4.2 (b); the
multiplicativity argument is that of 35.5.1 (our argument). [Lus] Thm. 35.1.7 over every
`𝒜'`-algebra `R` (`Frobenius/HomomorphismGeneral.lean`: `frobGeneral`,
`frobGeneral_integralGenerator`, uniqueness `eq_frobGeneral`), by base change from the cyclotomic
ring `𝒜' = 𝒜/(φ_{2l})`: `Fr` over `𝒜'` is the restriction of `Fr` over its fraction field, which
preserves the integral forms. Towards 35.1.9, the form of the presentation 31.1.3 used there
(`Modified/TriangularMap.lean`): `𝒜U̇ ≅ ⊕_λ 𝒜f ⊗_𝒜 𝒜f`, `(λ, x ⊗ x') ↦ x⁻ 1_λ x'⁺`
(`triSumEquiv`, from the triangular basis of 23.2.2 (b)), the bilinear maps `triA` (over `𝒜`) and
`triS` (over an `𝒜`-algebra `S`), and the spanning monomials `θ_w⁻ 1_λ θ_{w'}⁺ = F_w 1_λ E_{w'}`
(`mem_span_triA_thetaW`, `triA_thetaW`). [Lus] 35.1.9 under 35.1.2 (a), over every `𝒜'`-algebra
`S` (`Frobenius/Modified.lean`, `Frobenius/ModifiedMul.lean`): the homomorphism of non-unital
`S`-algebras `Fr : _S U̇ → _S U̇*` (`Modified.frobR`), `Eᵢ^{(n)} 1_λ ↦ Eᵢ^{(n/lᵢ)} 1_{λ*}`,
`Fᵢ^{(n)} 1_λ ↦ Fᵢ^{(n/lᵢ)} 1_{λ*}`, `1_λ ↦ 1_{λ*}` if `lᵢ ∣ n` and `λ ∈ X*`, and `0` otherwise
(`frobR_eA`, `frobR_fA`, `frobR_oneA`), unique (`eq_frobR`). The idempotents of `U̇*` are indexed
by `Hom(Y*, ℤ)` and `λ* = frobWt λ`; for `Y` free of finite rank this is Lusztig's `X*`.
Multiplicativity (`frobA_mul`, our argument) is checked on generators against the spanning
monomials, through the commutation formula 23.1.3 and the Gaussian binomials of 34.1.2, 35.1.5.
[Lus] 41.1.9, under 35.1.2 (a), over every `𝒜'`-algebra `S` (`Frobenius/Braid.lean`):
`Fr ∘ T''_{i,1} = T''_{i,1} ∘ Fr` on `𝒜U̇` and on `_S U̇` (`Modified.frobA_braidA`,
`Modified.frobR_braidR`), and the same for the inverses `T'_{i,-1}` (`frobR_braidR_symm`), with
`T''_{i,1}` on the right the symmetry of `_S U̇*` for `(I, ∘)`. Proof as in [Lus]: both sides are
multiplicative, so it suffices to check the generators, using the formulas of 37.1.3 for
`T''_{i,1}(Eⱼ^{(n)} 1_λ)`, `T''_{i,1}(Fⱼ^{(n)} 1_λ)` (`braidA_eA_ne`, `braidA_eA_self`, ...).

*Missing prerequisites.*
- The integral consequences of the higher-order Serre relations ([Lus] 7.1.7).
- The quantum Frobenius homomorphism itself, between `U̇` at an `ℓ`-th root of unity and the
  modified algebra of the modified root datum, together with its splitting.
- Divided-power formulas for the `Tᵢ` at roots of unity (the existing divided-power formulas are
  generic and specialize).

*Approach.*
1. Prove the higher-order Serre relations in `f` (done) and their consequence 7.1.7 in `𝒜f`.
2. Construct the Frobenius homomorphism on `𝒜f`, then on `𝒜U̇`, then on `_S U̇`.
3. Check 41.1.9 on generators using the existing divided-power formulas.

Estimated size: 20–40 PRs.

*What it unlocks.* Representation theory at roots of unity: Frobenius pullback, Lusztig's tensor
product theorem and the small quantum group. It is also a possible input for categorification at
roots of unity.

*What it does not unlock.* Nothing in the current roadmap or in the downstream libraries depends
on it. Faithfulness of the braid group action remains out of scope.

## Status and open threads

The declarations listed as proved are on `master`; the explicit remaining items below are not
completion claims. M1–M9's main targets and M10–M16 (M14 with normal crystals relative to the
path model) are complete at their stated scope. M12 and M15 also list extensions beyond their
scheduled items (for example nonsymmetrizable BGG exactness, faithfulness of the braid group
action); these are open and not scheduled. Current completed steps and continuation threads are:

- **BGG exactness in degrees ≥ 1** (M12): proved for symmetrizable GCM and finite-dimensional
  Cartan space by `ker_bggDiff_eq_range`, using actual lowering powers modulo boundaries
  and Casimir vanishing. The theorem does not cover nonsymmetrizable GCM or arbitrary Cartan
  dimension; these extensions remain open.
- **Open items of [HumO] Ch. 3, 4, 7** (M12, tracking issue #7; Thm. 4.6 is done,
  `VermaModule.exists_injective_reflectionOf`):
  - Prop. 3.13 is done (`KacMoody/ProjectiveGeneratorO.lean`, M12 above), unbundled: full
    faithfulness and essential surjectivity of `Hom(P, −)` onto finite-dimensional right
    `End(P)`-modules, by a direct argument replacing Humphreys' citation of Bass's Morita theorem.
    A bundled category `𝒪_χ` and the equivalence of categories are not formalized.
  - Independence of `Θ_s` from the choice of `μ` on the wall (§7.15), via the classification of
    projective functors (§10.8): done, with Duflo's and Kostant's theorems as hypotheses
    (maintainer decision 2026-10-22). Steps: natural
    transformations `M ⊗ V → M ⊗ W` on modules killed by a two-sided ideal `I ⊆ U(𝔤)`
    correspond to morphisms `V → (U/I)^{ad} ⊗ W` (`UniversalEnvelopingAlgebra.tensorNatMap`,
    `evalNat`, `evalNat_tensorNatMap`, `tensorNatMap_evalNat`,
    `UniversalEnveloping/TensorNatural.lean`); evaluation at a module `M` with annihilator `I`
    is injective, and bijective when the two Hom spaces have equal finite dimension
    (`tensorNatLinear_injective`, `tensorNatLinear_bijective`,
    `UniversalEnveloping/TensorNaturalEval.lean`). For `λ` dominant, `I` the annihilator of
    `M(λ)` and Kostant's multiplicity formula for `(U/I)^{ad}` as a hypothesis
    (`KostantMultiplicity`, extended to all finite-dimensional modules by
    `finrank_hom_of_kostant`), evaluation at `M(λ)` is a bijection
    `Hom(V, (U/I)^{ad} ⊗ W) ≅ Hom(M(λ) ⊗ V, M(λ) ⊗ W)` (`bijective_tensorNatLinear_verma`,
    `KacMoody/ProjectiveFunctorVerma.lean`; the core of the proof of Thm. 10.7).
    Changing the ideal (`adQuotientMap`, `tensorNatMap_adQuotientMap`; with `I = ⊥` these
    give natural maps on all modules) and nilpotence: a natural endomorphism of `− ⊗ V`
    vanishing on modules killed by `I` satisfies `θ_M ^ n = 0` when `M` has a filtration of
    length `n` with subquotients killed by `I` (`pow_eq_zero_of_hasKilledFiltration`,
    `UniversalEnveloping/TensorNaturalNilpotent.lean`).
    In finite type, morphisms `V → (U/I)^{ad} ⊗ W` lift to `V → U^{ad} ⊗ W` (`U^{ad}` is a
    union of finite-dimensional, hence semisimple, submodules: `adFiltration`,
    `LieModuleHom.exists_comp_eq_of_surjective`), so natural transformations on modules killed
    by `I` extend to all modules (`exists_lift_adQuotient`, `exists_tensorNatMap_eq`,
    `UniversalEnveloping/TensorNaturalLift.lean`, `KacMoody/ProjectiveFunctorLift.lean`).
    Natural transformations `− ⊗ V → − ⊗ W` (`TensorNatTrans`) agreeing at a module with
    annihilator `I` agree on all modules killed by `I` (`TensorNatTrans.app_eq_of_app_eq`), and
    morphisms between summands `e(− ⊗ V)`, `e'(− ⊗ W)` that are mutually inverse there are
    isomorphisms on every module with a filtration whose subquotients are killed by `I`
    (`TensorNatTrans.exists_inverse_of_hasKilledFiltration`, the argument of Thm. 10.7 (b);
    `UniversalEnveloping/TensorNatTrans.lean`). Every finitely generated module in the block
    of a dominant `λ` is killed by a power of `I = Ann M(λ)` (`exists_isKilledByPow_of_block`,
    via the Serre class `isSerreClassO_isKilledByPow` and Prop. 10.1 (c)), which gives
    **Thm. 10.7** for summands `e(− ⊗ V)` of tensoring functors
    (`KacMoody/ProjectiveFunctorBlock.lean`):
    (a) every morphism `M(λ) ⊗ V → M(λ) ⊗ W` is the value at `M(λ)` of a natural transformation
    on all modules (`exists_tensorNatTrans_app_verma`, with the Kostant hypothesis), and (b)
    natural morphisms between such summands that are inverse at `M(λ)` are isomorphisms on the
    block (`exists_inverse_of_block`).
    On a finitely generated module with locally finite central action, each block projection
    is the action of one central element (`exists_rep_eq_centralBlockProjection`,
    `KacMoody/CentralIdempotent.lean`), so translation functors are such summands there.
    A composite `pr_{χ₂}(pr_{χ₁}(M ⊗ L) ⊗ L')` of translation functors is the image of the
    idempotent `translationIdem` of `M ⊗ (L ⊗ L')`, which on any two finitely generated modules
    of `𝒪` is the value of one natural transformation of `− ⊗ (L ⊗ L')`
    (`exists_tensorNatTrans_app_eq_translationIdem`, `KacMoody/TranslationTensorNatTrans.lean`).
    Hence such composites with isomorphic values at a dominant `M(λ)` are isomorphic on every
    finitely generated module of the block, through one natural transformation
    (`exists_bijOn_translationIdem`, from `bijOn_range_of_block` and
    `exists_tensorNatTrans_of_equiv_verma`, `KacMoody/ProjectiveFunctorIso.lean`; Kostant
    hypothesis). **Independence of `T_μ^λ T_λ^μ` from `μ`**
    (`KacMoody/WallCrossingIndependence.lean`): for antidominant `λ` and antidominant `μ`, `μ'` in the closure of the facet of `λ` with the
    same dot stabilizer (e.g. two weights on the wall of `s` only, so `Θ_s` either way), the
    composites agree at the dominant Verma module `M(w·λ)` of the block
    (`nonempty_equiv_translation_translation_verma`: both are projective with the same
    character, Thm. 7.6, Thm. 7.12, Cor. 3.10), hence one natural transformation identifies
    them on every finitely generated module of the block
    (`exists_bijOn_translationIdem_of_stabilizer`), with Duflo's theorem (the annihilator `I`
    of `M(w·λ)`) and Kostant's multiplicities for `U/I` as hypotheses.
    **Classification of projective functors on a block** ([BG] Thm. 3.3, 3.4; [HumO] §10.8;
    J. N. Bernstein, S. I. Gelfand, Compositio Math. 41 (1980)), done in block form
    (maintainer decision 2026-10-23). Declarations (`KacMoody/BlockProjectiveFunctor.lean`,
    `RingTheory/Idempotents.lean`): projective functors `e(− ⊗ V)` on the block of `λ`
    (`BlockProjectiveFunctor`, idempotents given on any two modules of the block by one natural
    transformation, `IsInBlock`), summands, the canonical lift `idempotentLift` of an element
    idempotent modulo a nilpotent (independent of the exponent, hence natural); for `λ`
    dominant, a projective functor vanishing at `M(λ)` vanishes on the block
    (`idem_eq_zero_of_idem_verma_eq_zero`) and, with the Kostant hypothesis, every idempotent
    of `e(M(λ) ⊗ V)` is the value at `M(λ)` of a summand
    (`BlockProjectiveFunctor.exists_isSummand_idem_verma`). Thm. 3.3 (i)
    (`KacMoody/BlockProjectiveFunctorDecomposition.lean`,
    `BlockProjectiveFunctor.exists_decomposition`): every projective functor on the block is a
    sum of pairwise orthogonal indecomposable summands, by induction on the dimension of the
    corner `e End(M(λ) ⊗ V) e` (only the vanishing statement at `M(λ)` is used, not [BG]
    Cor. 3.8). Cor. 3.8 and Thm. 3.3 (ii)
    (`KacMoody/BlockProjectiveFunctorClassification.lean`): an isomorphism
    `F(M(λ)) ≅ G(M(λ))` is the value of one natural transformation restricting to bijections
    `F(M) → G(M)` on the block (`BlockProjectiveFunctor.exists_bijOn_of_equiv_verma`), `P(μ)`
    has only the idempotents `0`, `1` (`ProjectiveCover.eq_zero_or_eq_one_of_isIdempotentElem`)
    and `F` is indecomposable iff `F(M(λ)) ≅ P(μ)` for some `μ`
    (`BlockProjectiveFunctor.isIndecomposable_iff_exists_equiv_projectiveCover`; the backward
    direction without the Kostant hypothesis). Thm. 3.4 (i): projective functors with equal
    characters `[F(M)] = [G(M)]` on the block are isomorphic on the block
    (`BlockProjectiveFunctor.exists_bijOn_of_character_eq`, via Cor. 3.10). Thm. 3.4 (ii)
    (`KacMoody/BlockProjectiveFunctorComposition.lean`): characters are additive over a summand
    and its complement (`BlockProjectiveFunctor.character_eq_add`); a projective functor `F` on
    the block of `λ` with values in the block of `μ` (`MapsTo`) composes with a projective
    functor `G` on the block of `μ` to the projective functor `GF = e''(− ⊗ (V ⊗ W))`
    (`BlockProjectiveFunctor.comp`, natural via `TensorNatTrans.lTensor`), with
    `(GF)(M) ≅ G(F(M))` and `ch (GF)(M) = ch G(F(M))` (`nonempty_comp_equiv`,
    `character_comp`). Thm. 3.4 (iv), statement and the functors `pr_χ(− ⊗ V)`
    (`KacMoody/BlockProjectiveFunctorWeyl.lean`): `CommutesWithWeyl` (the multiplicity of
    `M(w·ν)` in `F(M(w·λ))` is that of `M(ν)` in `F(M(λ))`, `w ∈ W_[λ]`, multiplicities as
    `dim Hom(F(M), M(ν)^∨)`, `count_eq_vermaMult`), `vermaMult_tensorBlock`
    (`(pr_χ(M(Λ) ⊗ V) : M(ξ)) = dim V_{ξ-Λ}` if `χ_ξ = χ`, else `0`) and
    `commutesWithWeyl_tensorBlock`. Thm. 3.4 (iv), case of BG §3.9 (d)
    (`KacMoody/BlockProjectiveFunctorWeylInduction.lean`,
    `BlockProjectiveFunctor.commutesWithWeyl_of_equiv_projectiveCover`): if `F(M(λ)) ≅ P(ψ)`
    and `λ - ξ` is dominant integral for every `ξ` linked to `ψ` with `ξ - ψ` in the root
    lattice, then `F` commutes with `W_[λ]`; BG's induction, on the number of weights above `ψ`
    in its linkage class (`linkedAbove`), with Verma multiplicities additive over decompositions
    (`vermaMult_eq_sum`) and given by BGG reciprocity on covers
    (`vermaMult_verma_eq_multiplicity`). Thm. 3.4 (iv) for every projective functor on the
    block of a dominant `λ`, BG §3.9 (e) (`KacMoody/BlockProjectiveFunctorWeylGeneral.lean`,
    `BlockProjectiveFunctor.commutesWithWeyl`, with the Kostant hypothesis at every dominant
    weight): compose `F` with `pr_{χ_λ}(− ⊗ L(Nρ)^*)` from the block of `λ + Nρ`, which sends
    `M(w·(λ + Nρ))` to `M(w·λ)` (`nonempty_tensorBlock_verma_equiv`,
    `KacMoody/BlockProjectiveFunctorShift.lean`); for `N` large every summand of the composite
    satisfies the hypothesis of §3.9 (d). Exactness (BG §3.1,
    `KacMoody/BlockProjectiveFunctorExact.lean`): `F` preserves injections, surjections and
    exactness in the middle (`map_injective`, `map_surjective`, `ker_map_eq_range`), so
    multiplicities of `F(B)` are additive on short exact sequences of the block
    (`multiplicity_eq_add_of_exact`) and along standard filtrations
    (`multiplicity_eq_sum_of_isStdFiltered`). Thm. 3.4 (iii), adjoint functors
    (`KacMoody/BlockProjectiveFunctorAdjoint.lean`,
    `BlockProjectiveFunctor.vermaMult_eq_vermaMult_of_adjoint`): if `G` from the block of `μ` to
    the block of `λ` is right adjoint to `F` on the blocks, then
    `(F(M(χ)) : M(ν)) = (G(M(ν)) : M(χ))` for `χ` linked to `λ` and `ν` linked to `μ`; both sides
    are computed by Thm. 3.7 and BGG reciprocity on projective covers, and the adjunction moves
    `F` across (`IsFGProjectiveO.finrank_hom_restrictedDual`, `eq_of_forall_sum_multiplicity_eq`).
    Thm. 3.3 and Thm. 3.4 in block form are complete.
  - Examples and remarks (e.g. §3.12) are not formalized unless a numbered result uses them.
- **Chevalley restriction, Harish-Chandra and category `𝒪`** (M12): Chevalley's restriction
  theorem (`chevalleyRestriction_bijective`) and Harish-Chandra's theorem
  (`shiftedHarishChandraEquiv`) are proved in finite type over characteristic-zero fields, as
  is central-character separation (`VermaModule.centralCharacter_eq_iff`: `χ_Λ = χ_Λ'` iff
  `Λ' ∈ W·Λ`). Facet exclusion and the Verma part of Humphreys Thm. 7.6
  (`translation_verma`: `pr_{χ_μ}(M(w·λ) ⊗ L(ν)) ≅ M(w·μ)`) are proved for integral weights in
  finite type over algebraically closed characteristic-zero fields, as are exactness of the
  packaged translation functor (`centralTranslationMap_shortExact`), the duality functor
  `M ↦ M^∨` with `(T M)^∨ ≅ T(M^∨)`, and the dual-Verma part (`translation_dualVerma`:
  `T_λ^μ M(w·λ)^∨ ≅ M(w·μ)^∨`), adjointness of translation functors (`translationAdjunction`)
  and the dichotomy `T_λ^μ L(w·λ) ∈ {0, L(w·μ)}` (`translation_irreducible`, Prop. 7.7),
  `L(ν)^* ≅ L(-w₀ν)` (`IrreducibleModule.exists_equiv_dual`) and the same-facet case
  `T_λ^μ L(w·λ) ≅ L(w·μ)`, `T_μ^λ T_λ^μ ≅ id` on Verma and simple modules
  (`translation_irreducible_of_sameFacet`, `translation_translation_*_of_sameFacet`).
  The upper-closure criterion Thm. 7.9 is proved for integral weights
  (`nonempty_equiv_translation_irreducible_iff`), and for non-integral weights (below).
  `LinearAlgebra/Matrix/Cartan/IntegralWeylGroup.lean` defines the integral Weyl group
  `integralWeylGroup` (`W_[λ] = {w | wλ - λ ∈ Q}`, Humphreys GSM 94 §3.4) for any GCM and
  proves its basic properties (dependence on `λ` modulo integral weights, the dot-action form,
  `s_β ∈ W_[λ]` iff `⟨λ, β^∨⟩ ∈ ℤ`, stability of the integral roots, the integral reflections
  generate a subgroup of `W_[λ]`). Humphreys Thm. 3.4 (b) is proved:
  `integralWeylGroup_eq_integralReflectionGroup` (`IntegralWeylGroupReflections.lean`; finite
  type, realization over any characteristic-zero field, any weight). The rational case
  (`AffineWeylGroup.lean`, `integralWeylGroup_eq_integralReflectionGroup_of_rat`) goes through
  the affine Weyl group `W ⋉ Q`: every orbit meets the closed fundamental alcove
  (`exists_mem_closedAlcove`), `0` is the only point of `Q` there
  (`eq_zero_of_mem_rootLattice_of_corootPairing`), `W ⋉ Q` acts freely on generic points
  (`eq_one_of_forall_not_isIntegralRoot`), and an averaging/length argument concludes; the
  general case reduces to it by a `ℚ`-linear map `K → ℚ` that detects integrality of the finitely
  many pairings `⟨λ, β^∨⟩` and a realization of `A` over `ℚ` (`ratRealization`,
  `weylGroupEquiv`). Arguments reconstructed. `IntegralWeylGroupAntidominant.lean`: stabilizers
  of arbitrary weights are generated by reflections (`apply_eq_self_iff_mem_closure_reflectionOf`),
  and Humphreys Prop. 3.5 for `IsAntidominant` weights (`⟨λ + ρ, β^∨⟩ ∉ ℤ_{>0}`): `λ ≤ w·λ` for
  `w ∈ W_[λ]` (`IsAntidominant.exists_weylDot_sub_eq_rootOf`), uniqueness
  (`IsAntidominant.eq_of_weylDot_eq`) and existence (`exists_isAntidominant_weylDot`) of the
  antidominant weight in `W_[λ]·λ`. Non-integral translation (`KacMoody/TranslationNonintegral.lean`,
  root-datum part `IntegralWeylGroupFacet.lean`): Humphreys Lemma 7.5
  (`weylDot_add_eq_weylDot_of_isAntidominant`, via `apply_eq_of_add_eq_apply_integralWeylGroup`:
  the norm argument over the positive integral roots, with all comparisons in `ℤ`), Thm. 7.6
  (`translation_verma_of_isAntidominant`, `translation_verma_equiv_of_isAntidominant`,
  `translation_dualVerma_of_isAntidominant`) and Prop. 7.7
  (`translation_irreducible_of_isAntidominant`) for arbitrary antidominant compatible `λ, μ`
  such that every positive coroot vanishing on `λ + ρ` vanishes on `μ + ρ`, for every `w ∈ W`
  (Humphreys: `w ∈ W_[λ]`). Thm. 7.9 for arbitrary weights
  (`KacMoody/TranslationUpperClosureNonintegral.lean`): `T_λ^μ L(w·λ) ≅ L(w·μ)` if `w·μ` lies in
  the upper closure of the facet of `w·λ` (every `w ∈ W`), `= 0` otherwise, and the iff, for
  `w ∈ W_[λ]` (`translation_irreducible_of_memUpperClosure_of_isAntidominant`,
  `translation_irreducible_of_not_memUpperClosure_of_isAntidominant`,
  `nonempty_equiv_translation_irreducible_iff_of_isAntidominant`); combinatorics in
  `KacMoody/UpperClosureNonintegral.lean` (minimality, descent, the reduced condition), with the
  stabilizer of `μ + ρ` generated by the reflections in the roots orthogonal to it
  (`exists_mul_eq_isPosRoot_of_orth`, `apply_sub_mem_orthPosRootCone`,
  `apply_eq_self_of_apply_eq_of_orth`) in place of standard parabolic subgroups.
- **Littelmann's isomorphism theorem** (M14): rational-piece gluing/component stability and
  pause transport are proved, as are Proposition 5.7 (`twoPieceGluing_highest_iff`), the
  linking chain `π_ν ~ π_λ * π_μ`, Proposition 6.2 and Theorem 6.3
  (`componentIso_straightLine_rationalConcat`), and Theorem 7.1 for rational piecewise-linear
  dominant paths (`componentIso_straightLine_of_rationalPieces`, via stretching, Lemma 2.9 and
  induction on the pieces). This discharges `LRIsomorphismHypothesis`
  (`lrIsomorphismHypothesis`), so the crystal-level Littlewood–Richardson decomposition
  `nonempty_equiv_sigma_of_finiteDimensional` is unconditional over `ℝ` with finite-dimensional
  Cartan space. The theorem is not claimed for arbitrary continuous dominant paths.
  Levi restriction is proved (`Path/Levi.lean`, `LeviMap.exists_jHighest_componentIso`): every
  `J`-component of `B(λ)` is a Levi path crystal `B_J(μ)` through a `J`-highest path.
  Kashiwara's `W`-action on `B(λ)` (`Realization.pathWeylAction`) is constructed from the braid
  relations of lengths 3, 4, 6, which reduce to rank-two Levi crystals
  (`LeviMap.iterate_reflection_eq_of_levi`); lengths two (`reflection_comm`) and three (`A₂`,
  `pathCrystal_reflection_braid_three`, via Pitman transforms and string coordinates) and
  `mᵢⱼ = ∞` are proved, and lengths four and six (`B₂`, `G₂`) by folding `A₃ → B₂`,
  `D₄ → G₂` (`reflection_braid_four_of_B2`, `reflection_braid_six_of_G2`), so the action is
  unconditional for every generalized Cartan matrix (`pathBraidRelations`, `pathWeylAction`).
  Normal crystals are defined relative to the path model (`Crystal.IsNormal`); `B(λ)`, disjoint
  unions and tensor products of normal crystals are normal, and Kashiwara's Weyl group action
  exists on every normal crystal (`Crystal.IsNormal.weylAction`). The crystal of the crystal base
  of `L_q(λ)` is identified with the path crystal `B(λ)` (see below,
  `GrandLoop.existsUnique_equiv_pathCrystal`), and the crystal of a crystal base of a module in
  `𝒪_int` is a disjoint union of the `B(λⱼ)`, hence normal
  (`GrandLoop.isNormal_crystal_of_isCategoryOInt`). The decomposition of `L_q(μ) ⊗ L_q(ν)`
  ([Kas] Prop. 4.2) is proved (`GrandLoop.nonempty_tensor_equiv_dfinsupp`, see M15), and so is
  the restriction to `U_q(𝔤_J)` ([Kas] Prop. 4.3: `IsCrystalBase.leviRestrict`,
  `GrandLoop.nonempty_leviRestrict_equiv_dfinsupp`). Not formalized: crystal bases
  of integrable modules outside `𝒪_int`. [Kas] Prop. 7.1: (i) ⇒ (ii) only
  (`Crystal.IsNormal.isNormalRankTwo`). The converse is stated without proof in [Kas]; by the
  maintainer's decision (2026-10-21) it is recorded as unproved in the source and not formalized.
- **Global basis of `f`** (D1, scheduled 2026-10-14, issue #180; [Kas91] §7, by induction on
  the weight for every Cartan datum; [Lus] Ch. 14 for the comparison). Done:
  `CrystalBasis/Global/BalancedTriple.lean`, the balanced-triple lemmas [Kas91] Lemma 7.1.1
  (`balanced_coeff_int`, `balanced_coeff_zero`, `balanced_eq_zero_of_mem_span`) and
  Lemma 7.1.2 in basis form (`exists_residueIndependent_extension`), and the scalar step of
  Lemma 7.3.4 (`balanced_eq_of_sub_eq_smul`), over `ℚ(v)` with lattices at `v = ∞` and
  `v = 0`. `Global/BalancedSpan.lean`: the spanning half of Lemma 7.1.1 (i) in basis form
  (`span_of_balanced`: if residues of `g_b ∈ M ∩ L₀ ∩ L₁` cover `M ∩ L₀` modulo `v⁻¹L₀` over `ℤ`
  and `M ∩ v⁻¹L₀ ∩ L₁ = 0`, then `M` is the `𝒜`-span of the `g_b`; Kashiwara's (7.1.1)–(7.1.2)).
  and the residue half of Lemma 7.1.1 (ii) (`exists_int_sub_mem_of_mem_span`: elements of `L₀`
  in the `𝒜`-span of residue-independent `g_b ∈ L₀` are `ℤ`-combinations modulo `v⁻¹L₀`).
  `CrystalBasis/Global/NegativeBar.lean`: bar on `U⁻` (`negBar`), the `ℤ`-form
  `U⁻_ℤ` (`negIntegral`, bar-stable), `L(∞)⁻ = bar L(∞)` (`latInfBar`) and the divisibility
  `x - x̄ ∈ (v - v⁻¹)U⁻_ℤ` used in Lemma 7.3.4 (`exists_sub_negBar_eq_smul`).
  `Global/NegativeIntegralGrading.lean`: `U⁻_ℤ` is graded (`proj_mem_negIntegral`).
  `Global/HighestWeightBar.lean`: `ker(y ↦ y⁻v_λ) = J + Σᵢ 'f θᵢ^{⟨i,λ⟩+1}` (`ker_ev_eq`), the bar
  involution of `L_q(λ)` ([Kas91] (6.1.15), `hwBar`) and `V_ℤ(λ)` ((6.1.12), `hwIntegral`,
  bar-stable). `Global/StringIdentity.lean`: for integrable `U_q(𝔰𝔩₂)`-modules, [Kas91]
  Lemma 6.1.4 (`IntegrableSl2.sum_dF_dE_eq`: `u = Σ_k (-1)^{k-n} [k-1, k-n] F^{(k)}E^{(k)}u` on
  `M^{-n}`, `n ≥ 1`), Prop. 6.1.3 for one simple root (`IntegrableSl2.mem_integral_wt_iff`), and
  the identity (6.1.19) (`sum_qBinomial_string`; our own proof by `q`-Vandermonde,
  `qBinomial_add_eq_sum`, since Kashiwara's relies on an identity of Andrews).
  `Global/HighestWeightIntegral.lean`: `V_ℤ(λ)` is a `U_ℤ`-module (stated after (6.1.12);
  `dF_smul_mem_hwIntegral`, `dE_smul_mem_hwIntegral`) and Prop. 6.1.3 holds for `V_ℤ(λ)` at
  every node (`mem_hwIntegral_wt_iff`). (6.1.1)–(6.1.3) for `U⁻_ℤ` were already proved in
  `CrystalBasis/Integral/Strings.lean` (`negative_e_mem_integral`,
  `negative_component_mem_integral`, `negative_kE_mem_integral`, `negative_kF_mem_integral`),
  and (6.1.7) in `Integral/Intersection.lean` (`fWi_mem_original_integral`); Prop. 6.1.1 is
  `exists_integer_crystal_residue_coordinates` (`Integral/Coordinates.lean`) with
  `coeff_mem_of_sum_fWi_mem`. `Global/NegativeGlobal.lean`: `E(ν) = U⁻_ℤ ∩ U⁻_ν ∩ L(∞) ∩ L(∞)⁻`
  (`negBalanced`), the statement `(G.1)` at `ν` (`NegGlobalAt`) and its consequences
  Lemma 7.3.4 (`negBar_eq_of_mem`: `E(ν)` is bar-invariant) and Lemma 7.3.1, (7.3.2)
  (`mem_span_negLift`: `U⁻_{ℤ,ν}` is the `𝒜`-span of the lifts `G(b)`), via `span_of_balanced`
  and Prop. 6.1.1. `Global/HighestWeightGlobal.lean`: `E_λ(ν)` (`hwBalanced`), `L(λ)⁻`
  (`latBar`), the statement `(G.2)` (`HwGlobalAt`), `B(λ)_{λ-ν}` as classes of words
  (`hwCrystal`), Lemma 7.3.2 in residue form (`evq_negLift_sub_mem`), (7.3.4) given the vanishing
  of Lemma 7.5.2 (`mem_span_hwLift`), and the last step of §7.5: `(G.2)` at `ν` from `(G.1)` at
  `ν` and Lemma 7.5.2 (`hwGlobalAt_of_vanishing`).
  `Global/StringFiltration.lean`: the filtrations `(fᵢⁿU⁻)^ℤ_ν` (`negFilt`) and `(fᵢⁿV(λ))^ℤ`
  (`hwFilt`), (6.1.2) (`df_sub_df_comp_mem_negFilt`), `fᵢ^{(n)}Pᵢx ≡ f̃ᵢⁿx` modulo `v⁻¹L(∞)` when
  `ẽᵢx ∈ v⁻¹L(∞)` (`df_comp_sub_kF_pow_mem`), and the reduction step of Prop. 7.4.1 to
  `n + ⟨hᵢ, λ-ν⟩ ≥ 0` (`hwFilt_le_succ`; Kashiwara cites "Prop. 7.1.3", meaning Prop. 6.1.3).
  `Global/FiltrationGlobal.lean`: **Prop. 7.4.1** (`hwFiltGlobalAt`, basis form `HwFiltGlobalAt`:
  `(fᵢⁿV(λ))^ℤ_{λ-ν}` is the `𝒜`-span of vectors with independent residues in `L(λ)/v⁻¹L(λ)` and
  `L(λ)⁻/vL(λ)⁻`, the first lying in `f̃ᵢⁿB(λ)`; the two halves of (7.4.1):
  `hwFilt_eq_zero_of_mem`, `exists_hwFilt_sub_mem`), under the part of `(G_{l-1})` used in its
  proof (`GlobalBelow`: `(G.1)`, Lemma 7.5.2 and `(G.3)` for `n = 1` at lower weights).
  `Global/NegativeFiltrationGlobal.lean`: **Cor. 7.4.2** (`negFiltGlobalAt`, basis form
  `NegFiltGlobalAt`; (7.4.5): `negFilt_eq_zero_of_mem`, `exists_negFilt_sub_mem`) under the same
  hypothesis, transported from Prop. 7.4.1 along `u ↦ u u_λ` for `λ ≫ 0`.
  `Global/LiftUniqueness.lean`: **Lemma 7.5.1** (`eq_of_mem_negFilt`: lifts in `(fᵢU⁻)^ℤ` and
  `(fⱼU⁻)^ℤ` of the same `b ∈ B(∞)` coincide), under the same hypothesis, with (7.5.3)
  (`exists_starU_eq_f_of_evq_eq_zero`: `ker(u ↦ u u_λ) ∩ U⁻_ν = U⁻fₖ` on the wall `⟨hₖ, λ⟩ = 0`),
  `U⁻_ℤ* = U⁻_ℤ`, `(L(∞)⁻)* = L(∞)⁻` and `U⁻_ℤ ∩ fₖU⁻ ⊆ (fₖU⁻)^ℤ` (`mem_negFilt_of_eq_f`).
  `Global/NegativeFiltrationSpan.lean`: `U⁻_{ℤ,ν} = Σᵢ (fᵢU⁻)^ℤ_ν` for `ν ≠ 0` and
  `U⁻_{ℤ,0} = 𝒜 · 1` (used before (7.5.6); `mem_iSup_negFilt`, `mem_span_one_of_mem_Uw_zero`), and
  `(fᵢU⁻)^ℤ_ν = {x ∈ U⁻_{ℤ,ν} | x₀ = 0}` (`mem_negFilt_iff_comp_zero`).
  `Global/GlobalInduction.lean`: **the induction of §7.5**. Under the induction hypothesis: the
  lifts `G(b)`, `b ∈ B(∞)_ν` ((7.5.4), `negGlobalLift`), which are bar-invariant
  (`negBar_eq_of_mem_negFilt`) and span `U⁻_{ℤ,ν}` ((7.5.6), `mem_span_negGlobalLift`); `(G.1)` at
  `ν` (`negGlobalAt_of_globalBelow`); `(G.3)` for `n = 1` (`negLift_mem_negFilt`); **Lemma 7.5.2**
  (`evq_negLift_eq_zero`). By induction on the weight (`globalAt`): **`(G.1)` at every weight**,
  for every Cartan datum with finite index set (`negGlobalAt`), and **`(G.2)` at every weight**
  and every dominant `λ` (`hwGlobalAt`; `X`-regular root data with fundamental weights, where
  Lusztig assumes `Y`-regular). These isomorphisms define Kashiwara's global bases of `U⁻` and
  of `V(λ)`. `(G.3)` is proved for `n = 1`, the case the induction uses.
  Integrality towards the comparison (`LusztigF/IntegralPairing.lean`, our own algebraic proofs;
  Lusztig's are geometric): [Lus] 1.4.2 (`comul_fDivPow`), 14.2.6 (a) (`comul_mem_fIntegralTensor`:
  `r(𝒜'f) ⊆ 𝒜'f ⊗ 𝒜'f`), `(θᵢ^{(n)}, θᵢ^{(n)}) ∈ ℤ[[v⁻¹]]` (`coefU_mem_intSeriesInf`, 1.4.4) and
  14.2.6 (b) (`form_mem_intLaurentInf`, `quotientForm_mem_intLaurentInf`:
  `(𝒜f, 𝒜f) ⊆ ℤ((v⁻¹)) ∩ ℚ(v)`).
  Signed global basis (`Global/SignedBasis.lean`, our own algebraic proof):
  `mem_signedGlobal_iff` characterizes `±G(b)`, `b ∈ B(∞)_ν`, as the `x ∈ U⁻_ν` with `x ∈ U⁻_ℤ`,
  `x̄ = x` and `(x, x) ∈ 1 + v⁻¹ℤ[[v⁻¹]]` (`formU_negGlobal_self`), via [Kas91] Prop. 5.1.2,
  5.1.3, the integrality 14.2.6 (b) and the injectivity in `(G.1)`. These are the conditions
  defining Lusztig's signed basis `𝐁` ([Lus] 14.2.3), so this is the one lemma identifying the
  homogeneous elements of `𝐁` with the `±G(b)`; later results only use properties of `G(b)`.
  `Global/SignedCanonical.lean` (our own proofs): Lusztig's `𝐁` itself (`signedBasis`, 14.2.3,
  no homogeneity assumed) is `{±G(b)}` (`mem_signedBasis_iff`, via [Kas91] Prop. 5.1.3 for
  inhomogeneous elements, `mem_latInf_of_formU_mem`); [Lus] 14.2.5 (a)
  (`signedBasis_eq_iUnion`); the `G(b)`, `b ∈ B(∞)_ν`, are a basis of `U⁻_ν` over `ℚ(v)` and of
  `U⁻_{ℤ,ν}` over `𝒜` (`linearIndependent_negGlobal(_laurent)`, `mem_span_negGlobal(_field)`),
  so 14.2.3 (a) holds weight by weight.
  `Global/SignedSubsets.lean` (our own proofs): `(G.3)` for all `n` (`negGlobal_mem_negFilt`),
  the subsets `𝐁_{i;≥n}`, `𝐁_{i;n}` of [Lus] 14.3.1 (`signedBasisGe`, `signedBasisAt`, the `±G(b)`
  with `εᵢ(b) ≥ n`, resp. `= n`) and [Lus] Thm. 14.3.2 (a) weight by weight over `𝒜` and `ℚ(v)`
  (`negFilt_eq_span`, `mem_range_iff_mem_span`).
  `Global/SignedBijection.lean` (our own proof): [Lus] Thm. 14.3.2 (c), the bijections
  `π_{i,n} : 𝐁_{i;0} → 𝐁_{i;n}` (`existsUnique_df_sub_mem_span`, `signedStringMap`,
  `signedStringMap_bijective`), with `π_{i,n}(±G(b)) = ±G(f̃ᵢⁿ b)` (`signedStringMap_signed`).
  `Global/CanonicalBasis.lean` (our own proofs): Lusztig's choice of signs, the subsets `B_ν` of
  [Lus] 14.4.2 (`canonicalBasisAt`, `mem_canonicalBasisAt_iff`) and the canonical basis
  `B = ⊔_ν B_ν` (`canonicalBasis`); **`B_ν = {G(b) | b ∈ B(∞)_ν}`** (`canonicalBasisAt_eq_range`,
  `mem_canonicalBasis_iff`), the one lemma identifying Lusztig's `B` with Kashiwara's global basis;
  [Lus] 14.3.3 (`signedBasis_diff_eq_iUnion`), `𝐁 = B ∪ (-B)` (`signedBasis_eq_union`) and
  Thm. 14.4.3 (a)–(e) (`canonicalBasisAt_inter_neg`, `canonicalBasisAt_inter_neg_starU`,
  `starU_image_canonicalBasisAt`, `linearIndependent_canonicalBasis(_laurent)`,
  `span_canonicalBasis(_laurent)`, `linearIndependent_canonicalBasisAt(_laurent)`,
  `span_canonicalBasisAt(_laurent)`).
  `Global/CanonicalHighestWeight.lean` (Lusztig's deduction from 14.3.2): the subsets `°𝐁_{i;n}`
  of [Lus] 14.3.1 (`signedBasisGeRight`, `signedBasisAtRight`, `signedBasisGeRight_eq_image`),
  [Lus] Thm. 14.3.2 (b) weight by weight over `ℚ(v)` (`mem_rightRange_iff_mem_span`), the subset
  `B(λ)` of [Lus] 14.4.11 (`canonicalBasisHW`, `mem_canonicalBasisHW_iff`) and **Thm. 14.4.11**:
  `b ↦ b⁻η` maps `B(λ)` bijectively onto a basis of `L_q(λ)` (`canonicalBasisHWBasis`,
  `injOn_evq_canonicalBasisHW`) and kills `B - B(λ)` (`evq_eq_zero_of_notMem_canonicalBasisHW`),
  for `X`-regular root data (Lusztig assumes `Y`-regular).
  `Global/HighestWeightInnerProduct.lean`: `ρ(Fᵢ^{(n)}) V_ℤ(λ) ⊆ V_ℤ(λ)` (cf. 19.3.2,
  `rho_qDivPow_F_smul_mem_hwIntegral`), `(V_ℤ(λ), V_ℤ(λ)) ⊆ 𝒜` (`isLaurent_formL`) and
  **[Lus] Prop. 19.3.3** (`isNegLaurent_formL_evq_sub`: `(b⁻η, b'⁻η) - δ_{b,b'} ∈ v⁻¹ℤ[v⁻¹]` for
  `b, b' ∈ B(λ)`, `X`-regular root data); the congruence modulo `v⁻¹` comes from Kashiwara's
  `(L(λ), B(λ))` instead of Lusztig's 19.1.4 (our own route), with fundamental weights, and is
  transferred from `freeCoroot R` (`formL_hwTransfer`).
  [Lus] 41.1.6, congruence part: `PBWSignedCrystal.existsUnique_canonical_congruence`.
  `Global/SignedBijectionRight.lean` (Lusztig's deduction from (c) via `σ`): [Lus] Thm. 14.3.2 (d),
  the bijections `°π_{i,n} : °𝐁_{i;0} → °𝐁_{i;n}` for right multiplication by `θᵢ^{(n)}`
  (`rightDf`, `rightDf_mk`, `existsUnique_rightDf_sub_mem_span`, `rightStringMap_bijective`).
- **Quasi-R-matrix** (M15, towards [Lus] Ch. 24–26; `QuantumGroup/QuasiR/`): over `ℚ(v)`, the
  components `Θ_ν = c_ν Σ_b b⁻ ⊗ (b*)⁺ ∈ U⁻_ν ⊗ U⁺_ν` (`quasiR`, `c_ν = ∏ᵢ (-vᵢ)^{νᵢ}`), with
  [Lus] 4.1.2 (b) for every basis of `f_ν` (`quasiR_eq_sum`), `Θ_0 = 1 ⊗ 1` (`quasiR_zero`) and
  the existence part of 4.1.2 (a), component by component, on the generators
  (`quasiR_E`, `quasiR_E_of_eq_zero`, `quasiR_F`, `quasiR_F_of_eq_zero`, `quasiR_K`); our own
  proof via the exchange identity `sum_tmul_dualBasis_of_adjoint` for dual bases. The completion
  of `U ⊗ U` is not formalized (`Θ` is used weight by weight). The uniqueness part of 4.1.2 (a)
  (`QuasiR/Uniqueness.lean`, `quasiR_unique`: a family in `U⁻_ν ⊗ U⁺_ν` with `Θ'_0 = 1 ⊗ 1`
  satisfying the `Eᵢ`-identities is `quasiR`), via `eq_zero_of_forall_E_commute`, 3.1.6, the
  independence of the `y⁻ K_μ` (`mem_serreIdeal_of_minusHom_mul_K_add`) and 1.2.15
  (`eq_zero_of_forall_quotientRDeriv_eq_zero`). The bar involution of `U` ([Lus] 3.1.12,
  `QuantumGroup/BarInvolution.lean`: `barHom`, semilinear, `Eᵢ ↦ Eᵢ`, `Fᵢ ↦ Fᵢ`,
  `K_μ ↦ K_{-μ}`, `barHom_barHom`, compatible with the bar of `f` along `x ↦ x^±`) and of
  `U ⊗ U` (`barTensor`); [Lus] 4.1.3 componentwise (`QuasiR/Inverse.lean`,
  `sum_quasiR_mul_barTensor`, `sum_barTensor_mul_quasiR`: `Σ_{ν'+ν''=ν} Θ_{ν'} Θ̄_{ν''} =
  Σ_{ν'+ν''=ν} Θ̄_{ν'} Θ_{ν''} = δ_{ν,0}`), following Lusztig's argument. The action of `Θ` on
  `M ⊗ M'` for `M'` with the finiteness property of `𝒞^{hi}` ([Lus] 3.4.7,
  `IsPlusLocallyNilpotent`; 24.1.1, `QuasiR/TensorAction.lean`, `quasiRAct`), `Δ̄ = barComul`,
  and [Lus] Lemma 24.1.2 (`act_quasiRAct`: `Δ(u)Θ = ΘΔ̄(u)`; `act_quasiRAct_barPair`:
  `u Ξ(z) = Ξ(ū z)` for `Ξ = Θ ∘ (¯ ⊗ ¯)`, 24.1.3). [Lus] Prop. 24.1.4
  (`Modified/TensorVermaQuasiR.lean`, `Modified.quasiRAct_mem_vermaTensorLattice`): `Θ` preserves
  `ʷ𝒜M_Λ ⊗_𝒜 𝒜M_{Λ'}`, with `VermaModule.isPlusLocallyNilpotent` (3.4.7 for `M_Λ`) and the bar
  involution `VermaModule.bar` of `M_Λ`. [Lus] Cor. 24.1.5
  (`Modified/TensorQuotientQuasiR.lean`, `Modified.quasiRAct_mem_fPowQuotientTensorLattice`,
  for `Λ_λ = FPowQuotient`; general quotients `quasiRAct_mem_quotTensorLattice`), via naturality
  of `Θ` (`quasiRAct_map`); no regularity or dominance hypothesis.
  [Lus] 24.3.2, `Ψ² = 1` (`QuasiR/TensorInvolution.lean`, `quasiRAct_barPair_involutive`):
  for involutions `ψ₁`, `ψ₂` compatible with the bar involution, `Ψ = Θ ∘ (ψ₁ ⊗ ψ₂)` is an
  involution of `M ⊗ M'`, from `(ψ₁ ⊗ ψ₂)Θ = Θ̄(ψ₁ ⊗ ψ₂)` and `ΘΘ̄ = 1` on `M ⊗ M'`
  (`quasiRAct_finsum_barTensor`).
  The braiding (`QuasiR/Braiding.lean`): `Θ̄ = Θ⁻¹` on `M ⊗ M'` (`quasiRBarAct`,
  `quasiRAct_quasiRBarAct`, `quasiRBarAct_quasiRAct`, [Lus] 4.1.3), and for modules with weights
  in `λ - ℕ[I]`, `λ' - ℕ[I]` the `U`-isomorphism `σ = v^{e} s Θ̄ : M ⊗ M' ≅ M' ⊗ M`
  (`braidingEquiv`), with `σ(m ⊗ v_{λ'}) = v^{-(ν, λ')} v_{λ'} ⊗ m` on a highest weight vector
  (`braiding_tmul_of_highest`) and uniqueness of `U`-maps out of `M ⊗ M'` from their values on
  `M ⊗ S`, `S` generating `M'` (`ext_tmul_of_span`); the exponent `e(ν, ν')` is the
  normalized pairing `(μ, μ') - (λ, λ')`, so no form on `X` is needed. Its hypotheses hold for
  `L_q(Λ)` (`QuasiR/BraidingHighestWeight.lean`, `IrreducibleModule.braidingEquiv`, any `Λ`). Input for Webster,
  arXiv:1309.3796v3, (1.1) and Cor. 6.11 in categorification-lean.
  `CrystalBasis/Global/TensorBar.lean`: [Lus] 19.3.4 (`hwBar_smul_U`: the bar involution of
  `L_q(λ)` satisfies `(u m)‾ = ū m̄`; our own check on generators), the bar involution of
  `ʷL_q(λ)` (`twBar`, 24.3.1) and Lusztig's `Ψ = Θ ∘ (¯ ⊗ ¯)` on `ʷL_q(λ) ⊗ L_q(λ')`
  ([Lus] 24.3.2: `tensorPsi`, `tensorPsi_tensorPsi`, `tensorPsi_smul`, `act_tensorPsi`), with the
  weight triangularity of the components `Θ_ν` (`actPair_quasiR_mem_tensorWt`,
  `actPair_quasiR_eq_zero`). `CrystalBasis/Global/TensorLattice.lean`: the matrix of `Ψ` in the
  basis `b⁺ξ_{-λ} ⊗ b'⁻η_{λ'}` (`tensorBasis`) has coefficients in `𝒜`
  (`isLaurent_repr_tensorPsi`), diagonal entries `1` (`repr_tensorPsi_self`) and is triangular
  for a refinement of Lusztig's order (`repr_tensorPsi_eq_zero`, `TensorLower`) ([Lus] 24.3.2).
  `CrystalBasis/Global/TensorCanonical.lean`: Lusztig's order on `B(λ) × B(λ')` (`TensorLt`,
  24.3.1; `TensorIdx` is locally finite), the hypotheses of Lemma 24.2.1 for `ρ`
  (`isLusztigMatrix_tensorRho`, 24.3.2), the family `π` (`tensorPi`) and **[Lus] Thm. 24.3.3 (a),
  (b)**: `(b₁ ◇ b₁')_{λ,λ'}` (`tensorCanonical`) is the unique `x ∈ ℒ` with `Ψ(x) = x` and
  `x - b₁⁺ξ_{-λ} ⊗ b₁'⁻η_{λ'} ∈ v⁻¹ℒ` (`existsUnique_tensorCanonical`; uniqueness proved directly
  rather than from (d)), with the triangularity (b) (`repr_tensorCanonical_self`,
  `tensorLt_of_repr_tensorCanonical_ne_zero`, `isNegLaurent_repr_tensorCanonical`).
  `CrystalBasis/Global/TensorCanonicalBasis.lean`: **[Lus] Thm. 24.3.3 (c), (d)**: the
  `(b₁ ◇ b₁')_{λ,λ'}` form a `ℚ(v)`-basis of `ʷL_q(λ) ⊗ L_q(λ')` (`tensorCanonicalBasis`), an
  `𝒜`-basis of `𝒜ℒ` and a `ℤ[v⁻¹]`-basis of `ℒ` (`mem_tensorLatA_iff`,
  `mem_tensorLat_iff_canonical`), and `ℒ ∩ Ψ(ℒ) → ℒ/v⁻¹ℒ` is an isomorphism
  (`bijective_tensorLatResidue`), by triangularity as Lusztig indicates.
  `CrystalBasis/Global/HighestWeightCoordinates.lean`: coordinates in the basis `b⁻η` of
  `L_q(λ)` (`canonicalBasisHWBasis`) and in the product basis `b₁⁻η ⊗ b₂⁻η'` of
  `L_q(λ) ⊗ L_q(λ')` (`tensorHWBasis`): vectors of `V_ℤ(λ)` have coordinates in `𝒜`
  (`repr_mem_of_mem_hwIntegral`), and, with fundamental weights, `L(λ)` is spanned by the `b⁻η`
  over the local ring at `v = ∞` (`lat_le_span`, Nakayama), so vectors of `L(λ)` and of
  `L(λ) ⊗ L(λ')` have coordinates in that ring (`repr_mem_of_mem_lat`, `repr_mem_of_mem_LL`).
  `CrystalBasis/Global/TensorEmbCoordinates.lean`: `𝒜 ∩ A ⊆ ℤ[v⁻¹]`
  (`isIntInv_of_algebraMap_eq`), the `𝒜`-integrality of [Lus] 23.2.3 for
  `χ : L_q(λ+λ') → L_q(λ) ⊗ L_q(λ')` (`repr_tensorEmb_evq_mem_range`) and [Lus] Prop. 25.1.2 (b)
  for root data with fundamental weights (`isIntInv_repr_tensorEmb_evq_of_fund`). The
  `ℤ[v⁻¹]`-integrality goes through Kashiwara's lattice and `χ(L(λ+λ')) ⊆ L(λ) ⊗ L(λ')` instead
  of Lusztig's 18.1.4 (our own route). `CrystalBasis/Global/TensorEmbTransfer.lean`: `L_q(λ)`,
  `χ` and `B(λ)` depend only on the pairings `⟨i, λ⟩` (`hwTransfer`,
  `tensorTransfer_tensorEmb_ev`, `repr_tensorTransfer`), so the statement transfers from the root
  datum `freeCoroot R`, which has fundamental weights: **[Lus] Prop. 25.1.2 (b)**
  (`isIntInv_repr_tensorEmb_evq`: the coordinates `f(b; b₁, b₂)` of `χ(b⁻η'')` lie in `ℤ[v⁻¹]`)
  for every `X`-regular root datum (Lusztig assumes `Y`-regular).
  `CrystalBasis/Global/TensorEmbCounit.lean`: the counit form `y⁻η ↦ ε(y)` on `L_q(λ)`
  (`hwCounit`, the coordinate at `1 ∈ B(λ)`), `(ε ⊗ 1)χ(y⁻η'') = y⁻η'` and **[Lus] Prop. 25.1.2
  (c)** (`repr_tensorEmb_evq_one`: `f(b; 1, b₂) = δ_{b,b₂}`).
  `CrystalBasis/Global/TensorPairing.lean`: **[Lus] Prop. 25.1.4** for `X`-regular root data:
  `δ_λ : ʷΛ_λ ⊗ Λ_λ → ℚ(v)`, `δ_λ(x ⊗ y) = c_ν (x, y)` on `(Λ_λ)_{λ-ν}` with
  `c_ν = ∏ᵢ (-vᵢ⁻¹)^{νᵢ}` (`tensorPairing`), is the unique counit-equivariant map with
  `δ_λ(ξ ⊗ η) = 1` (a) (`tensorPairing_act`, `tensorPairing_hwv`, `eq_tensorPairing`; uniqueness
  proved directly by applying the `Eᵢ`, `Fᵢ`, `K_μ` rather than through 23.3.6), and
  `δ_λ(b⁺ξ ⊗ b'⁻η)` is `1` for `b = b' = 1` and in `v⁻¹ℤ[v⁻¹]` otherwise (b)
  (`tensorPairing_tensorBasis_one`, `isNegLaurent_tensorPairing_tensorBasis`, from 19.3.3).
  `CrystalBasis/Global/TensorEmbTwist.lean`: **[Lus] Prop. 25.1.3**: `χ' : ʷΛ_{λ+λ'} →
  ʷΛ_{λ'} ⊗ ʷΛ_λ` (`tensorEmbTw`, `χ` followed by the flip and the twists; equivariance from
  `Δ ∘ ω = ᵗ(ω ⊗ ω) ∘ Δ`, `tensorTwistEquiv_act`) is the unique homomorphism with
  `ξ'' ↦ ξ' ⊗ ξ` (`tensorEmbTw_act`, `tensorEmbTw_hwv`, `eq_tensorEmbTw`), with coordinates
  `f(b; b₁, b₂)` (`repr_tensorEmbTw`, `isIntInv_repr_tensorEmbTw_evq`,
  `repr_tensorEmbTw_evq_one`).
  `CrystalBasis/Global/TensorTransition.lean`: `ξ_{-λ} ⊗ η_{λ'}` generates `ʷΛ_λ ⊗ Λ_{λ'}`
  (`exists_act_tmul_hwv_eq`, the generation part of [Lus] 23.3.6, proved directly by applying
  the `Eᵢ`, `Fᵢ`, `K_μ`; our own route), the map `t = (1 ⊗ δ_{λ'} ⊗ 1)(χ' ⊗ χ)` of [Lus] 25.1.5
  (`tensorTransition`, `tensorTransition_act`, `tensorTransition_hwv`) and **[Lus] Lemma 25.1.6**
  (`tensorTransition_sub_mem_tensorLatNeg`, `tensorTransition_mem_tensorLatNeg`,
  `surjective_tensorTransition`; coordinates `repr_tensorTransition_sub`), `X`-regular root data.
  `CrystalBasis/Global/TensorTransitionCanonical.lean`: `B(λ) ⊆ B(λ'+λ)`
  (`canonicalBasisHW_subset_add`), `Ψ(ξ ⊗ η) = ξ ⊗ η` (`tensorPsi_hwv`), **[Lus] Lemma 25.1.9**
  (`tensorTransition_tensorPsi`: `tΨ = Ψt`), `t(v⁻¹ℒ) ⊆ v⁻¹ℒ`
  (`tensorTransition_mem_tensorLatNeg_of_mem`), **[Lus] Lemma 25.1.7**
  (`tensorTransition_tensorCanonical_sub_mem`, `tensorTransition_tensorCanonical_mem`) and
  **[Lus] Prop. 25.1.10** (`tensorTransition_tensorCanonical`: `t` maps
  `(b ◇ b'')_{λ'+λ,λ'+λ''}` to `(b ◇ b'')_{λ,λ''}` for `b ∈ B(λ)`, `b'' ∈ B(λ'')`;
  `tensorTransition_tensorCanonical_eq_zero`: to `0` otherwise).
  `CrystalBasis/Global/ModifiedCanonical.lean`: **[Lus] Thm. 25.2.1 (a), (b)** over `ℚ(v)`: for
  `ζ ∈ X` and `b, b'' ∈ B`, `b ◇_ζ b''` (`modifiedCanonical`) is the unique `u ∈ U̇1_ζ` with
  `u(ξ_{-λ} ⊗ η_{λ''}) = (b ◇ b'')_{λ,λ''}` whenever `λ'' - λ = ζ`, `b ∈ B(λ)`, `b'' ∈ B(λ'')`
  (`existsUnique_modifiedCanonical`, `modTensorAct_modifiedCanonical`), and
  `u(ξ_{-λ} ⊗ η_{λ''}) = 0` otherwise (`modTensorAct_modifiedCanonical_eq_zero`); moreover
  `b ◇_ζ b'' ∈ 𝒜U̇` (`modifiedCanonical_mem_aForm`, via [Lus] 23.3.2(a)), and **(c)**
  `b ◇_ζ b''` is fixed by the bar involution of `U̇` (`bar_modifiedCanonical`, via
  `modTensorAct_bar`: `ū(ξ_{-λ} ⊗ η_{λ''}) = Ψ(u(ξ_{-λ} ⊗ η_{λ''}))`). The bar involution of `U̇`
  ([Lus] 23.1.8) is `Modified.bar` (`Modified/Bar.lean`: `bar_elt`, `bar_smul`, `bar_bar`,
  `bar_mul`, `bar_one`, `bar_leftAct`, `bar_leftActOne`). Uniqueness
  uses our own route in place of 23.3.8: the bifiltration of `ʷM_λ ⊗ M_{λ''}` by degrees
  (`tensorDepth`, `exists_triAct_eq`) and injectivity of `ʷM_λ ⊗ M_{λ''} → ʷΛ_λ ⊗ Λ_{λ''}` in
  degrees `≤ ⟨i, λ⟩, ⟨i, λ''⟩` (`eq_zero_of_tensorIrrProj_eq_zero`). Hypothesis: Lusztig assumes
  `Y`-regular; the statements assume `hY` (dominant `λ` with all `⟨i, λ⟩` arbitrarily large), which
  follows from `Y`-regularity, together with `R.IsXRegular` for the global basis of `Λ_λ`. `hY`
  cannot be dropped: for an `X`-regular datum of type affine `A₁` with dependent `i ∈ Y`, every
  dominant `λ` has `⟨i, λ⟩ = 0` and uniqueness fails (module docstring). `hY` holds for every
  `Y`-regular datum, in particular for every `X`-regular datum of finite type (the Cartan matrix
  is invertible, so the `i ∈ Y` are linearly independent).
  `CrystalBasis/Global/CanonicalTriangular.lean`: the canonical basis `B` of `f` gives bases
  `b⁺`, `b⁻` of `U⁺`, `U⁻` (`canonicalPlusBasis`, `canonicalMinusBasis`) with `𝒜`-span `𝒜U⁺`,
  `𝒜U⁻`, hence the triangular bases `b⁻ 1_λ b'⁺` of `U̇` over `ℚ(v)` and of `𝒜U̇` over `𝒜`
  ([Lus] 23.2.1 (b), 23.2.2 (b) with `B`: `Modified.triangularBasisCanonical`,
  `Modified.aTriangularBasisCanonical`).
  `CrystalBasis/Global/ModifiedCanonicalBasis.lean`: **[Lus] Thm. 25.2.1 (d)** (same hypotheses
  `R.IsXRegular`, `hY`): the `b ◇_ζ b''` form a `ℚ(v)`-basis of `U̇`
  (`Modified.modifiedCanonicalBasis`) and an `𝒜`-basis of `𝒜U̇`
  (`Modified.aModifiedCanonicalBasis`), by unitriangularity with respect to the triangular bases
  (`modifiedCanonical_sub_mem_span`: `b ◇_ζ b'' - b''⁻ b⁺ 1_ζ` is a combination of `b₂⁻ b₁⁺ 1_ζ`
  with `tr |b₁| < tr |b|`, `tr |b₂| < tr |b''|`, cf. 25.2.1 (e); Lusztig uses `b⁺ b''⁻ 1_ζ`) and
  `Module.Basis.ofUnitriangular` (`LinearAlgebra/Basis/Unitriangular.lean`).
  `CrystalBasis/Global/ModifiedCanonicalForm.lean`: **[Lus] Thm. 26.3.1 (a)** (same hypotheses
  `R.IsXRegular`, `hY`): `(b ◇_ζ b'', b₁ ◇_{ζ₁} b₁'') ≡ δ_{ζ,ζ₁} δ_{b,b₁} δ_{b'',b₁''}` modulo
  `v⁻¹A`, `A` the local ring at `v = ∞` (`Modified.form_modifiedCanonical_sub_mem`, basis form
  `Modified.form_modifiedCanonicalBasis_sub_mem`), via the statement (c) of its proof
  (`isNegLaurent_tensorIrrForm_tensorCanonical_sub`, from 24.3.3 (b) and 19.3.3) and the limit
  26.2.3; hence Lusztig's form on `U̇` is nondegenerate over `ℚ(v)`
  (`Modified.eq_zero_of_forall_form_eq_zero`; our own deduction, by formal reality of
  `A/v⁻¹A = ℚ`) and at every parameter transcendental over `ℚ`
  (`Modified.eq_zero_of_forall_form_eq_zero_of_transcendental`).
  `CrystalBasis/Global/ModifiedCanonicalSigned.lean`: **[Lus] Thm. 26.3.1 (b)** (same hypotheses
  `R.IsXRegular`, `hY`): `β ∈ U̇` lies in `B ∪ (-B)` if and only if `β ∈ 𝒜U̇`, `β̄ = β` and
  `(β, β) ∈ 1 + v⁻¹A` (`Modified.mem_signedCanonicalBasis_iff`, the set of these `β` being
  `Modified.signedCanonicalBasis`), via `Modified.exists_repr_modifiedCanonicalBasis_eq_algebraMap`
  (`(x, x) ∈ A` forces the coordinates of `x` in `B` into `A`, our own scaling argument in place of
  the leading-coefficient step of 14.2.2 (b)).
  **Column comparison and integral restriction** ([Lus] 23.2.5): `Modified.columnEquiv`,
  `Modified.columnEquiv_leftActOne`, `Modified.columnEquiv_mem_aForm_iff`, and
  `Modified.aColumnEquiv` compare the actual fixed columns and their integral intersections
  along root-datum maps, without regularity or `hY`. **Element construction** following
  25.2.2: `Modified.columnCanonical` transports from the free-coroot auxiliary datum; with
  `R.IsXRegular` but no target `hY`, it lies in the specified column and integral form and is
  bar-fixed (`columnCanonical_mem_range`, `columnCanonical_mem_aForm`, `bar_columnCanonical`).
  This auxiliary datum is not the printed simply connected datum; it preserves `IsXRegular`
  and has arbitrarily large dominant weights, so the generalized column comparison applies.
  **Transported bases** ([Lus] Cor. 25.2.3): `Modified.columnCanonicalBasis` and
  `Modified.aColumnCanonicalBasis` are bases of the existing `U̇` and `𝒜U̇`, with `IsXRegular`
  but no target `hY`. Their vectors are `columnCanonical`; the proof transports the
  unitriangular expansion through `columnEquiv` and uses the integral triangular coordinates.
  **Normalized form and endpoints** ([Lus] 26.3.1(a–b)): `Modified.form_columnEquiv`
  transports the existing normalized form. `Modified.form_columnCanonical_sub_mem` and
  `Modified.form_columnCanonicalBasis_sub_mem` prove almost orthonormality without target `hY`.
  The actual transported basis gives nondegeneracy over `ℚ(v)` and at transcendental parameters
  (`Modified.eq_zero_of_forall_form_eq_zero_of_isXRegular`,
  `Modified.eq_zero_of_forall_form_eq_zero_of_transcendental_of_isXRegular`).
  `Modified.exists_repr_columnCanonicalBasis_eq_algebraMap` gives local-ring coordinates when
  the self-pairing lies in `InfinityLocalRing`; `Modified.mem_signedColumnCanonicalBasis_iff`
  proves the signed characterization with only `IsXRegular`. Local-ring pairing/coordinate
  integrality is not a Laurent-integer-valued pairing claim; the integral-form condition and
  the integral basis are over `ℤ[v,v⁻¹]`.
  **Agreement under valid hypotheses:** `Modified.columnCanonicalBasis_eq_modifiedCanonicalBasis`
  and `columnCanonical_eq_modifiedCanonical`, by the signed characterization and triangular
  leading coefficients. The old APIs are retained as compatibility statements.
  Remaining route hypothesis for the general printed 26.3.1: `IsXRegular`.
  The original dominant-tensor uniqueness characterization retains `hY` (necessarily; it holds for
  `Y`-regular data, `existsUnique_modifiedCanonical_of_isYRegular`); properties 25.2.1 (a), (b)
  hold for `columnCanonical` without `hY` (`modTensorAct_columnCanonical`,
  `ModifiedCanonicalTransfer.lean`).
- **Crystal bases of `L_q(λ)`** (M15): Kashiwara's grand loop ([HK] §5.3) is complete
  (`GrandLoop.allProp`), giving existence ([HK] Thm. 5.1.1, `GrandLoop.isCrystalBase`) and uniqueness
  ([HK] Lemma 5.2.3, `GrandLoop.eq_base_of_isCrystalBase`) of the crystal base `(L(λ), B(λ))` of
  `L_q(λ)` for every dominant `λ`, for `v` transcendental and a discrete valuation ring
  `A ⊆ k = A[ϖ⁻¹]`, `ϖ ↦ v⁻¹`. `GrandLoop/PropA` locally repairs the false auxiliary
  ordinary-operator identification used for the uniform bound in Lemmas 5.3.7–5.3.8, without
  changing Prop. 5.3.9. For Lemma 5.3.15, the library uses an independent stable-lattice proof
  (`ShapovalovLimit`, `GrandLoop/{Stable,Dual,Purity}`), not a reconstruction of the explicitly
  delegated Exercise 5.13(b)-from-(a) argument. That reconstruction remains partial; the exercise
  is not a confirmed proof gap (see `ERRATA.md`). Uniqueness of crystal bases of every
  module in `𝒪_int` ([HK] Thm. 5.2.1, `GrandLoop.exists_equiv_of_isCategoryOInt`, any number of
  summands; the decomposition `M ≅ ⊕ⱼ L_q(λⱼ)` comes from complete reducibility, [HK] Thm. 3.5.4,
  `IsCategoryOInt.exists_linearEquiv_dfinsupp`); consequently the crystal of such a crystal base
  is `⊔ⱼ B(λⱼ)` with highest weight elements the `u_{λⱼ}` ([Kas] (4.6),
  `GrandLoop.exists_crystalEquiv_sigma_of_isCategoryOInt`). The tensor product of crystal bases
  ([HK] Thm. 4.4.1) is proved for arbitrary integrable modules, not only finite-dimensional ones
  (`TensorModule.isCrystalBase_tensor_integrable`, `nonempty_crystalEquiv_integrable`). For
  `B(∞)`: the crystal `crystalInf`, `B(∞)* = B(∞)`, the strict embeddings `Ψᵢ` ([Kas93a]
  Thm. 2.2.1 (i)) and the Kashiwara–Saito characterization (`equivInf`) are proved, for `A/ϖA`
  formally real. **Comparison with path crystals** ([Kas96] Thms. 3.1, 3.2, 4.1), for `A/ϖA`
  formally real: the similarities of `B(∞)` and `B(λ)`, the embeddings `B(λ₁ + λ₂) → B(λ₂) ⊗ B(λ₁)`,
  and `ψ_* B(λ) ≅ B(π_{ψ λ})` for every morphism of Cartan data `ψ` from the root datum to a
  realization over `ℝ` (`GrandLoop.existsUnique_equiv_pathCrystal`); hence the crystal of
  `L_q(λ)` is normal (`GrandLoop.isNormal_crystalHW`). Such a `ψ` exists for every `X`-regular root datum
  (`LusztigCartanDatum.RootDatum.stdHom`, `GrandLoop.existsUnique_equiv_pathCrystal'`), and all hypotheses
  hold over `ℚ(v)` with `A` the local ring at `v = ∞`, for every Cartan datum
  (`GrandLoop.isNormal_crystalHW_ratFunc`).
- **Braid automorphisms `Tᵢ` in general** (M15): **`braidEquivOfGeneric`**: Lusztig's `Tᵢ` is an
  algebra automorphism (explicit reversal-conjugate inverse) at every node of every Cartan
  datum, in arbitrary rank, over any field and root-datum lattice, under explicit q-factorial
  nonvanishing hypotheses (`BraidSerreGeneric`); `braidEquivOfNotRoot` needs only `v ≠ 0` not a
  root of unity. All defining relations are proved in every degree (`Diagonal`, `Recovery`,
  `NeighborSerreGeneral`, `GeneralSerre`). Braid relations: length two and simple-edge length
  three in general (`GeneralRelations.lean`), the named Bₙ/Cₙ/F₄ actions, and the `G₂`
  length-six relation with the named `G₂` action (`artinHom_G₂`). In arbitrary rank
  (`BraidRelationsGeneral`, `DoubleEdgeGeneral`, `GeneralArtin`): lengths three, four and six
  under the third-node condition `BraidOuterCondition` (triangles with entries `-1` allowed,
  `TriangleRelation`), and the Artin-group action `braidArtinHom` of
  `D.cartanMatrix.coxeterMatrix.ArtinGroup`; named actions for all of Mathlib's finite-type Cartan
  matrices, for every Cartan datum of finite type (`braidArtinHomOfIsFiniteCartan`) and for every
  simply-laced datum (`FiniteTypeArtin`, `FiniteCartanArtin`). For `v` not a root of unity the
  braid relations hold for every Cartan datum (`isBraidLiftable_braidEquivOfNotRoot`,
  `braidArtinHomOfNotRoot`, `ModuleSymmetry/Braid.lean`, via integrable modules). On `U̇`, `𝒜U̇`
  and `_S U̇` for every `𝒜`-algebra `S` (roots of unity included): `Modified.isBraidLiftable_braid`,
  `isBraidLiftable_braidA`, `isBraidLiftable_braidR` ([Lus] 41.1.1, 41.1.2, 41.1.8). Remaining:
  action faithfulness (not pursued) and the relations for
  `U` itself over a field at a root of unity outside `BraidOuterCondition`.
- **Weight-basis cleanup**: `KacMoody/WeightBasis.lean` provides the shared
  `IsHDiagonalizable.weightBasis` construction. `diagWeightBasis` and
  `IsCategoryO.weightBasis` now use it, preserving their original index types and public names.
- Canonical bases are proved in every rank by the global-basis route ("Global basis of `f`"
  above). A finite-type route through PBW bases and Lusztig's lemma
  (`Hecke/KazhdanLusztig/Canonical.lean`) is not needed for them; its PBW ingredients are
  used for 41.1.6 (the PBW basis is proved in every finite type,
  `finiteTypePBWBasis` (below; rank two: `a2PBWBasis`, `b2PBWBasis`), and the root vectors along reduced words lie in `U⁺` in every rank
  for every Cartan datum, `rootVector_mem_adjoin_of_isReduced`).
  `PBW/RootVectorWeights.lean` proves the conjugation-character formula for actual braid root
  vectors along every word (`rootVector_conj_of_not_root`), over any field at a nonzero parameter
  not a root of unity. The finite-type reduced-word result combines it with existing `U⁺`
  membership (`rootVector_mem_adjoin_and_adWeightSpace_of_isFiniteCartan`).
  `PBW/RootVectorGrading.lean` identifies actual finite-type root vectors and ordered monomials
  with the existing nonnegative root-lattice pieces (`rootVector_mem_plusWeightSpace_of_isFiniteCartan`,
  `pbwMonomial_mem_plusWeightSpace_of_isFiniteCartan`). Integer character independence follows
  from the Cartan determinant; prefix-root nonnegativity follows from character separation and
  nonvanishing. No independent-roots, characteristic-zero or transcendence premise is added.
  `PBW/Monomials.lean` defines
  ordered root-vector monomials and proves their product formula and an independence criterion;
  `PBW/Independence.lean` discharges the criterion using the triangular decomposition, giving
  `linearIndependent_pbwMonomial_of_isReduced` for every Cartan datum (root vectors in `U⁺`:
  `PBW/RootVectorsNotRoot.lean`), and `linearIndependent_pbwMonomial_of_isFiniteCartan` in finite type.
  These independence results need a nonzero, non-root-of-unity parameter, not transcendence or
  characteristic zero. `PBW/RootEnumeration.lean` proves reduced-word prefix-root enumeration
  without repetitions and all-positive-root enumeration for longest words in the classical
  characteristic-zero realization. `PBW/KostantCounting.lean` proves an equivalence with the
  existing Kostant root indices using finite-type multiplicity one, a weight-preserving exponent
  fiber equivalence, and Kostant cardinality for realized signed quantum prefix-degree sums.
  `PBW/GenericBasis.lean` identifies the actual natural-degree fibers with the realized fibers,
  proves their Kostant cardinalities, and applies independence and graded dimensions to prove
  degreewise and global spanning. `finiteTypePBWBasis` is a genuine basis of `U⁺` with exactly
  the ordered braid-root monomials as vectors; `exists_finiteTypePBWBasis` supplies a longest
  reduced word and its basis without a supplied enumeration or basis premise. The dimension-count
  spanning there requires characteristic zero and transcendence; the basis itself now uses the
  straightening proof of `PBW/FiniteTypeSpan.lean` and needs only a nonzero non-root-of-unity
  parameter. `PBW/NegativeBasis.lean` proves the actual Chevalley
  restriction `U⁺ ≃ₐ U⁻` (without parameter restrictions), intertwines root vectors and ordered
  monomials using the explicit conjugated operators `C Tᵢ C⁻¹`, and constructs the negative
  PBW basis with ambient finite-support reconstruction and existence without a supplied word.
  Negative independence and the basis only require the nonzero non-root-of-unity parameter. `PBW/TriangularBasis.lean` now identifies
  the quotient tensor factors with the actual generated subalgebras and proves actual
  negative–toral–positive multiplication is a linear equivalence, requiring only a nonzero
  non-root-of-unity parameter. `finiteTypeFullPBWBasis` tensors the negative, toral and positive
  bases; its vectors are precisely negative monomial times `K_μ` times positive monomial.
  It gives finite-support reconstruction, and `exists_finiteTypeFullPBWBasis` supplies the
  longest reduced word internally. The full basis retains finite type and the explicit
  Chevalley-conjugated negative braid convention, at any nonzero non-root-of-unity parameter.
  `PBW/RootVectorGeneration.lean` proves simple-degree scalar proportionality to `Eᵢ`
  directly from the word grading, without parameter restrictions. Longest-word root
  enumeration and braid nonvanishing then identify, for each `Eᵢ`, a root vector equal
  to a nonzero scalar multiple of it. Thus these actual root vectors generate `U⁺` as
  an algebra at every nonzero non-root-of-unity parameter over an arbitrary coefficient
  field (with a characteristic-zero auxiliary classical realization). Algebra generation
  does not show the ordered-monomial span is closed under multiplication.
  `PBW/RankTwoA2LocalSpan.lean` supplies a local straightening ingredient: quadratic
  Serre relations in any ambient algebra imply that ordered twisted-commutator monomials
  span its two-generator subalgebra. Applied to any simple edge, `span_a2PBWMono_pair`
  removes the exact-two-node ambient restriction and requires only `v ≠ 0`;
  `span_a2PBWMono_pair_reverse` identifies the spans for the two edge orientations.
  `PBW/RankTwoA2BraidSpan.lean` then identifies the actual recursive
  `CoxeterSystem.pbwMonomial` along `iji` with the local monomials and proves that
  `iji` and `jij` have equal ordered spans (`span_pbwMonomial_a2_braid`). This step
  requires actual Lusztig generator images and `vᵢ - vᵢ⁻¹ ≠ 0`, the denominator
  condition in the third-root-vector formula; the non-root-of-unity operators qualify.
  `PBW/RankTwoA2ContextSpan.lean` factors actual recursive ordered spans under append
  and proves A₂ braid-span equality in arbitrary prefix/suffix context. Prefix transport
  needs only the local span equality; suffix transport additionally requires equality
  of the local composite automorphisms. The actual non-root-of-unity specialization
  discharges this via `isBraidLiftable_braidEquivOfNotRoot` (no diagram condition).
  `PBW/RankTwoCommutingContextSpan.lean` proves the actual commuting-node length-two
  ordered-span equality and arbitrary-context transport via full automorphism equality.
  `PBW/SimplyLacedSpanInvariance.lean` uses the actual Coxeter braid-move and Matsumoto
  APIs to prove reduced-word span independence for any Coxeter system of the given
  simply-laced Cartan matrix, at nonzero non-root-of-unity parameters. The existing
  simply-laced theorem discharges `D.BraidOuterCondition`; finite type is not needed.
  `PBW/SimplyLacedLongestSpan.lean` now proves actual longest-word ordered spanning
  in finite simply-laced Cartan type at nonzero non-root-of-unity parameters over
  arbitrary fields. Longest-element descents, reduced-word span independence, and
  incrementing the first exponent give stability under left multiplication by every
  positive generator, hence inclusion of the positive algebra. Actual finite-type
  root-vector membership gives the reverse inclusion. The equality retains a finite
  Coxeter system and finite Cartan hypotheses; no transcendental basis argument is used.
  `PBW/SimplyLacedBasis.lean` combines that equality with the existing finite-Cartan
  independence theorem (which already works at nonzero non-root-of-unity parameters)
  to construct actual positive and Chevalley-conjugated negative PBW bases. Both
  have exact ambient apply formulas and finite coordinate reconstruction, with no
  characteristic-zero or transcendence requirement on the quantum coefficient field.
  A longest reduced word and both bases are constructed without supplied spanning
  or basis hypotheses. Finite Cartan type, simple lacing and finite Coxeter group
  hypotheses remain explicit. `PBW/SimplyLacedTriangularBasis.lean` tensors these
  actual bases with the toral basis and maps through the existing actual triangular
  multiplication equivalence to give the full negative–toral–positive basis, with
  exact ambient vectors and finite-support reconstruction of every quantum-group
  element. Existence constructs the longest reduced word internally. The same
  finite simply-laced, finite Coxeter, nonzero non-root-of-unity hypotheses are
  retained, without characteristic zero or transcendence on the quantum field.
  Negative monomials retain the Chevalley-conjugated braid convention and unchanged
  word order. `PBW/RankTwoB2LocalSpan.lean` proves that the raw and normalized B₂
  ordered monomials span the actual two-generator subalgebra at a double edge in
  arbitrary ambient Cartan data, removing the exact-two-node hypothesis. It uses
  the existing straightening operators through a two-letter free algebra and
  retains the explicit nonzero parameter and denominator conditions
  `vᵢ - vᵢ⁻¹ ≠ 0` and `[2]ᵢ! ≠ 0`, without characteristic-zero, transcendence,
  non-root-of-unity or finite-type hypotheses. `PBW/RankTwoB2BraidSpan.lean` proves
  that the reversed elements `Eᵢ < x' < y' < Eⱼ` (`y' = EⱼEᵢ - vᵢ⁻²EᵢEⱼ`, `x' = y'Eᵢ - Eᵢy'`)
  satisfy the B₂ straightening relations in the opposite algebra (`B2PBW.rel_op`, the Serre
  relations being palindromic), hence reverse-orientation local spanning
  (`B2PBW.span_revMono_eq_adjoin`, `span_b2RevMono_pair`). It identifies the actual recursive
  PBW monomials of both words `i j i j` and `j i j i` (`pbwMonomial_b2_eq`,
  `pbwMonomial_b2_rev_eq`: `Tⱼ(Eᵢ) = y'`, `TⱼTᵢ(Eⱼ) = [2]ᵢ!⁻¹x'`, `TⱼTᵢTⱼ(Eᵢ) = Eᵢ`), so both
  span the two-generator subalgebra in arbitrary ambient data (`span_pbwMonomial_b2_braid`),
  and proves B₂ span invariance in arbitrary prefix/suffix word context
  (`span_pbwMonomial_b2_context`, `span_pbwMonomial_b2_context_of_not_root`).
  `PBW/OrderedSpan.lean` proves an abstract straightening theorem: if
  `x_b x_a - c x_a x_b` lies in the span of the ordered monomials in the letters strictly
  between `a` and `b` for all `a < b` (`OrderedSpan.IsLS`), the ordered monomials span the
  generated subalgebra (`OrderedSpan.span_mono_eq_adjoin`; induction on the lexicographic
  letter-count vector and the number of inversions), together with the transport of these
  relations along a word by algebra endomorphisms (`isLS_cons`, `isLS_altVec`).
  `PBW/RankTwoG2Relations.lean` proves, from the two G₂ Serre relations only, the relations
  between the first letter and the later root vectors along both words `i j i j i j` and
  `j i j i j i` (explicit Serre certificates; `G2PBW.baseRel_fwd`, `G2PBW.baseRel_rev`), and
  `PBW/RankTwoG2BraidSpan.lean` identifies the actual root vectors (`altVec_g2`,
  `altVec_g2_rev`), proves that both six-letter words span the two-generator subalgebra in
  arbitrary ambient data (`span_pbwMonomial_g2`, `span_pbwMonomial_g2_rev`, `vᵢ - vᵢ⁻¹ ≠ 0`,
  `[3]ᵢ! ≠ 0`) and G₂ span invariance in word context
  (`span_pbwMonomial_g2_context_of_not_root`). `PBW/FiniteTypeSpan.lean` combines all four
  rank-two moves: reduced-word independence of ordered PBW spans
  (`span_pbwMonomial_of_isReduced_of_isFiniteCartan`, [Jan] Prop. 8.22 a)) and longest-word
  spanning (`span_pbwMonomial_longest_of_isFiniteCartan`, [Jan] Thm. 8.24, [Lus] Cor. 40.2.2)
  in every finite type, over any field at any nonzero parameter which is not a root of unity.
  Hence `finiteTypePBWBasis`, `finiteTypeNegativePBWBasis`, `finiteTypeFullPBWBasis` (bases of
  `U⁺`, `U⁻`, `U`) no longer assume characteristic zero or a transcendental parameter.
  Other later targets:
  infinite-dimensional extensions of quantum `sl₂` classification
  and valid restricted extensions of the Hom dimension bound.
  Finite-dimensional exhaustion and parameter uniqueness are proved for both signs at generic
  parameter. The unrestricted Verma Hom dimension bound is false
  (see M12); finite-dimensional quantum classification does not classify all infinite-dimensional
  simple modules.
- Citations: section, theorem and equation numbers are checked against the cited edition
  (see `AGENTS.md`, "Citations").

## Non-goals

Anything outside the scope in `AGENTS.md`; geometric methods (perverse sheaves, flag varieties);
KLR algebras, 2-Kac–Moody algebras and categorical actions (for now); affine-specific theory
beyond what the general Kac–Moody results give.

## Upstreaming candidates

(List self-contained, Mathlib-ready results here as they land.)

- `DirectSum.toLieModule`, the ring `End_L(Q)` and `Hom(Q, −)` as a functor to right
  `End(Q)`-modules (`LieLean/Algebra/Lie/ProjectiveGenerator.lean`).

- `LinearMap.BilinForm.eq_zero_of_baseChange_tmul_one_eq_zero`, `exists_eq_sum_tmul_basis`
  (`LieLean/LinearAlgebra/BilinearForm/TensorProduct.lean`).

- PBW: `LieLean/Algebra/Lie/UniversalEnveloping/PBW.lean`, `TensorDecomposition.lean`,
  `Filtration.lean`, `Graded.lean`, `Free.lean`, `Domain.lean`
  (`UniversalEnvelopingAlgebra.map` is also missing from Mathlib).
- `FreeLieAlgebra.toFreeAlgebra_injective`, `FreeLieAlgebra.induction_on`
  (`LieLean/Algebra/Lie/Free.lean`).
- `LieIdeal.lift`, `LieIdeal.mkHom` (`LieLean/Algebra/Lie/Quotient.lean`).
- `LieSubalgebra.lieSpan_toSubmodule_eq_span_adProd` (`LieLean/Algebra/Lie/Subalgebra.lean`).
- `IsSl2Triple` lemmas in `KacMoody/IntegrableWeyl.lean`; `LieModule.locallyNilpotentSubmodule`,
  `exists_toEnd_pow_eq_zero_of_lieSpan` in `KacMoody/Integrable.lean`.
- `LieLean/Algebra/Lie/Sl2.lean` (finite-dimensional sl₂-modules over any char-0 field);
  `Module.End.iSup_iInf_eigenspace_eq_top_of_commute` (`KacMoody/FiniteDimensional.lean`).
- `LieAlgebra.Basis.ad_e_pow_e_eq_zero`, `ad_f_pow_f_eq_zero`; `RootPairing.GeckConstruction.
  equivToLieAlgebra` (`KacMoody/Geck.lean`).
- `Matrix.ToLieAlgebra` API (`lift`, `hom_ext`, generator lemmas),
  `AddMonoidAlgebra.degreeDerivation`,
  `LieAlgebra.ExtendScalars.evalHom` (`KacMoody/ToLieAlgebra*.lean`).
- `LieAlgebra.ad_neg_pow_apply_eq_sum`, `UniversalEnvelopingAlgebra.mapEquiv`, and the generic part
  of `KacMoody/SerreAssociative.lean` (associative Serre algebra ≃ `U` of the Serre Lie algebra).
- `LieModuleEquiv.ofBijective`, `LieSubmodule.Quotient.lift` (`LieLean/Algebra/Lie/Quotient.lean`);
  `LieSubmodule.Subquotient`,
  `LieSubmodule.Quotient.nonempty_lieModuleEquiv_of_surjective` (`KacMoody/CompositionSeries.lean`).
- `LieLean/GroupTheory/Coxeter/{Exchange,Deletion,Bruhat,GeometricRepresentation,Parabolic,
  Parabolic/CoxeterSystem,Matsumoto,Longest,RankTwoParabolic}.lean`; `IsAlgClosed.exists_orderOf_eq`;
  `Matrix.IsFiniteCartan.mul_le_three`, `det_three_pos`, `braidOuterCondition`,
  `Matrix.IsGeneralizedCartan.isFiniteCartan_of_mul_le_three`
  (`LinearAlgebra/Matrix/Cartan/FiniteRankTwo.lean`).
- Strong exchange condition (`LieLean/GroupTheory/Coxeter/Exchange.lean`, Mathlib lacks it);
  Iwahori–Hecke algebra and bar involution (`GroupTheory/Coxeter/Hecke/{Basic,Bar}.lean`).
- Chevalley–Eilenberg complex (`LieLean/Algebra/Lie/Homology/{ChevalleyEilenberg,Complex,
  ChainComplex}.lean`).
- `Module.End.mem_iSup_maxGenEigenspace_of_prod_apply_eq_zero`, `iSupIndep.mem_of_mem_iSup_of_le`
  (`KacMoody/Blocks.lean`).
- `LinearIndependent.of_comp_ratHom`, `LaurentPolynomial.eval₂_injective_of_transcendental`,
  `FreeAlgebra.wordBasis`, `FreeAlgebra.mapCoeffs`, `FreeAlgebra.weightProj`
  (`QuantumGroup/GabberKac/*.lean`); q-binomials `QuantumGroup/QBinomial.lean`;
  `Submodule.endStab`/`endDescend`; Bialgebra/HopfAlgebra instances on `U_q`.
- `KacKazhdan/{Polynomial,Hyperplane,Factorization}.lean` (homogeneous components, products of
  affine hyperplane polynomials); `Matrix.jantzenSpace`, `Matrix.sum_finrank_jantzenSpace`
  (Jantzen order formula for matrices over `K[X]`, `Jantzen/OrderFormula.lean`).
- `LieLean/GroupTheory/Coxeter/Squares.lean` (Bruhat squares, BGG signs);
  `IsSl2Triple.eq_zero_of_toEnd_e_pow_eq_zero` (`BGG/Sl2.lean`).
- `Submodule.finrank_span_le_of_comp_ratHom`, `LinearMap.finrank_range_eq_of_ker_eq`
  (`QuantumGroup/IrreducibleCharacter/Rank.lean`).
- Kostant's codifferential/Laplacian framework (`KacMoody/Kostant/Laplacian.lean`), `cocycleMap`.
- `Module.End.weightSpaceOf`, `iSupIndep.mem_of_mem_iSup_of_le`
  (`LieLean/LinearAlgebra/Eigenspace/Weight.lean`).
- Crystal lemmas: highest-weight elements, injectivity of strict morphisms, `Crystal.sigma`
  (`Crystal/Path/{Isomorphism,Decomposition}.lean`).
- Lusztig's lemma on canonical bases (`Hecke/KazhdanLusztig/Canonical.lean`) and [Lus] Lemma
  24.2.1 for families over posets with finite intervals (`.../CanonicalFamily.lean`).
- Abstract crystals: `LieLean/RepresentationTheory/Crystal/{Basic,Tensor,Normal,WeylAction,
  Character,Subcrystal}.lean`.
- Tits cone and fundamental chamber (`LinearAlgebra/Matrix/Cartan/TitsCone*.lean`).
- `Matrix.dotProduct_diagonal_mul_mulVec_reflection`
  (`LinearAlgebra/Matrix/Cartan/FiniteType.lean`).
- `UniversalEnvelopingAlgebra.ker_map_eq_span`, `LieHom.descend`
  (`LieLean/Algebra/Lie/UniversalEnveloping/Kernel.lean`).
- `Finsupp.PairInvolution.sum_neg_one_pow_card_eq_ite`
  (`LieLean/Combinatorics/Enumerative/SignReversingInvolution.lean`);
  `iSupIndep.of_map` (`KacMoody/CharacterVerma.lean`).
- Tits' criterion for a group generated by involutions acting on a dihedrally positive system
  to be a Coxeter group (`LinearAlgebra/Matrix/Cartan/WeylGroupTits.lean`); Chebyshev positivity
  helpers and `Matrix.coxeterMatrix` of a GCM (`WeylGroupCoxeter.lean`).
