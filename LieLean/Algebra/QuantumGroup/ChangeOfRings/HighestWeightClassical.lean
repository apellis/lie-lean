/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import LieLean.Algebra.QuantumGroup.Frobenius.PairingRecursion
import LieLean.Algebra.QuantumGroup.Character

/-!
# The contravariant form of `V_𝒜(λ)` at `v = 1`

Let `λ` be a dominant weight of an `X`-regular root datum with finitely many simple roots,
`L_q(λ)` the irreducible highest weight module over `ℚ(v)` (`IrreducibleModule`),
`V_𝒜(λ) = U⁻_𝒜 η ⊆ L_q(λ)` its `𝒜`-form (`hwIntegral`), `𝒜 = ℤ[v, v⁻¹]`, and `k` a field of
characteristic zero which is an `𝒜`-algebra with `v ↦ 1`. The classical limit is
`V₁(λ) = k ⊗_𝒜 V_𝒜(λ)`, with the specialized divided powers `Eᵢ^{(n)}`, `Fᵢ^{(n)}` acting on the
second factor.

The contravariant form `( , )` of `L_q(λ)` with `(η, η) = 1` ([Lus] 19.1.2) takes values in `𝒜` on
`V_𝒜(λ)` (`isLaurent_formL`), so it specializes to a `k`-bilinear form on `V₁(λ)`. We show that
this form is symmetric, satisfies `(Eᵢ^{(n)} x, y) = (x, Fᵢ^{(n)} y)` and is nondegenerate.

## Main definitions

* `QuantumGroup.hwIntegralForm`: the `𝒜`-valued form on `V_𝒜(λ)`.
* `QuantumGroup.hwIntegralBasis`: the canonical basis `b⁻η`, `b ∈ B(λ)`, as an `𝒜`-basis of
  `V_𝒜(λ)` ([Lus] Thm. 14.4.11).
* `QuantumGroup.hwIntegralE`, `QuantumGroup.hwIntegralF`: `Eᵢ^{(n)}`, `Fᵢ^{(n)}` on `V_𝒜(λ)`.
* `QuantumGroup.ClassicalLimit`: `k ⊗_𝒜 V_𝒜(λ)`, with `classicalE`, `classicalF`,
  `classicalHwv` and the form `classicalForm`.

## Main results

* `QuantumGroup.classicalForm_comm`: the form is symmetric.
* `QuantumGroup.classicalForm_E_left`: `(Eᵢ^{(n)} x, y) = (x, Fᵢ^{(n)} y)` at `v = 1`.
* `QuantumGroup.classicalForm_hwv`: `(η, η) = 1`.
* `QuantumGroup.classicalForm_nondegenerate`: the form is nondegenerate.

## Proof

Our argument. On `V_𝒜(λ)` the form satisfies `(x, Fᵢ^{(n)} y) = v^e (Eᵢ^{(n)} x, y)` for `x` of a
fixed weight (cf. [Lus] 19.3.2), which gives contravariance at `v = 1`. For nondegeneracy, fix
`ν ∈ ℕ[I]` and let `W_ν ⊆ V₁(λ)` be the span of the `1 ⊗ b⁻η` with `|b| = ν`; the weight spaces
`W_ν` are orthogonal and span `V₁(λ)`, and `dim W_ν = dim L_q(λ)_{λ-ν}`. The vectors
`u_w = 1 ⊗ F_w η` (`w` a word of weight `ν`) lie in `W_ν`, and by the computation of the form on
Frobenius words with `l = 1` (`exists_frobPair_eq_vermaForm`), `(u_w, u_{w'})` is a unit times the
classical Shapovalov pairing `S(w, w')`. Its rank is `dim L(λ)_{λ-ν} = dim L_q(λ)_{λ-ν}`
(`shapovalovRank_qCoeff`, i.e. the classical characters of `L_q(λ)`), so the map
`x ↦ ((u_w, x))_w` is injective on `W_ν`.

## References

* [Lus] G. Lusztig, *Introduction to quantum groups*, Birkhäuser 1993, 14.4.11, 19.1.2, 19.3.2,
  33.1.3.
-/

open LieLean Finset LusztigF Module
open scoped TensorProduct

noncomputable section

namespace LieLean.QuantumGroup

open GrandLoop

local notation "𝕂" => RatFunc ℚ
local notation "𝕧" => (RatFunc.X : RatFunc ℚ)
local notation "𝒜" => LaurentPolynomial ℤ
local notation "hvt" => transcendental_ratFunc_X

local instance : NeZero 𝕧 := ⟨RatFunc.X_ne_zero⟩

variable {I Y : Type*} [Finite I] [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y} (hR : R.IsXRegular) (Λ : Dom R)

/-! ### The `𝒜`-valued form on `V_𝒜(λ)` -/

section Form

/-- The values of `hwIntegralForm`. -/
def hwIntegralFormFun (x y : hwIntegral Λ) : 𝒜 :=
  (isLaurent_formL hR Λ x.2 y.2).choose

lemma integralLaurentEval_hwIntegralFormFun (x y : hwIntegral Λ) :
    integralLaurentEval (hwIntegralFormFun hR Λ x y) =
      formL hvt hR Λ (x : IrreducibleModule R 𝕧 Λ.1) y :=
  (isLaurent_formL hR Λ x.2 y.2).choose_spec

/-- The contravariant form `( , )` of `L_q(λ)` on `V_𝒜(λ)`, with values in `𝒜`. -/
def hwIntegralForm : LinearMap.BilinForm 𝒜 (hwIntegral Λ) :=
  LinearMap.mk₂ 𝒜 (hwIntegralFormFun hR Λ)
    (fun x x' y ↦ integralLaurentEval_injective (by
      simp only [map_add, integralLaurentEval_hwIntegralFormFun, Submodule.coe_add,
        LinearMap.add_apply]))
    (fun c x y ↦ integralLaurentEval_injective (by
      rw [smul_eq_mul, map_mul, integralLaurentEval_hwIntegralFormFun,
        integralLaurentEval_hwIntegralFormFun, Submodule.coe_smul, hw_laurent_smul_eq, map_smul,
        LinearMap.smul_apply, smul_eq_mul]))
    (fun x y y' ↦ integralLaurentEval_injective (by
      simp only [map_add, integralLaurentEval_hwIntegralFormFun, Submodule.coe_add]))
    (fun c x y ↦ integralLaurentEval_injective (by
      rw [smul_eq_mul, map_mul, integralLaurentEval_hwIntegralFormFun,
        integralLaurentEval_hwIntegralFormFun, Submodule.coe_smul, hw_laurent_smul_eq, map_smul,
        smul_eq_mul]))

lemma integralLaurentEval_hwIntegralForm (x y : hwIntegral Λ) :
    integralLaurentEval (hwIntegralForm hR Λ x y) =
      formL hvt hR Λ (x : IrreducibleModule R 𝕧 Λ.1) y :=
  integralLaurentEval_hwIntegralFormFun hR Λ x y

lemma hwIntegralForm_comm (x y : hwIntegral Λ) :
    hwIntegralForm hR Λ x y = hwIntegralForm hR Λ y x :=
  integralLaurentEval_injective (by
    rw [integralLaurentEval_hwIntegralForm, integralLaurentEval_hwIntegralForm,
      IrreducibleModule.form_comm])

end Form

/-! ### The canonical basis of `V_𝒜(λ)` -/

section Basis

lemma evq_mem_hwIntegral (b : canonicalBasisHW D Λ) :
    evq hvt Λ (b : Um D 𝕧) ∈ hwIntegral Λ :=
  ⟨b, negIntegral_of_mem_canonicalBasis (canonicalBasisHW_subset D Λ b.2), rfl⟩

include hR in
lemma linearIndependent_evq_laurent :
    LinearIndependent 𝒜 fun b : canonicalBasisHW D Λ ↦ evq hvt Λ (b : Um D 𝕧) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := linearIndependent_iff'.1 (linearIndependent_evq_canonicalBasisHW Λ hR) s
    (fun j ↦ integralLaurentEval (c j)) (by simpa only [hw_laurent_smul_eq] using hc) i hi
  exact integralLaurentEval_injective (by rw [h, map_zero])

include hR in
lemma span_evq_laurent :
    Submodule.span 𝒜 (Set.range fun b : canonicalBasisHW D Λ ↦ evq hvt Λ (b : Um D 𝕧)) =
      hwIntegral Λ := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun m hm ↦ ?_
  · rintro _ ⟨b, rfl⟩
    exact evq_mem_hwIntegral Λ b
  obtain ⟨x, hx, rfl⟩ := hm
  rw [SetLike.mem_coe, ← span_canonicalBasis_laurent] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    by_cases hx' : x ∈ canonicalBasisHW D Λ
    · exact Submodule.subset_span ⟨⟨x, hx'⟩, rfl⟩
    · rw [evq_eq_zero_of_notMem_canonicalBasisHW Λ hR hx hx']
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [laurent_smul_eq, map_smul, ← hw_laurent_smul_eq]
    exact Submodule.smul_mem _ c hx

/-- **[Lus] Thm. 14.4.11** over `𝒜`: the canonical basis `b⁻η`, `b ∈ B(λ)`, is an `𝒜`-basis of
`V_𝒜(λ)`. -/
def hwIntegralBasis : Module.Basis (canonicalBasisHW D Λ) 𝒜 (hwIntegral Λ) :=
  (Module.Basis.span (linearIndependent_evq_laurent hR Λ)).map
    (LinearEquiv.ofEq _ _ (span_evq_laurent hR Λ))

@[simp] lemma coe_hwIntegralBasis (b : canonicalBasisHW D Λ) :
    (hwIntegralBasis hR Λ b : IrreducibleModule R 𝕧 Λ.1) = evq hvt Λ (b : Um D 𝕧) := by
  simp [hwIntegralBasis, Module.Basis.span_apply]

/-- The coordinates in `hwIntegralBasis` are those in `canonicalBasisHWBasis`. -/
lemma integralLaurentEval_hwIntegralBasis_repr (m : hwIntegral Λ) (b : canonicalBasisHW D Λ) :
    integralLaurentEval ((hwIntegralBasis hR Λ).repr m b) =
      (canonicalBasisHWBasis Λ hR).repr (m : IrreducibleModule R 𝕧 Λ.1) b := by
  classical
  have hm : m ∈ Submodule.span 𝒜 (Set.range (hwIntegralBasis hR Λ)) := by
    rw [Module.Basis.span_eq]; trivial
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨b', rfl⟩ := hm
    rw [coe_hwIntegralBasis, ← canonicalBasisHWBasis_apply Λ hR, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Finsupp.add_apply, map_add, hx, hy, Submodule.coe_add, map_add,
      Finsupp.add_apply]
  | smul c x _ hx =>
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hx, Submodule.coe_smul,
      hw_laurent_smul_eq, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates of a vector of `V_𝒜(λ)` of weight `λ - ν` vanish at the `b` with `|b| ≠ ν`. -/
lemma hwIntegralBasis_repr_eq_zero {ν : I →₀ ℕ} {m : hwIntegral Λ}
    (hm : (m : IrreducibleModule R 𝕧 Λ.1) ∈ hwWt Λ ν) {b : canonicalBasisHW D Λ}
    (hb : hwbWt Λ b ≠ ν) : (hwIntegralBasis hR Λ).repr m b = 0 :=
  integralLaurentEval_injective (by
    rw [integralLaurentEval_hwIntegralBasis_repr, map_zero,
      repr_eq_zero_of_mem_hwWt hR Λ hm b hb])

/-- Canonical basis vectors of different weights are orthogonal. -/
lemma hwIntegralForm_basis_eq_zero {b b' : canonicalBasisHW D Λ} (h : hwbWt Λ b ≠ hwbWt Λ b') :
    hwIntegralForm hR Λ (hwIntegralBasis hR Λ b) (hwIntegralBasis hR Λ b') = 0 :=
  integralLaurentEval_injective (by
    rw [integralLaurentEval_hwIntegralForm, coe_hwIntegralBasis, coe_hwIntegralBasis, map_zero]
    refine (IrreducibleModule.isContravariant_form hR
      (pow_ne_one_of_transcendental' hvt)).eq_zero_of_ne ?_ (evq_mem_hwWt hR Λ b)
      (evq_mem_hwWt hR Λ b') (pow_ne_one_of_transcendental' hvt)
    exact fun e ↦ h (LusztigCartanDatum.RootDatum.rootSum_injective hR (sub_right_injective e)))

end Basis

/-! ### Divided powers on `V_𝒜(λ)` -/

section Operators

/-- `Eᵢ^{(n)}` on `V_𝒜(λ)`. -/
def hwIntegralE (i : I) (n : ℕ) : Module.End 𝒜 (hwIntegral Λ) where
  toFun m := ⟨qDivPow (𝕧 ^ D.d i) n (E R 𝕧 i) • (m : IrreducibleModule R 𝕧 Λ.1),
    dE_smul_mem_hwIntegral hR Λ i n m.2⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul, hw_laurent_smul_eq, RingHom.id_apply]
    exact smul_comm _ _ _)

/-- `Fᵢ^{(n)}` on `V_𝒜(λ)`. -/
def hwIntegralF (i : I) (n : ℕ) : Module.End 𝒜 (hwIntegral Λ) where
  toFun m := ⟨qDivPow (𝕧 ^ D.d i) n (F R 𝕧 i) • (m : IrreducibleModule R 𝕧 Λ.1),
    dF_smul_mem_hwIntegral Λ i n m.2⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (by
    simp only [Submodule.coe_smul, hw_laurent_smul_eq, RingHom.id_apply]
    exact smul_comm _ _ _)

@[simp] lemma coe_hwIntegralE (i : I) (n : ℕ) (m : hwIntegral Λ) :
    (hwIntegralE hR Λ i n m : IrreducibleModule R 𝕧 Λ.1) =
      qDivPow (𝕧 ^ D.d i) n (E R 𝕧 i) • (m : IrreducibleModule R 𝕧 Λ.1) := rfl

@[simp] lemma coe_hwIntegralF (i : I) (n : ℕ) (m : hwIntegral Λ) :
    (hwIntegralF Λ i n m : IrreducibleModule R 𝕧 Λ.1) =
      qDivPow (𝕧 ^ D.d i) n (F R 𝕧 i) • (m : IrreducibleModule R 𝕧 Λ.1) := rfl

/-- `(x, Fᵢ^{(n)} y) = v^e (Eᵢ^{(n)} x, y)` on `V_𝒜(λ)` for `x` of weight `μ`, with `e` depending
only on `μ`, `i` and `n` (cf. [Lus] 19.3.2). -/
lemma exists_hwIntegralForm_F_eq (μ : Y →+ ℤ) (i : I) (n : ℕ) : ∃ e : ℤ,
    ∀ x : hwIntegral Λ, (x : IrreducibleModule R 𝕧 Λ.1) ∈ weightSpace R 𝕧 _ μ →
      ∀ y : hwIntegral Λ, hwIntegralForm hR Λ x (hwIntegralF Λ i n y) =
        LaurentPolynomial.T e * hwIntegralForm hR Λ (hwIntegralE hR Λ i n x) y := by
  obtain ⟨e, he⟩ := exists_rho_dF_smul_eq Λ μ i n
  refine ⟨e, fun x hx y ↦ integralLaurentEval_injective ?_⟩
  rw [map_mul, integralLaurentEval_T, integralLaurentEval_hwIntegralForm,
    integralLaurentEval_hwIntegralForm, coe_hwIntegralF, coe_hwIntegralE,
    IrreducibleModule.form_comm, IrreducibleModule.isContravariant_form hR
      (pow_ne_one_of_transcendental' hvt), he _ hx, map_smul, smul_eq_mul,
    IrreducibleModule.form_comm]

end Operators

/-! ### The classical limit -/

section Classical

variable (k : Type*) [Field k] [Algebra 𝒜 k]

variable (D) in
/-- The classical limit `V₁(λ) = k ⊗_𝒜 V_𝒜(λ)`; it is the specialization at `v = 1` when the image
of `v` in `k` is `1`. -/
abbrev ClassicalLimit (Λ : Dom R) : Type _ := k ⊗[𝒜] hwIntegral Λ

/-- The specialization of the contravariant form to `k ⊗_𝒜 V_𝒜(λ)`. -/
def classicalForm : LinearMap.BilinForm k (ClassicalLimit D k Λ) :=
  (hwIntegralForm hR Λ).baseChange k

/-- `Eᵢ^{(n)}` on `k ⊗_𝒜 V_𝒜(λ)`. -/
def classicalE (i : I) (n : ℕ) : Module.End k (ClassicalLimit D k Λ) :=
  (hwIntegralE hR Λ i n).baseChange k

/-- `Fᵢ^{(n)}` on `k ⊗_𝒜 V_𝒜(λ)`. -/
def classicalF (i : I) (n : ℕ) : Module.End k (ClassicalLimit D k Λ) :=
  (hwIntegralF Λ i n).baseChange k

/-- The highest weight vector `1 ⊗ η` of `k ⊗_𝒜 V_𝒜(λ)`. -/
def classicalHwv : ClassicalLimit D k Λ :=
  (1 : k) ⊗ₜ ⟨IrreducibleModule.hwv R 𝕧 Λ.1, hwv_mem_hwIntegral Λ⟩

lemma classicalForm_tmul (a b : k) (x y : hwIntegral Λ) :
    classicalForm hR Λ k (a ⊗ₜ x) (b ⊗ₜ y) =
      algebraMap 𝒜 k (hwIntegralForm hR Λ x y) * (a * b) := by
  rw [classicalForm, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

@[simp] lemma classicalE_tmul (i : I) (n : ℕ) (a : k) (x : hwIntegral Λ) :
    classicalE hR Λ k i n (a ⊗ₜ x) = a ⊗ₜ hwIntegralE hR Λ i n x := rfl

@[simp] lemma classicalF_tmul (i : I) (n : ℕ) (a : k) (x : hwIntegral Λ) :
    classicalF Λ k i n (a ⊗ₜ x) = a ⊗ₜ hwIntegralF Λ i n x := rfl

/-- **The form on `k ⊗_𝒜 V_𝒜(λ)` is symmetric.** -/
theorem classicalForm_comm (x y : ClassicalLimit D k Λ) :
    classicalForm hR Λ k x y = classicalForm hR Λ k y x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => rw [map_add, map_add, LinearMap.add_apply, hc, hd]
    | tmul b m' => rw [classicalForm_tmul, classicalForm_tmul, hwIntegralForm_comm, mul_comm a b]

/-- `(η, η) = 1`. -/
theorem classicalForm_hwv : classicalForm hR Λ k (classicalHwv Λ k) (classicalHwv Λ k) = 1 := by
  have h : hwIntegralForm hR Λ ⟨IrreducibleModule.hwv R 𝕧 Λ.1, hwv_mem_hwIntegral Λ⟩
      ⟨IrreducibleModule.hwv R 𝕧 Λ.1, hwv_mem_hwIntegral Λ⟩ = 1 :=
    integralLaurentEval_injective (by
      rw [integralLaurentEval_hwIntegralForm, map_one]
      exact IrreducibleModule.form_hwv _ _)
  rw [classicalHwv, classicalForm_tmul, h, map_one, one_mul, one_mul]

variable {k} (h1 : algebraMap 𝒜 k (LaurentPolynomial.T 1) = 1)
include h1

omit [Finite I] [DecidableEq I] in
lemma algebraMap_T_eq_one (e : ℤ) : algebraMap 𝒜 k (LaurentPolynomial.T e) = 1 := by
  induction e using Int.induction_on with
  | zero => rw [LaurentPolynomial.T_zero, map_one]
  | succ n ih => rw [LaurentPolynomial.T_add, map_mul, ih, h1, mul_one]
  | pred n ih =>
    have h := congrArg (algebraMap 𝒜 k) (LaurentPolynomial.T_add (-(n : ℤ) - 1) 1)
    rwa [sub_add_cancel, ih, map_mul, h1, mul_one, eq_comm] at h

/-- `(Eᵢ^{(n)} x, y) = (x, Fᵢ^{(n)} y)` on `V_𝒜(λ)` after specializing `v ↦ 1`. -/
lemma algebraMap_hwIntegralForm_E (i : I) (n : ℕ) (x y : hwIntegral Λ) :
    algebraMap 𝒜 k (hwIntegralForm hR Λ (hwIntegralE hR Λ i n x) y) =
      algebraMap 𝒜 k (hwIntegralForm hR Λ x (hwIntegralF Λ i n y)) := by
  let φ₁ : hwIntegral Λ →ₗ[𝒜] k :=
    Algebra.linearMap 𝒜 k ∘ₗ (hwIntegralForm hR Λ).flip y ∘ₗ hwIntegralE hR Λ i n
  let φ₂ : hwIntegral Λ →ₗ[𝒜] k :=
    Algebra.linearMap 𝒜 k ∘ₗ (hwIntegralForm hR Λ).flip (hwIntegralF Λ i n y)
  have h : φ₁ = φ₂ := (hwIntegralBasis hR Λ).ext fun b ↦ by
    obtain ⟨e, he⟩ := exists_hwIntegralForm_F_eq hR Λ (Λ.1 - R.rootSum (hwbWt Λ b)) i n
    have hb : ((hwIntegralBasis hR Λ b : hwIntegral Λ) : IrreducibleModule R 𝕧 Λ.1) ∈
        weightSpace R 𝕧 _ (Λ.1 - R.rootSum (hwbWt Λ b)) := by
      rw [coe_hwIntegralBasis]; exact evq_mem_hwWt hR Λ b
    change algebraMap 𝒜 k (hwIntegralForm hR Λ (hwIntegralE hR Λ i n _) y) =
      algebraMap 𝒜 k (hwIntegralForm hR Λ _ (hwIntegralF Λ i n y))
    rw [he _ hb y, map_mul, algebraMap_T_eq_one h1, one_mul]
  exact LinearMap.congr_fun h x

/-- **Contravariance at `v = 1`**: `(Eᵢ^{(n)} x, y) = (x, Fᵢ^{(n)} y)` on `k ⊗_𝒜 V_𝒜(λ)`. -/
theorem classicalForm_E_left (i : I) (n : ℕ) (x y : ClassicalLimit D k Λ) :
    classicalForm hR Λ k (classicalE hR Λ k i n x) y =
      classicalForm hR Λ k x (classicalF Λ k i n y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
    | tmul b m' =>
      rw [classicalE_tmul, classicalF_tmul, classicalForm_tmul, classicalForm_tmul,
        algebraMap_hwIntegralForm_E hR Λ h1]

/-- `(Fᵢ^{(n)} x, y) = (x, Eᵢ^{(n)} y)` on `k ⊗_𝒜 V_𝒜(λ)`. -/
theorem classicalForm_F_left (i : I) (n : ℕ) (x y : ClassicalLimit D k Λ) :
    classicalForm hR Λ k (classicalF Λ k i n x) y =
      classicalForm hR Λ k x (classicalE hR Λ k i n y) := by
  rw [classicalForm_comm, ← classicalForm_E_left hR Λ h1, classicalForm_comm]

end Classical

/-! ### Nondegeneracy -/

section Nondegenerate

omit [Finite I] [DecidableEq I] in
lemma frobOrder_one (i : I) : D.frobOrder 1 i = 1 := by
  simp [LusztigCartanDatum.frobOrder]

omit [Finite I] [DecidableEq I] in
lemma frobRootSum_one (μ : I →₀ ℕ) : frobRootSum D R 1 μ = R.rootSum μ := by
  simp only [frobRootSum, frobOrder_one, mul_one, LusztigCartanDatum.RootDatum.rootSum]

lemma gaussBinom_one_one {k : Type*} [Field k] (a : ℤ) : gaussBinom (1 : kˣ) a 1 = a := by
  have h := gaussBinom_mul_mul (R := k) (v := 1) (l := 1) (by simp)
    (fun t h0 ht ↦ absurd ht (by omega)) one_pos a 1
  simpa [Ring.choose_one_right] using h

variable {k : Type*} [Field k] [Algebra 𝒜 k] (h1 : algebraMap 𝒜 k (LaurentPolynomial.T 1) = 1)

include h1 in
omit [Finite I] [DecidableEq I] in
/-- At `v = 1` the coefficients `frobCoeff` with `l = 1` are the classical ones
`⟨i, λ⟩ - ⟨μ, αᵢ^∨⟩`. -/
lemma algebraMap_frobCoeff_one (i : I) (μ : I →₀ ℕ) :
    algebraMap 𝒜 k (frobCoeff Λ 1 i μ) =
      classicalCoeff k D (fun i ↦ (Λ.1 (R.coroot i)).toNat) i μ := by
  have hu : Units.map (algebraMap 𝒜 k).toMonoidHom (laurentTUnit (D.d i)) = 1 :=
    Units.ext (by rw [Units.coe_map, Units.val_one]; exact algebraMap_T_eq_one h1 _)
  rw [frobCoeff, frobOrder_one, map_gaussBinom, hu, gaussBinom_one_one, frobRootSum_one,
    AddMonoidHom.sub_apply, rootSum_coroot, classicalCoeff, Int.toNat_of_nonneg (Λ.2 i)]

/-- The vector `F_w η` of `V_𝒜(λ)` of a word `w`. -/
def hwWordVec (w : List I) : hwIntegral Λ :=
  ⟨frobVec Λ 1 (FreeAlgebra.wordBasis 𝒜 I w), frobVec_mem Λ 1 _⟩

lemma hwWordVec_mem_hwWt (w : List I) :
    (hwWordVec Λ w : IrreducibleModule R 𝕧 Λ.1) ∈ hwWt Λ (wordWeight w) := by
  have := frobVec_mem_weightSpace Λ 1 (FreeAlgebra.wordBasis_mem_wordSpan (R := 𝒜) w)
  rwa [frobRootSum_one] at this

variable [CharZero k]

include h1 in
/-- On the vectors `u_w = 1 ⊗ F_w η` the form is a unit times the classical Shapovalov pairing:
`(u_w, u_{w'}) = κ_w S(w, w')` for the words `w'` of a fixed weight `ν`. -/
lemma exists_classicalForm_wordVec (w : List I) (ν : I →₀ ℕ) : ∃ κ : k, IsUnit κ ∧
    ∀ u : List I, wordWeight u = ν →
      classicalForm hR Λ k (1 ⊗ₜ hwWordVec Λ w) (1 ⊗ₜ hwWordVec Λ u) =
        κ * vermaForm (classicalCoeff k D fun i ↦ (Λ.1 (R.coroot i)).toNat) w
          (FreeAlgebra.wordBasis k I u) := by
  have hl : algebraMap 𝒜 k (LaurentPolynomial.T 1) ^ (2 * 1) = 1 := by rw [h1, one_pow]
  obtain ⟨κ, hκ, h⟩ := exists_frobPair_eq_vermaForm hR Λ (k := k) Nat.one_pos hl
    (fun t h0 ht ↦ absurd ht (by omega))
    (fun i j _ hj ↦ absurd hj (by rw [frobOrder_one]; omega))
    (fun i hi ↦ absurd hi (by rw [frobOrder_one]; omega)) w ν
  refine ⟨κ, hκ, fun u hu ↦ ?_⟩
  have e : hwIntegralForm hR Λ (hwWordVec Λ w) (hwWordVec Λ u) =
      frobPair hR Λ (frobGen D 1 (FreeAlgebra.wordBasis 𝒜 I w))
        (frobGen D 1 (FreeAlgebra.wordBasis 𝒜 I u)) :=
    integralLaurentEval_injective (by
      rw [integralLaurentEval_hwIntegralForm, integralLaurentEval_frobPair_frobGen]; rfl)
  have hc : (fun i ↦ ⇑(algebraMap 𝒜 k) ∘ frobCoeff Λ 1 i) =
      classicalCoeff k D fun i ↦ (Λ.1 (R.coroot i)).toNat := by
    funext i μ; exact algebraMap_frobCoeff_one Λ h1 i μ
  rw [classicalForm_tmul, mul_one, mul_one, e,
    h _ (hu ▸ FreeAlgebra.wordBasis_mem_wordSpan u), map_vermaForm,
    FreeAlgebra.mapCoeffs_wordBasis, hc]

include hR in
lemma finite_hwbWt (ν : I →₀ ℕ) : {b : canonicalBasisHW D Λ | hwbWt Λ b = ν}.Finite := by
  have : FiniteDimensional 𝕂 (hwWt Λ ν) := by
    change FiniteDimensional 𝕂 (weightSpace R 𝕧 (IrreducibleModule R 𝕧 Λ.1) (Λ.1 - R.rootSum ν))
    rw [VermaModule.weightSpace_quotient_eq_map hvn_ratFunc hR]
    infer_instance
  have hli : LinearIndependent 𝕂 fun b : {b : canonicalBasisHW D Λ | hwbWt Λ b = ν} ↦
      (⟨evq hvt Λ ((b : canonicalBasisHW D Λ) : Um D 𝕧),
        (congrArg (hwWt Λ) (show hwbWt Λ b.1 = ν from b.2)) ▸
          evq_mem_hwWt hR Λ b.1⟩ : hwWt Λ ν) := by
    refine LinearIndependent.of_comp (hwWt Λ ν).subtype ?_
    exact (linearIndependent_evq_canonicalBasisHW Λ hR).comp _ Subtype.val_injective
  exact Set.finite_coe_iff.1 hli.finite_of_isNoetherian

variable (k) in
/-- The weight space `W_ν` of `k ⊗_𝒜 V_𝒜(λ)`: the span of the `1 ⊗ b⁻η` with `|b| = ν`. -/
def classicalWt (ν : I →₀ ℕ) : Submodule k (ClassicalLimit D k Λ) :=
  Submodule.span k ((hwIntegralBasis hR Λ).baseChange k '' {b | hwbWt Λ b = ν})

lemma hwWt_eq_span (ν : I →₀ ℕ) :
    hwWt Λ ν = Submodule.span 𝕂 (canonicalBasisHWBasis Λ hR '' {b | hwbWt Λ b = ν}) := by
  refine le_antisymm (fun m hm ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [Module.Basis.mem_span_image]
    intro b hb
    by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (repr_eq_zero_of_mem_hwWt hR Λ hm b h)
  · rintro _ ⟨b, hb, rfl⟩
    rw [canonicalBasisHWBasis_apply]
    exact (show hwbWt Λ b = ν from hb) ▸ evq_mem_hwWt hR Λ b

omit [CharZero k] in
/-- `dim W_ν = dim L_q(λ)_{λ-ν}`. -/
lemma finrank_classicalWt (ν : I →₀ ℕ) :
    finrank k (classicalWt hR Λ k ν) = finrank 𝕂 (hwWt Λ ν) := by
  set S := {b : canonicalBasisHW D Λ | hwbWt Λ b = ν}
  have : Finite S := (finite_hwbWt hR Λ ν).to_subtype
  let := Fintype.ofFinite S
  rw [classicalWt, hwWt_eq_span hR Λ, Set.image_eq_range, Set.image_eq_range]
  exact (finrank_span_eq_card (b := fun x : S ↦ (hwIntegralBasis hR Λ).baseChange k x)
    (((hwIntegralBasis hR Λ).baseChange k).linearIndependent.comp _
      Subtype.val_injective)).trans
    (finrank_span_eq_card (b := fun x : S ↦ canonicalBasisHWBasis Λ hR x)
      ((canonicalBasisHWBasis Λ hR).linearIndependent.comp _ Subtype.val_injective)).symm

omit [CharZero k] in
lemma finiteDimensional_classicalWt (ν : I →₀ ℕ) :
    FiniteDimensional k (classicalWt hR Λ k ν) :=
  FiniteDimensional.span_of_finite k ((finite_hwbWt hR Λ ν).image _)

omit [CharZero k] in
/-- `1 ⊗ F_w η ∈ W_ν` for a word `w` of weight `ν`. -/
lemma wordVec_mem_classicalWt {ν : I →₀ ℕ} (w : Words ν) :
    (1 : k) ⊗ₜ hwWordVec Λ w.1 ∈ classicalWt hR Λ k ν := by
  rw [classicalWt, Module.Basis.mem_span_image]
  intro b hb
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Module.Basis.baseChange_repr_tmul] at hb
  by_contra h
  have hm := hwWordVec_mem_hwWt Λ w.1
  rw [w.2] at hm
  exact hb (by rw [hwIntegralBasis_repr_eq_zero hR Λ hm h, zero_smul])


omit [CharZero k] in
/-- Weight vectors of `V_𝒜(λ)` of different weights are orthogonal in `k ⊗_𝒜 V_𝒜(λ)`. -/
theorem classicalForm_tmul_eq_zero_of_ne {μ μ' : I →₀ ℕ} (h : μ ≠ μ') {x y : hwIntegral Λ}
    (hx : (x : IrreducibleModule R 𝕧 Λ.1) ∈ hwWt Λ μ)
    (hy : (y : IrreducibleModule R 𝕧 Λ.1) ∈ hwWt Λ μ') (a b : k) :
    classicalForm hR Λ k (a ⊗ₜ x) (b ⊗ₜ y) = 0 := by
  have h0 : hwIntegralForm hR Λ x y = 0 := integralLaurentEval_injective (by
    rw [integralLaurentEval_hwIntegralForm, map_zero]
    refine (IrreducibleModule.isContravariant_form hR
      (pow_ne_one_of_transcendental' hvt)).eq_zero_of_ne ?_ hx hy
      (pow_ne_one_of_transcendental' hvt)
    exact fun e ↦ h (LusztigCartanDatum.RootDatum.rootSum_injective hR (sub_right_injective e)))
  rw [classicalForm_tmul, h0, map_zero, zero_mul]

omit [CharZero k] in
/-- `W_ν` is spanned by the `1 ⊗ m` with `m ∈ V_𝒜(λ)` of weight `λ - ν`. -/
theorem classicalWt_eq_span (ν : I →₀ ℕ) :
    classicalWt hR Λ k ν = Submodule.span k
      {z | ∃ m : hwIntegral Λ, (m : IrreducibleModule R 𝕧 Λ.1) ∈ hwWt Λ ν ∧ z = 1 ⊗ₜ m} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨hwIntegralBasis hR Λ b, ?_, by rw [Module.Basis.baseChange_apply]⟩
    rw [coe_hwIntegralBasis]
    exact (show hwbWt Λ b = ν from hb) ▸ evq_mem_hwWt hR Λ b
  · rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, classicalWt, Module.Basis.mem_span_image]
    intro b hb
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Module.Basis.baseChange_repr_tmul] at hb
    by_contra h
    exact hb (by rw [hwIntegralBasis_repr_eq_zero hR Λ hm h, zero_smul])

omit [CharZero k] in
/-- The weight spaces `W_ν` are orthogonal. -/
theorem classicalForm_eq_zero_of_mem_classicalWt {ν ν' : I →₀ ℕ} (h : ν ≠ ν')
    {x y : ClassicalLimit D k Λ} (hx : x ∈ classicalWt hR Λ k ν)
    (hy : y ∈ classicalWt hR Λ k ν') : classicalForm hR Λ k x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b', hb', rfl⟩ := hy
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, classicalForm_tmul,
        hwIntegralForm_basis_eq_zero hR Λ (fun e ↦ h (hb.symm.trans (e.trans hb'))), map_zero,
        zero_mul]
    | zero => rw [map_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

variable (k) in
/-- The pairing `x ↦ ((1 ⊗ F_w η, x))_w` with the words `w` of weight `ν`. -/
def classicalPairing (ν : I →₀ ℕ) : ClassicalLimit D k Λ →ₗ[k] (Words ν → k) :=
  LinearMap.pi fun w ↦ classicalForm hR Λ k (1 ⊗ₜ hwWordVec Λ w.1)

include h1 in
/-- The pairing with the vectors `1 ⊗ F_w η` is injective on `W_ν`. -/
theorem eq_zero_of_classicalPairing_eq_zero (ν : I →₀ ℕ) {x : ClassicalLimit D k Λ}
    (hx : x ∈ classicalWt hR Λ k ν) (hΨx : classicalPairing hR Λ k ν x = 0) : x = 0 := by
  have := finiteDimensional_classicalWt hR Λ (k := k) ν
  choose κ hκ hκ' using fun w : Words ν ↦ exists_classicalForm_wordVec hR Λ h1 w.1 ν
  let Dκ : (Words ν → k) ≃ₗ[k] (Words ν → k) :=
    LinearEquiv.piCongrRight fun w ↦ LinearEquiv.smulOfUnit (hκ w).unit
  have hΨ : ∀ u : Words ν, classicalPairing hR Λ k ν (1 ⊗ₜ hwWordVec Λ u.1) =
      Dκ (shapovalovMap (classicalCoeff k D fun i ↦ (Λ.1 (R.coroot i)).toNat) ν
        (FreeAlgebra.wordBasis k I u.1)) := by
    intro u
    funext w
    rw [show classicalPairing hR Λ k ν (1 ⊗ₜ hwWordVec Λ u.1) w =
      classicalForm hR Λ k (1 ⊗ₜ hwWordVec Λ w.1) (1 ⊗ₜ hwWordVec Λ u.1) from rfl,
      hκ' w u.1 u.2]
    rfl
  have hrank : shapovalovRank (classicalCoeff k D fun i ↦ (Λ.1 (R.coroot i)).toNat) ν ≤
      finrank k ((classicalWt hR Λ k ν).map (classicalPairing hR Λ k ν)) := by
    rw [shapovalovRank, range_shapovalovMap]
    refine (LinearEquiv.finrank_map_eq Dκ _).symm.trans_le (Submodule.finrank_mono ?_)
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, wordVec_mem_classicalWt hR Λ u, hΨ u⟩
  have hdim : finrank k (classicalWt hR Λ k ν) =
      shapovalovRank (classicalCoeff k D fun i ↦ (Λ.1 (R.coroot i)).toNat) ν := by
    rw [finrank_classicalWt, VermaModule.finrank_weightSpace_irreducibleModule hvn_ratFunc hR,
      VermaModule.shapovalovRank_qCoeff hvt hR Λ.2,
      LusztigF.shapovalovRank_classicalCoeff (K := k) D]
  -- rank-nullity through the coordinates `kˢ → W_ν`, `S = {b | |b| = ν}`
  have : Finite {b : canonicalBasisHW D Λ | hwbWt Λ b = ν} := (finite_hwbWt hR Λ ν).to_subtype
  let := Fintype.ofFinite {b : canonicalBasisHW D Λ | hwbWt Λ b = ν}
  let g : {b : canonicalBasisHW D Λ | hwbWt Λ b = ν} → ClassicalLimit D k Λ :=
    fun b ↦ (hwIntegralBasis hR Λ).baseChange k b
  have hW : classicalWt hR Λ k ν = Submodule.span k (Set.range g) := by
    rw [classicalWt, Set.image_eq_range]
  let f := classicalPairing hR Λ k ν ∘ₗ Fintype.linearCombination k g
  have hrange : LinearMap.range f =
      (classicalWt hR Λ k ν).map (classicalPairing hR Λ k ν) := by
    rw [LinearMap.range_comp, Fintype.range_linearCombination, hW]
  have hcard : finrank k ({b : canonicalBasisHW D Λ | hwbWt Λ b = ν} → k) =
      finrank k (classicalWt hR Λ k ν) := by
    rw [Module.finrank_fintype_fun_eq_card, hW, finrank_span_eq_card (b := g)
      (((hwIntegralBasis hR Λ).baseChange k).linearIndependent.comp _ Subtype.val_injective)]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at h
  have hle := Submodule.finrank_map_le (classicalPairing hR Λ k ν) (classicalWt hR Λ k ν)
  have hker : LinearMap.ker f = ⊥ :=
    Submodule.finrank_eq_zero.1 (show finrank k (LinearMap.ker f) = 0 by omega)
  rw [hW] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx
  have hc : c ∈ LinearMap.ker f := LinearMap.mem_ker.2 (by
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply]; exact hΨx)
  rw [hker, Submodule.mem_bot] at hc
  simp [hc]

include h1 in
/-- **The form is nondegenerate on each weight space `W_ν`.** -/
theorem eq_zero_of_mem_classicalWt_of_classicalForm_eq_zero (ν : I →₀ ℕ)
    {x : ClassicalLimit D k Λ} (hx : x ∈ classicalWt hR Λ k ν)
    (h : ∀ y ∈ classicalWt hR Λ k ν, classicalForm hR Λ k x y = 0) : x = 0 :=
  eq_zero_of_classicalPairing_eq_zero hR Λ h1 ν hx (funext fun w ↦ by
    change classicalForm hR Λ k _ x = 0
    rw [classicalForm_comm]
    exact h _ (wordVec_mem_classicalWt hR Λ w))

include h1 in
/-- **The contravariant form of `k ⊗_𝒜 V_𝒜(λ)` is nondegenerate**, for `k` of characteristic
zero with `v ↦ 1`: the specialization at `v = 1` of the form of [Lus] 19.1.2 on `V_𝒜(λ)`. -/
theorem classicalForm_nondegenerate : (classicalForm hR Λ k).Nondegenerate := by
  classical
  have hsep : ∀ x, (∀ y, classicalForm hR Λ k x y = 0) → x = 0 := by
    intro x hx
    set 𝔅 := (hwIntegralBasis hR Λ).baseChange k
    refine 𝔅.repr.injective (Finsupp.ext fun b ↦ ?_)
    rw [map_zero, Finsupp.zero_apply]
    let P : ClassicalLimit D k Λ →ₗ[k] ClassicalLimit D k Λ :=
      𝔅.constr k fun b' ↦ if hwbWt Λ b' = hwbWt Λ b then 𝔅 b' else 0
    have hP : P x ∈ classicalWt hR Λ k (hwbWt Λ b) := by
      have : P x ∈ LinearMap.range P := ⟨x, rfl⟩
      rw [Module.Basis.constr_range] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨b', rfl⟩
      dsimp only
      split_ifs with h
      · exact Submodule.subset_span ⟨b', h, rfl⟩
      · exact zero_mem _
    have hrepr : 𝔅.repr (P x) b = 𝔅.repr x b := by
      have : 𝔅.coord b ∘ₗ P = 𝔅.coord b := 𝔅.ext fun b' ↦ by
        rw [LinearMap.comp_apply, Module.Basis.constr_basis]
        split_ifs with h
        · rfl
        · rw [map_zero, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
            eq_comm, ite_eq_right_iff]
          rintro rfl
          exact (h rfl).elim
      exact LinearMap.congr_fun this x
    have horth : ∀ y ∈ classicalWt hR Λ k (hwbWt Λ b),
        classicalForm hR Λ k (P x) y = classicalForm hR Λ k x y := by
      intro y hy
      have : LinearMap.flip (classicalForm hR Λ k) y ∘ₗ P =
          LinearMap.flip (classicalForm hR Λ k) y := 𝔅.ext fun b' ↦ by
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.flip_apply,
          LinearMap.flip_apply]
        split_ifs with h
        · rfl
        · rw [map_zero, LinearMap.zero_apply]
          exact (classicalForm_eq_zero_of_mem_classicalWt hR Λ h
            (Submodule.subset_span ⟨b', rfl, rfl⟩) hy).symm
      exact LinearMap.congr_fun this x
    have h0 : P x = 0 := eq_zero_of_classicalPairing_eq_zero hR Λ h1 _ hP (funext fun w ↦ by
      change classicalForm hR Λ k _ (P x) = 0
      rw [classicalForm_comm, horth _ (wordVec_mem_classicalWt hR Λ w), hx])
    rw [← hrepr, h0, map_zero, Finsupp.zero_apply]
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by rw [classicalForm_comm]; exact hy x⟩

end Nondegenerate

end LieLean.QuantumGroup
