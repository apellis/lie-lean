/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import LieLean.Algebra.Lie.Sl2

/-!
# The raising operator of an `𝔰𝔩₂`-triple on weight spaces

Let `(h, e, f)` be an `𝔰𝔩₂`-triple acting on a finite-dimensional module `M` over a field of
characteristic zero, and write `M_u = ker (h - u)` for `u ∈ ℤ`. On the irreducible module `V_n`,
`e` maps the weight-`(u - 2)` line isomorphically onto the weight-`u` line for `-n < u ≤ n`
([Hum] §7.2). We deduce, without decomposing `M` into irreducibles:

* `eᵏ` maps `M_{u - 2k}` onto `M_u` when `k ≤ u`;
* `eᵏ` is injective on `M_w` when `w + k ≤ 0`;
* `dim M_{-n} = dim M_n`, and `eⁿ : M_{-n} → M_n` is bijective.

So the ranks of all powers of `e`, hence its Jordan type, are determined by the weight
multiplicities: `eᵏ : M_{u-2k} → M_u` is onto for `u ≥ k` and one-to-one for `u ≤ k`.

## Main results

* `IsSl2Triple.pow_toEnd_e_pow_toEnd_f_of_primitive`: `eᵏ f^{j+k} v = c fʲ v` for a primitive
  vector `v`, with `c = ∏_{i<k} (j + i + 1)(m - j - i)`.
* `IsSl2Triple.exists_pow_toEnd_e_eq`: `eᵏ` maps `M_{u-2k}` onto `M_u` for `k ≤ u`.
* `IsSl2Triple.finrank_eigenspace_neg`: `dim M_{-n} = dim M_n`.
* `IsSl2Triple.eq_zero_of_pow_toEnd_e_eq_zero`: `eᵏ` is injective on `M_w` for `w + k ≤ 0`.

## References

* [Hum] J. E. Humphreys, *Introduction to Lie algebras and representation theory*, GTM 9, §7.2.
-/

open LieModule Module

namespace IsSl2Triple

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
  [Module K M] [LieRingModule L M] [LieModule K L M] {h e f : L} (t : IsSl2Triple h e f)
include t

/-- `e fʲ⁺¹ v = (j + 1)(m - j) fʲ v` for `v` with `e v = 0` and `h v = m v`. -/
lemma lie_e_pow_succ_toEnd_f_of_primitive {m : K} {v : M} (hve : ⁅e, v⁆ = 0)
    (hvh : ⁅h, v⁆ = m • v) (j : ℕ) :
    ⁅e, (toEnd K L M f ^ (j + 1)) v⁆ = (((j : K) + 1) * (m - j)) • (toEnd K L M f ^ j) v := by
  rw [t.lie_e_pow_succ_toEnd_f, hve, map_zero, zero_add, hvh, ← sub_smul, map_smul, smul_smul]

/-- `eᵏ f^{j+k} v = (∏_{i<k} (j + i + 1)(m - j - i)) fʲ v` for `v` with `e v = 0` and
`h v = m v`. -/
lemma pow_toEnd_e_pow_toEnd_f_of_primitive {m : K} {v : M} (hve : ⁅e, v⁆ = 0)
    (hvh : ⁅h, v⁆ = m • v) (j k : ℕ) :
    (toEnd K L M e ^ k) ((toEnd K L M f ^ (j + k)) v) =
      (∏ i ∈ Finset.range k, (((j + i : ℕ) : K) + 1) * (m - (j + i : ℕ))) •
        (toEnd K L M f ^ j) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, show j + (k + 1) = (j + k) + 1 by omega,
      toEnd_apply_apply, t.lie_e_pow_succ_toEnd_f_of_primitive hve hvh, map_smul, ih, smul_smul,
      Finset.prod_range_succ, mul_comm]

/-- `h eʲ w = (c + 2j) eʲ w` if `h w = c w`. -/
lemma lie_h_pow_toEnd_e_of_eq {c : K} {w : M} (hw : ⁅h, w⁆ = c • w) (j : ℕ) :
    ⁅h, (toEnd K L M e ^ j) w⁆ = (c + 2 * j) • (toEnd K L M e ^ j) w := by
  have hw' : ⁅-h, w⁆ = (-c) • w := by rw [neg_lie, hw, neg_smul]
  have key := t.symm.lie_h_pow_toEnd_f_of_eq hw' j
  rw [neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at key
  rw [key]
  congr 1
  ring

variable [CharZero K] [FiniteDimensional K M]

/-- `eᵏ` maps the weight space `M_{u - 2k}` onto `M_u` when `k ≤ u` ([Hum] §7.2, for each
irreducible summand).

Proof: `M` is spanned by vectors `fʲ v` with `v` primitive of weight `m ∈ ℕ`
(`iSup_primitiveSpan_eq_top`). Those of weight `m - 2j = u` are `eᵏ` of a multiple of
`f^{j+k} v` (`pow_toEnd_e_pow_toEnd_f_of_primitive`; the coefficient is non-zero since
`m - j - i ≥ u - i > 0` for `i < k`), and the others have weight `≠ u`; independence of the
weight spaces gives the claim. -/
theorem exists_pow_toEnd_e_eq {u : ℤ} {k : ℕ} (hk : (k : ℤ) ≤ u) {y : M}
    (hy : ⁅h, y⁆ = (u : K) • y) :
    ∃ x : M, ⁅h, x⁆ = ((u : K) - 2 * k) • x ∧ (toEnd K L M e ^ k) x = y := by
  have memE : ∀ {c : K} {x : M}, x ∈ (toEnd K L M h).eigenspace c ↔ ⁅h, x⁆ = c • x := by
    intro c x
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply]
  set W := ((toEnd K L M h).eigenspace ((u : K) - 2 * k)).map (toEnd K L M e ^ k) with hW
  set Q := ⨆ (c : K) (_ : c ≠ (u : K)), (toEnd K L M h).eigenspace c with hQ
  have hWE : W ≤ (toEnd K L M h).eigenspace (u : K) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [memE, t.lie_h_pow_toEnd_e_of_eq (memE.mp hx)]
    congr 1
    ring
  have hcover : ⊤ ≤ W ⊔ Q := by
    rw [← t.iSup_primitiveSpan_eq_top]
    refine iSup_le fun m ↦ iSup_le fun j ↦ Submodule.map_le_iff_le_comap.mpr ?_
    rintro v ⟨hve, hvh⟩
    have hve' : ⁅e, v⁆ = 0 := by rw [← toEnd_apply_apply (R := K)]; exact hve
    have hvh' : ⁅h, v⁆ = (m : K) • v := memE.mp hvh
    have hz := t.lie_h_pow_toEnd_f_of_eq hvh' j
    change (toEnd K L M f ^ j) v ∈ W ⊔ Q
    by_cases hmj : (m : ℤ) - 2 * j = u
    · have hmjK : (m : K) - 2 * j = u := by exact_mod_cast hmj
      refine Submodule.mem_sup_left (Submodule.mem_map.mpr ?_)
      set c : K := ∏ i ∈ Finset.range k, (((j + i : ℕ) : K) + 1) * ((m : K) - (j + i : ℕ))
      have hc : c ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ mul_ne_zero ?_ ?_
        · exact_mod_cast Nat.succ_ne_zero (j + i)
        · rw [Finset.mem_range] at hi
          have : ((m : ℤ) - ((j + i : ℕ) : ℤ)) ≠ 0 := by push_cast; omega
          exact_mod_cast this
      refine ⟨c⁻¹ • (toEnd K L M f ^ (j + k)) v, ?_, ?_⟩
      · rw [memE, lie_smul, t.lie_h_pow_toEnd_f_of_eq hvh', smul_comm]
        congr 1
        push_cast
        linear_combination hmjK
      · rw [map_smul, t.pow_toEnd_e_pow_toEnd_f_of_primitive hve' hvh', smul_smul,
          inv_mul_cancel₀ hc, one_smul]
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ((m : K) - 2 * j)
        (Submodule.mem_iSup_of_mem (fun heq ↦ hmj ?_) (memE.mpr hz)))
      exact_mod_cast heq
  obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp (hcover (Submodule.mem_top (x := y)))
  have hqE : q ∈ (toEnd K L M h).eigenspace (u : K) := by
    have : q = (w + q) - w := by abel
    rw [this]
    exact sub_mem (memE.mpr hy) (hWE hw)
  have hq0 : q = 0 := Submodule.disjoint_def.mp
    ((Module.End.eigenspaces_iSupIndep (toEnd K L M h)) (u : K)) q hqE hq
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨x, memE.mp hx, by rw [hq0, add_zero]⟩

/-- `fᵏ` maps the weight space `M_{u + 2k}` onto `M_u` when `u + k ≤ 0`: the statement
`exists_pow_toEnd_e_eq` for the triple `(-h, f, e)`. -/
theorem exists_pow_toEnd_f_eq {u : ℤ} {k : ℕ} (hk : u + k ≤ 0) {y : M}
    (hy : ⁅h, y⁆ = (u : K) • y) :
    ∃ x : M, ⁅h, x⁆ = ((u : K) + 2 * k) • x ∧ (toEnd K L M f ^ k) x = y := by
  have hy' : ⁅-h, y⁆ = ((-u : ℤ) : K) • y := by rw [neg_lie, hy, Int.cast_neg, neg_smul]
  obtain ⟨x, hx, hxy⟩ := t.symm.exists_pow_toEnd_e_eq (u := -u) (k := k) (by omega) hy'
  refine ⟨x, ?_, hxy⟩
  rw [neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at hx
  rw [hx]
  congr 1
  push_cast
  ring

/-- The weight spaces `M_{-n}` and `M_n` have the same dimension ([Hum] §7.2). -/
theorem finrank_eigenspace_neg (n : ℕ) :
    finrank K ((toEnd K L M h).eigenspace (-(n : K))) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  have memE : ∀ {c : K} {x : M}, x ∈ (toEnd K L M h).eigenspace c ↔ ⁅h, x⁆ = c • x := by
    intro c x
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply]
  have hE : ∀ x ∈ (toEnd K L M h).eigenspace (-(n : K)),
      (toEnd K L M e ^ n) x ∈ (toEnd K L M h).eigenspace (n : K) := fun x hx ↦ by
    rw [memE, t.lie_h_pow_toEnd_e_of_eq (memE.mp hx)]
    congr 1
    ring
  have hF : ∀ x ∈ (toEnd K L M h).eigenspace (n : K),
      (toEnd K L M f ^ n) x ∈ (toEnd K L M h).eigenspace (-(n : K)) := fun x hx ↦ by
    rw [memE, t.lie_h_pow_toEnd_f_of_eq (memE.mp hx)]
    congr 1
    ring
  have hEs : Function.Surjective ((toEnd K L M e ^ n).restrict hE) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := t.exists_pow_toEnd_e_eq (K := K) (M := M) (u := n) (k := n) le_rfl
      (by exact_mod_cast memE.mp hy)
    exact ⟨⟨x, memE.mpr (by rw [hx]; push_cast; congr 1; ring)⟩, rfl⟩
  have hFs : Function.Surjective ((toEnd K L M f ^ n).restrict hF) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := t.exists_pow_toEnd_f_eq (K := K) (M := M) (u := -n) (k := n) (by omega)
      (by rw [memE.mp hy]; push_cast; rfl)
    exact ⟨⟨x, memE.mpr (by rw [hx]; push_cast; congr 1; ring)⟩, rfl⟩
  have h1 := LinearMap.finrank_range_le ((toEnd K L M e ^ n).restrict hE)
  have h2 := LinearMap.finrank_range_le ((toEnd K L M f ^ n).restrict hF)
  rw [LinearMap.range_eq_top.mpr hEs, finrank_top] at h1
  rw [LinearMap.range_eq_top.mpr hFs, finrank_top] at h2
  omega

/-- `eᵏ` is injective on the weight space `M_w` when `w + k ≤ 0` ([Hum] §7.2, for each
irreducible summand).

Proof: with `n = -w ≥ k`, `eⁿ : M_{-n} → M_n` is onto (`exists_pow_toEnd_e_eq`) between spaces
of the same dimension (`finrank_eigenspace_neg`), hence injective, and `eⁿ = e^{n-k} eᵏ`. -/
theorem eq_zero_of_pow_toEnd_e_eq_zero {w : ℤ} {k : ℕ} (hk : w + k ≤ 0) {x : M}
    (hx : ⁅h, x⁆ = (w : K) • x) (h0 : (toEnd K L M e ^ k) x = 0) : x = 0 := by
  have memE : ∀ {c : K} {x : M}, x ∈ (toEnd K L M h).eigenspace c ↔ ⁅h, x⁆ = c • x := by
    intro c x
    rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = -n := ⟨(-w).toNat, by omega⟩
  have hkn : k ≤ n := by omega
  have hE : ∀ x ∈ (toEnd K L M h).eigenspace (-(n : K)),
      (toEnd K L M e ^ n) x ∈ (toEnd K L M h).eigenspace (n : K) := fun x hx ↦ by
    rw [memE, t.lie_h_pow_toEnd_e_of_eq (memE.mp hx)]
    congr 1
    ring
  have hEs : Function.Surjective ((toEnd K L M e ^ n).restrict hE) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := t.exists_pow_toEnd_e_eq (K := K) (M := M) (u := n) (k := n) le_rfl
      (by exact_mod_cast memE.mp hy)
    exact ⟨⟨x, memE.mpr (by rw [hx]; push_cast; congr 1; ring)⟩, rfl⟩
  have hEi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (t.finrank_eigenspace_neg n)).mpr hEs
  have hxE : x ∈ (toEnd K L M h).eigenspace (-(n : K)) := memE.mpr (by rw [hx]; push_cast; rfl)
  have hn0 : (toEnd K L M e ^ n) x = 0 := by
    rw [show n = (n - k) + k by omega, pow_add, Module.End.mul_apply, h0, map_zero]
  have := @hEi ⟨x, hxE⟩ 0 (Subtype.ext (by simpa [LinearMap.restrict_apply] using hn0))
  simpa using congrArg Subtype.val this

end IsSl2Triple
