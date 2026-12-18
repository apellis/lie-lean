/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import LieLean.Algebra.Lie.Sl2Raising

/-!
# Perturbations of the raising operator of an `𝔰𝔩₂`-triple

Let `(h, e, f)` be an `𝔰𝔩₂`-triple acting on a finite-dimensional module `V` over a field of
characteristic zero, and let `a` be an endomorphism of `V` commuting with the action. Grade
`End V` by the eigenvalues of `[a, -]`: `X` has degree `s` if `[a, X] = -s X`. We show that an
endomorphism `E` with `[h + a, E] = 2E` which agrees with `e` up to terms of degree `≥ 1` is
conjugate to `e`. In the grading by `h + a`, the perturbation has `h`-weight `2 + s ≥ 3`, and
the classical argument applies: `[e, -]` maps `h`-weight `s` onto `h`-weight `s + 2` for `s ≥ 0`
(`IsSl2Triple.exists_pow_toEnd_e_eq`), so the lowest perturbing term is `[e, Y]` with `Y` of
degree `s`, and conjugating by `1 + Y` pushes the perturbation into degree `≥ s + 1`.
This is the familiar argument showing that, for an `𝔰𝔩₂`-triple in a Lie algebra graded by
`ad h`, adding terms of `ad h`-weight `≥ 3` to `e` does not change its orbit; we know no reference
for the present form (an endomorphism algebra graded by an auxiliary `a`), and the proof here is
our own.

In particular `E` and `e` have the same Jordan type, which by `Sl2Raising.lean` is determined by
the weight multiplicities of `h`.

## Main definitions

* `Module.End.adDegree a s`: endomorphisms `X` with `a X - X a = -s X`.
* `Module.End.adFiltration a j`: the sum of `adDegree a s` over `s ≥ j`.

## Main results

* `Module.End.mul_mem_adFiltration`: the filtration is multiplicative.
* `Module.End.exists_adFiltration_eq_bot`: it is finite.
* `IsSl2Triple.exists_conj_eq_toEnd_e`: `E` is conjugate to `e`, by some `g` commuting with
  `h + a` and with `g - 1` of degree `≥ 1`.

## References

* [Hum] J. E. Humphreys, *Introduction to Lie algebras and representation theory*, GTM 9, §7.2
  (the input `IsSl2Triple.exists_pow_toEnd_e_eq`).
-/

open LieModule Module

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (a : Module.End K V)

/-- The commutator `X ↦ a X - X a` on `End V`. -/
abbrev adCommutator : Module.End K (Module.End K V) :=
  LinearMap.mulLeft K a - LinearMap.mulRight K a

/-- Endomorphisms of degree `s` for the grading defined by `a`: `a X - X a = -s X`. -/
def adDegree (s : ℕ) : Submodule K (Module.End K V) :=
  (adCommutator a).eigenspace (-(s : K))

/-- The sum of the degree-`s` parts for `s ≥ j`. -/
def adFiltration (j : ℕ) : Submodule K (Module.End K V) :=
  ⨆ s : {s : ℕ // j ≤ s}, adDegree a s

variable {a}

lemma mem_adDegree {s : ℕ} {X : Module.End K V} :
    X ∈ adDegree a s ↔ a * X - X * a = -(s : K) • X := by
  rw [adDegree, Module.End.mem_eigenspace_iff]
  rfl

lemma adDegree_le_adFiltration {j s : ℕ} (hs : j ≤ s) : adDegree a s ≤ adFiltration a j :=
  le_iSup (fun s : {s : ℕ // j ≤ s} ↦ adDegree a s) ⟨s, hs⟩

lemma adFiltration_antitone {i j : ℕ} (hij : i ≤ j) : adFiltration a j ≤ adFiltration a i :=
  iSup_le fun s ↦ adDegree_le_adFiltration (hij.trans s.2)

lemma one_mem_adDegree_zero : (1 : Module.End K V) ∈ adDegree a 0 := by
  rw [mem_adDegree]
  simp

lemma mul_mem_adDegree {s r : ℕ} {X Y : Module.End K V} (hX : X ∈ adDegree a s)
    (hY : Y ∈ adDegree a r) : X * Y ∈ adDegree a (s + r) := by
  rw [mem_adDegree] at *
  have : a * (X * Y) - X * Y * a = (a * X - X * a) * Y + X * (a * Y - Y * a) := by noncomm_ring
  rw [this, hX, hY, smul_mul_assoc, mul_smul_comm, ← add_smul]
  push_cast
  congr 1
  ring

/-- The filtration by `adFiltration` is multiplicative. -/
lemma mul_mem_adFiltration {i j : ℕ} {X Y : Module.End K V} (hX : X ∈ adFiltration a i)
    (hY : Y ∈ adFiltration a j) : X * Y ∈ adFiltration a (i + j) := by
  refine Submodule.iSup_induction (fun s : {s : ℕ // i ≤ s} ↦ adDegree a s)
    (motive := fun X ↦ X * Y ∈ adFiltration a (i + j)) hX (fun s x hx ↦ ?_) (by simp)
    (fun x₁ x₂ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
  refine Submodule.iSup_induction (fun r : {r : ℕ // j ≤ r} ↦ adDegree a r)
    (motive := fun Y ↦ x * Y ∈ adFiltration a (i + j)) hY (fun r y hy ↦ ?_) (by simp)
    (fun y₁ y₂ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
  exact adDegree_le_adFiltration (by omega : i + j ≤ s.1 + r.1) (mul_mem_adDegree hx hy)

lemma pow_mem_adFiltration {j : ℕ} {X : Module.End K V} (hX : X ∈ adFiltration a j) (n : ℕ) :
    X ^ n ∈ adFiltration a (n * j) := by
  induction n with
  | zero => simpa using adDegree_le_adFiltration (le_refl 0) (one_mem_adDegree_zero (a := a))
  | succ n ih =>
    rw [pow_succ, show (n + 1) * j = n * j + j by ring]
    exact mul_mem_adFiltration ih hX

/-- `adFiltration a j` is spanned by the degree-`j` part and `adFiltration a (j + 1)`. -/
lemma adFiltration_le_sup (j : ℕ) :
    adFiltration a j ≤ adDegree a j ⊔ adFiltration a (j + 1) := by
  refine iSup_le fun s ↦ ?_
  rcases eq_or_lt_of_le s.2 with h | h
  · rw [← h]; exact le_sup_left
  · exact (adDegree_le_adFiltration h).trans le_sup_right

variable [CharZero K]

/-- The degree-`j` part meets `adFiltration a (j + 1)` only in `0`. -/
lemma disjoint_adDegree_adFiltration (j : ℕ) :
    Disjoint (adDegree a j) (adFiltration a (j + 1)) := by
  refine ((adCommutator a).eigenspaces_iSupIndep (-(j : K))).mono_right (iSup_le fun s ↦ ?_)
  refine le_iSup₂_of_le (f := fun μ (_ : μ ≠ -(j : K)) ↦ (adCommutator a).eigenspace μ)
    (-(s.1 : K)) (fun h ↦ ?_) le_rfl
  have : (s.1 : K) = j := neg_injective h
  have := s.2
  have : s.1 = j := by exact_mod_cast ‹(s.1 : K) = j›
  omega

/-- The filtration is finite. -/
lemma exists_adFiltration_eq_bot [FiniteDimensional K V] :
    ∃ B : ℕ, adFiltration a B = ⊥ := by
  have hind : iSupIndep (adDegree a) :=
    ((adCommutator a).eigenspaces_iSupIndep).comp (f := fun s : ℕ ↦ -(s : K))
      (fun s r h ↦ by exact_mod_cast neg_injective h)
  let _ := hind.fintypeNeBotOfFiniteDimensional
  set S : Finset ℕ := Finset.univ.image (fun s : {s : ℕ // adDegree a s ≠ ⊥} ↦ s.1)
  refine ⟨S.sup id + 1, iSup_eq_bot.mpr fun s ↦ ?_⟩
  by_contra hs
  have hmem : s.1 ∈ S := Finset.mem_image.mpr ⟨⟨s.1, hs⟩, Finset.mem_univ _, rfl⟩
  have := Finset.le_sup (f := id) hmem
  have := s.2
  simp only [id] at *
  omega

end Module.End

namespace IsSl2Triple

open Module.End

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup V]
  [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]

omit [CharZero K] [FiniteDimensional K V] in
/-- The action of `L` on `End V` is by commutators with `toEnd`. -/
lemma lie_eq_toEnd_mul_sub (x : L) (φ : Module.End K V) :
    ⁅x, φ⁆ = toEnd K L V x * φ - φ * toEnd K L V x := by
  ext v
  simp [LieHom.lie_apply]

omit [CharZero K] [FiniteDimensional K V] in
/-- If `a` commutes with `P`, then `[a, -]` commutes with `[P, -] - c`. -/
lemma adCommutator_comm {a P : Module.End K V} (hP : Commute a P) (c : K) (X : Module.End K V) :
    a * (P * X - X * P - c • X) - (P * X - X * P - c • X) * a =
      P * (a * X - X * a) - (a * X - X * a) * P - c • (a * X - X * a) := by
  have key : a * (P * X - X * P - c • X) - (P * X - X * P - c • X) * a -
      (P * (a * X - X * a) - (a * X - X * a) * P - c • (a * X - X * a)) =
      (a * P - P * a) * X - X * (a * P - P * a) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    noncomm_ring
  rw [hP.eq, sub_self, zero_mul, mul_zero, sub_zero] at key
  exact sub_eq_zero.mp key

omit [CharZero K] [FiniteDimensional K V] in
/-- If `a` commutes with `P`, then `[P, -] - c` preserves each `adDegree a s`. -/
lemma mem_adDegree_comm {a P : Module.End K V} (hP : Commute a P) (c : K) {s : ℕ}
    {X : Module.End K V} (hX : X ∈ adDegree a s) :
    P * X - X * P - c • X ∈ adDegree a s := by
  rw [mem_adDegree] at hX ⊢
  rw [adCommutator_comm hP, hX, mul_smul_comm, smul_mul_assoc, smul_comm c]
  simp only [← smul_sub]

omit [CharZero K] [FiniteDimensional K V] in
lemma mem_adFiltration_comm {a P : Module.End K V} (hP : Commute a P) (c : K) {j : ℕ}
    {X : Module.End K V} (hX : X ∈ adFiltration a j) :
    P * X - X * P - c • X ∈ adFiltration a j := by
  refine Submodule.iSup_induction (fun s : {s : ℕ // j ≤ s} ↦ adDegree a s)
    (motive := fun X ↦ P * X - X * P - c • X ∈ adFiltration a j) hX
    (fun s x hx ↦ adDegree_le_adFiltration s.2 (mem_adDegree_comm hP c hx)) (by simp)
    (fun x₁ x₂ h₁ h₂ ↦ ?_)
  have : P * (x₁ + x₂) - (x₁ + x₂) * P - c • (x₁ + x₂) =
      (P * x₁ - x₁ * P - c • x₁) + (P * x₂ - x₂ * P - c • x₂) := by
    simp only [mul_add, add_mul, smul_add]; abel
  rw [this]
  exact add_mem h₁ h₂

omit [CharZero K] [FiniteDimensional K V] in
/-- If `a` commutes with the action of `L`, then `adDegree a s` is an `L`-submodule of `End V`. -/
def adDegreeLieSubmodule {a : Module.End K V} (ha : ∀ x : L, Commute a (toEnd K L V x))
    (s : ℕ) : LieSubmodule K L (Module.End K V) where
  toSubmodule := adDegree a s
  lie_mem {x φ} hφ := by
    have := mem_adDegree_comm (ha x) 0 hφ
    rw [zero_smul, sub_zero] at this
    rw [lie_eq_toEnd_mul_sub]
    exact this

variable {h e f : L} (t : IsSl2Triple h e f)
include t

/-- Let `a` commute with the action of an `𝔰𝔩₂`-triple `(h, e, f)` on a finite-dimensional
`V` over a field of characteristic zero, and let `E ∈ End V` satisfy `[h + a, E] = 2E`, with
`E - e` in `adFiltration a 1` (a sum of terms `X` with `[a, X] = -s X`, `s ≥ 1`). Then `E` is
conjugate to `e`: there are mutually inverse `g, g'` with `g E g' = e`, where `g` commutes with
`h + a` and `g - 1` lies in `adFiltration a 1`.

Proof: by descending induction on `j` with `E - e ∈ adFiltration a j`. Write
`E - e = c + R` with `[a, c] = -j c` and `R` of degree `> j`; then `[h + a, c] = 2c`
(the degrees are independent), so `[h, c] = (2 + j) c`. As `j ≥ 1`, `c = [e, Y]` with
`[a, Y] = -j Y` and `[h, Y] = j Y` (`exists_pow_toEnd_e_eq` in the `L`-module `adDegree a j`).
Conjugating by `1 + Y` (inverse `∑ (-Y)ⁱ`, as `Y` is nilpotent) preserves `[h + a, -] = 2`
and leaves `E - e` in degree `> j`. The filtration is finite (`exists_adFiltration_eq_bot`). -/
theorem exists_conj_eq_toEnd_e {a : Module.End K V} (ha : ∀ x : L, Commute a (toEnd K L V x))
    {E : Module.End K V} (hE : E - toEnd K L V e ∈ adFiltration a 1)
    (hEw : (toEnd K L V h + a) * E - E * (toEnd K L V h + a) = (2 : K) • E) :
    ∃ g g' : Module.End K V, g * g' = 1 ∧ g' * g = 1 ∧ g * E * g' = toEnd K L V e ∧
      Commute (toEnd K L V h + a) g ∧ g - 1 ∈ adFiltration a 1 := by
  set e₀ := toEnd K L V e
  set H := toEnd K L V h
  set P := H + a
  have hPa : Commute a P := (ha h).add_right (Commute.refl a)
  have hPe₀ : P * e₀ - e₀ * P - (2 : K) • e₀ = 0 := by
    have h1 : H * e₀ - e₀ * H = (2 : K) • e₀ := by
      rw [← lie_eq_toEnd_mul_sub]
      ext v
      simp only [LieHom.lie_apply, toEnd_apply_apply, LinearMap.smul_apply, e₀]
      rw [leibniz_lie h e v, t.lie_h_e_smul K, smul_lie]
      abel
    have h2 : a * e₀ - e₀ * a = 0 := sub_eq_zero.mpr (ha e).eq
    have : P * e₀ - e₀ * P = (H * e₀ - e₀ * H) + (a * e₀ - e₀ * a) := by
      simp only [P, add_mul, mul_add]; abel
    rw [this, h1, h2, add_zero, sub_self]
  obtain ⟨B, hB⟩ := exists_adFiltration_eq_bot (a := a)
  -- descending induction on `j`, measured by `B - j`
  suffices key : ∀ n j : ℕ, 1 ≤ j → B ≤ j + n → ∀ E : Module.End K V,
      E - e₀ ∈ adFiltration a j → P * E - E * P - (2 : K) • E = 0 →
      ∃ g g' : Module.End K V, g * g' = 1 ∧ g' * g = 1 ∧ g * E * g' = e₀ ∧
        Commute P g ∧ g - 1 ∈ adFiltration a 1 from
    key B 1 le_rfl (by omega) E hE (by rw [hEw, sub_self])
  intro n
  induction n with
  | zero =>
    intro j _ hjB E hE _
    have hbot : adFiltration a j = ⊥ := le_bot_iff.mp (hB ▸ adFiltration_antitone (by omega))
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hE
    exact ⟨1, 1, one_mul 1, one_mul 1, by rw [hE, one_mul, mul_one], Commute.one_right P,
      by rw [sub_self]; exact zero_mem _⟩
  | succ n ih =>
  intro j hj hjB E hE hEw
  -- the lowest term `c`
  obtain ⟨c, hc, R, hR, hcR⟩ := Submodule.mem_sup.mp (adFiltration_le_sup j hE)
  have hTc : P * c - c * P - (2 : K) • c = 0 := by
    have hT : (P * c - c * P - (2 : K) • c) + (P * R - R * P - (2 : K) • R) = 0 := by
      have : (P * c - c * P - (2 : K) • c) + (P * R - R * P - (2 : K) • R) =
          (P * E - E * P - (2 : K) • E) - (P * e₀ - e₀ * P - (2 : K) • e₀) := by
        rw [show E = e₀ + (c + R) by rw [hcR]; abel]
        simp only [mul_add, add_mul, smul_add]; abel
      rw [this, hEw, hPe₀, sub_zero]
    have h1 := mem_adDegree_comm hPa (2 : K) hc
    have h2 : -(P * R - R * P - (2 : K) • R) ∈ adFiltration a (j + 1) :=
      neg_mem (mem_adFiltration_comm hPa (2 : K) hR)
    rw [← eq_neg_of_add_eq_zero_left hT] at h2
    exact Submodule.disjoint_def.mp (disjoint_adDegree_adFiltration j) _ h1 h2
  -- `[h, c] = (2 + j) c`
  have hca : a * c - c * a = -(j : K) • c := mem_adDegree.mp hc
  have hcH : ⁅h, c⁆ = (((2 + j : ℕ) : ℤ) : K) • c := by
    rw [lie_eq_toEnd_mul_sub]
    have : H * c - c * H = (P * c - c * P - (2 : K) • c) - (a * c - c * a) + (2 : K) • c := by
      simp only [P, add_mul, mul_add]; abel
    rw [this, hTc, hca]
    push_cast
    module
  -- `c = [e, Y]` with `Y` of degree `j`
  let N := adDegreeLieSubmodule ha j
  obtain ⟨Y', hY'h, hY'⟩ := t.exists_pow_toEnd_e_eq (K := K) (M := N) (u := ((2 + j : ℕ) : ℤ))
    (k := 1) (by push_cast; omega) (y := ⟨c, hc⟩) (Subtype.ext (by
      rw [LieSubmodule.coe_bracket]; exact hcH))
  set Y : Module.End K V := Y'.1
  have hYdeg : Y ∈ adDegree a j := Y'.2
  have hYe : e₀ * Y - Y * e₀ = c := by
    have := congrArg Subtype.val hY'
    rw [pow_one, toEnd_apply_apply, LieSubmodule.coe_bracket] at this
    rw [← lie_eq_toEnd_mul_sub]
    exact this
  -- `Y` commutes with `P`
  have hYH : H * Y - Y * H = (j : K) • Y := by
    have := congrArg Subtype.val hY'h
    rw [LieSubmodule.coe_bracket, LieSubmodule.coe_smul] at this
    rw [← lie_eq_toEnd_mul_sub]
    rw [this]
    push_cast
    congr 1
    ring
  have hYP : Commute P Y := by
    have hYa : a * Y - Y * a = -(j : K) • Y := mem_adDegree.mp hYdeg
    have : P * Y - Y * P = (H * Y - Y * H) + (a * Y - Y * a) := by
      simp only [P, add_mul, mul_add]; abel
    rw [hYH, hYa, ← add_smul, add_neg_cancel, zero_smul] at this
    exact sub_eq_zero.mp this
  -- `Y` is nilpotent; `g = 1 + Y` has inverse `g' = ∑ (-Y)ⁱ`
  have hYfil : Y ∈ adFiltration a j := adDegree_le_adFiltration le_rfl hYdeg
  have hnegY : -Y ∈ adFiltration a j := neg_mem hYfil
  have hnil : (-Y) ^ B = 0 := by
    have hmem := pow_mem_adFiltration hnegY B
    have hle : adFiltration a (B * j) ≤ adFiltration a B :=
      adFiltration_antitone (Nat.le_mul_of_pos_right B hj)
    rw [hB] at hle
    exact (Submodule.mem_bot K).mp (hle hmem)
  set g : Module.End K V := 1 + Y with hg
  set g' : Module.End K V := ∑ i ∈ Finset.range B, (-Y) ^ i with hg'
  have hgg' : g * g' = 1 := by
    have := mul_neg_geom_sum (-Y) B
    rw [hnil, sub_zero, sub_neg_eq_add] at this
    exact this
  have hg'g : g' * g = 1 := by
    have := geom_sum_mul_neg (-Y) B
    rw [hnil, sub_zero, sub_neg_eq_add] at this
    exact this
  have hg'fil : g' ∈ adFiltration a 0 := Submodule.sum_mem _ fun i _ ↦
    adFiltration_antitone (Nat.zero_le _) (pow_mem_adFiltration hnegY i)
  -- the conjugate `g E g'` agrees with `e` up to degree `> j`
  have hE'1 : g * E - e₀ * g = R + Y * (E - e₀) := by
    have key : g * E - e₀ * g - (R + Y * (E - e₀)) =
        (E - e₀ - (c + R)) + (c - (e₀ * Y - Y * e₀)) := by
      rw [hg]; noncomm_ring
    rw [hcR, hYe, sub_self, sub_self, add_zero] at key
    exact sub_eq_zero.mp key
  have hE'fil : g * E * g' - e₀ ∈ adFiltration a (j + 1) := by
    have : g * E * g' - e₀ = (g * E - e₀ * g) * g' := by
      rw [sub_mul, mul_assoc e₀, hgg', mul_one]
    rw [this, hE'1]
    have h1 : R + Y * (E - e₀) ∈ adFiltration a (j + 1) :=
      add_mem hR (adFiltration_antitone (by omega) (mul_mem_adFiltration hYfil hE))
    simpa using mul_mem_adFiltration h1 hg'fil
  -- and still satisfies `[h + a, -] = 2`
  have hgP : Commute P g := (Commute.one_right P).add_right hYP
  have hg'P : Commute P g' := Commute.sum_right _ _ _ fun i _ ↦ hYP.neg_right.pow_right i
  have hE'w : P * (g * E * g') - g * E * g' * P - (2 : K) • (g * E * g') = 0 := by
    have e1 : P * (g * E * g') = g * (P * E) * g' := by
      rw [show P * (g * E * g') = (P * g) * E * g' by noncomm_ring, hgP.eq]; noncomm_ring
    have e2 : g * E * g' * P = g * (E * P) * g' := by
      rw [show g * E * g' * P = g * E * (g' * P) by noncomm_ring, ← hg'P.eq]; noncomm_ring
    have e3 : g * (P * E) * g' - g * (E * P) * g' - (2 : K) • (g * E * g') =
        g * (P * E - E * P - (2 : K) • E) * g' := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [e1, e2, e3, hEw, mul_zero, zero_mul]
  obtain ⟨k, k', hkk', hk'k, hk, hkP, hk1⟩ :=
    ih (j + 1) (by omega) (by omega) (g * E * g') hE'fil hE'w
  have hgfil : g ∈ adFiltration a 0 := add_mem
    (adDegree_le_adFiltration le_rfl (one_mem_adDegree_zero (a := a)))
    (adFiltration_antitone (Nat.zero_le j) hYfil)
  refine ⟨k * g, g' * k', ?_, ?_, ?_, hkP.mul_right hgP, ?_⟩
  · rw [show k * g * (g' * k') = k * (g * g') * k' by noncomm_ring, hgg', mul_one, hkk']
  · rw [show g' * k' * (k * g) = g' * (k' * k) * g by noncomm_ring, hk'k, mul_one, hg'g]
  · rw [show k * g * E * (g' * k') = k * (g * E * g') * k' by noncomm_ring, hk]
  · rw [show k * g - 1 = (k - 1) * g + Y by rw [hg]; noncomm_ring]
    exact add_mem (by simpa using mul_mem_adFiltration hk1 hgfil)
      (adFiltration_antitone hj hYfil)


end IsSl2Triple
