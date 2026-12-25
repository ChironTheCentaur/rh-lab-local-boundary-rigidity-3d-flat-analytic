/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Return-time tools for boundary jet determination

Three elementary facts used by the boundary-jet step of 3D boundary rigidity at a strictly convex
boundary point (rung J of BR2). In boundary normal coordinates `g = dx₃² + h(x', x₃)`, the
geodesic leaving the boundary with coordinate velocity `(w, λ)` returns to `x₃ = 0` at a time
`T(λ)`; rescaling `x₃ = λ² u`, `t = λ τ` turns the depth into a function `u(τ)` with a
transversal zero at `τ₀ = 2/κ`. If two metrics agree to order `k - 1` at the boundary
(`ĥ - h = x₃ᵏ R`), their return times differ by `c_k(κ) λ^{2k-1} R(w, w) + o(λ^{2k-1})`.

* `exists_zero_mem_Icc_of_transversal`, `pos_of_lt_of_transversal`: a function `ε`-close to one
  with a transversal zero at `τ₀` (slope at least `m`) has a zero within `ε / m` of `τ₀`, and no
  zero before `τ₀ - ε / m`. This converts a trajectory estimate into a return-time estimate.
* `exists_zero_near_of_approx_linear`: the first-order form: a function within `ε` of the line
  `a - s (t - τ₀)` vanishes within `ε / s` of `τ₀ + a / s`.
* `jetConst_pos`: the constant `c_k(κ) = (k/2) ∫₀^{2/κ} (2/κ - s)(s - κ s²/2)^{k-1} ds` is
  positive for `κ > 0`, `k ≥ 1`, so a vanishing leading term forces `R(w, w) = 0`.
* `eq_zero_of_quadForm_eq_zero`: a symmetric `2 × 2` matrix whose quadratic form vanishes is `0`
  (polarization), so `R(w, w) = 0` for every `w` gives `R = 0`.

Nothing here is about geodesics yet: the trajectory estimate (Gronwall in the rescaled variables)
is the next piece of rung J.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.Analysis.ODE.ReturnTimeCrossing

/-- If `v` is `ε`-close to `u` on `[a, b]`, `u` lies above the line of slope `-m` through
`(τ₀, 0)` on `[a, τ₀]` and below it on `[a, b]`, then `v` has a zero within `ε / m` of `τ₀`. -/
theorem exists_zero_mem_Icc_of_transversal {u v : ℝ → ℝ} {a b τ₀ m ε : ℝ} (hm : 0 < m)
    (hε : 0 ≤ ε) (ha : a ≤ τ₀ - ε / m) (hb : τ₀ + ε / m ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hclose : ∀ t ∈ Icc a b, |v t - u t| ≤ ε)
    (hbelow : ∀ t ∈ Icc a b, u t ≤ m * (τ₀ - t))
    (habove : ∀ t ∈ Icc a τ₀, m * (τ₀ - t) ≤ u t) :
    ∃ t ∈ Icc (τ₀ - ε / m) (τ₀ + ε / m), v t = 0 := by
  have hεm : 0 ≤ ε / m := div_nonneg hε hm.le
  have hlo : τ₀ - ε / m ∈ Icc a b := ⟨ha, by linarith⟩
  have hhi : τ₀ + ε / m ∈ Icc a b := ⟨by linarith, hb⟩
  have hmul : m * (ε / m) = ε := by field_simp
  -- `v` is nonnegative at the left end and nonpositive at the right end
  have hL : 0 ≤ v (τ₀ - ε / m) := by
    have h1 := habove (τ₀ - ε / m) ⟨ha, by linarith⟩
    have h2 := (abs_le.mp (hclose _ hlo)).1
    have : m * (τ₀ - (τ₀ - ε / m)) = ε := by rw [sub_sub_cancel, hmul]
    linarith
  have hR : v (τ₀ + ε / m) ≤ 0 := by
    have h1 := hbelow (τ₀ + ε / m) hhi
    have h2 := (abs_le.mp (hclose _ hhi)).2
    have : m * (τ₀ - (τ₀ + ε / m)) = -ε := by rw [sub_add_cancel_left, mul_neg, hmul]
    linarith
  have hsub : Icc (τ₀ - ε / m) (τ₀ + ε / m) ⊆ Icc a b := Icc_subset_Icc ha hb
  obtain ⟨t, ht, hvt⟩ :=
    intermediate_value_Icc' (by linarith) (hv.mono hsub) ⟨hR, hL⟩
  exact ⟨t, ht, hvt⟩

/-- Under the hypotheses of `exists_zero_mem_Icc_of_transversal`, `v` is positive on
`[a, τ₀ - ε / m)`: the first zero of `v` after `a` is not before `τ₀ - ε / m`. -/
theorem pos_of_lt_of_transversal {u v : ℝ → ℝ} {a b τ₀ m ε : ℝ} (hm : 0 < m) (hε : 0 ≤ ε)
    (hτb : τ₀ ≤ b) (hclose : ∀ t ∈ Icc a b, |v t - u t| ≤ ε)
    (habove : ∀ t ∈ Icc a τ₀, m * (τ₀ - t) ≤ u t) :
    ∀ t ∈ Ico a (τ₀ - ε / m), 0 < v t := by
  intro t ht
  have hεm : m * (τ₀ - t) > ε := by
    have : ε / m < τ₀ - t := by linarith [ht.2]
    have := (div_lt_iff₀ hm).mp this
    linarith
  have htτ : t ≤ τ₀ := by
    by_contra h
    have : m * (τ₀ - t) < 0 := mul_neg_of_pos_of_neg hm (by linarith)
    linarith
  have h1 := habove t ⟨ht.1, htτ⟩
  have h2 := (abs_le.mp (hclose t ⟨ht.1, htτ.trans hτb⟩)).1
  linarith

/-- The leading constant of the boundary jet step:
`c_k(κ) = (k/2) ∫₀^{2/κ} (2/κ - s) (s - κ s²/2)^{k-1} ds`. -/
noncomputable def jetConst (k : ℕ) (κ : ℝ) : ℝ :=
  (k / 2 : ℝ) * ∫ s in (0 : ℝ)..2 / κ, (2 / κ - s) * (s - κ * s ^ 2 / 2) ^ (k - 1)

/-- `c_k(κ) > 0` for `κ > 0` and `k ≥ 1`. -/
theorem jetConst_pos {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) : 0 < jetConst k κ := by
  unfold jetConst
  have hk' : (0 : ℝ) < k / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine mul_pos hk' ?_
  have hT : (0 : ℝ) < 2 / κ := div_pos two_pos hκ
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ hT
  · exact (by fun_prop : Continuous fun s : ℝ => (2 / κ - s) * (s - κ * s ^ 2 / 2) ^ (k - 1)
      ).intervalIntegrable _ _
  · intro s hs
    have hs1 : 0 < 2 / κ - s := by linarith [hs.2]
    have hκs : κ * s < 2 := by
      have := (lt_div_iff₀ hκ).mp hs.2
      linarith
    have hs2 : 0 < s - κ * s ^ 2 / 2 := by
      have : s - κ * s ^ 2 / 2 = s * (1 - κ * s / 2) := by ring
      rw [this]
      exact mul_pos hs.1 (by linarith)
    exact mul_pos hs1 (pow_pos hs2 _)

/-- **Zero of an approximately linear function.** If `v` is within `ε` of the line
`a - s (t - τ₀)` (slope `-s < 0`) on `[τ₀ - r, τ₀ + r]`, with the window large enough, then `v`
vanishes within `ε / s` of the line's zero `τ₀ + a / s`. This is the first-order form used for the
return time: `a = δ p(τ₀)` is the linear response, so the return time moves by `δ p(τ₀) / s`. -/
theorem exists_zero_near_of_approx_linear {v : ℝ → ℝ} {τ₀ s a ε r : ℝ} (hs : 0 < s)
    (hε : 0 ≤ ε) (hr : |a| / s + ε / s ≤ r) (hv : ContinuousOn v (Icc (τ₀ - r) (τ₀ + r)))
    (h : ∀ t ∈ Icc (τ₀ - r) (τ₀ + r), |v t - (a - s * (t - τ₀))| ≤ ε) :
    ∃ t, |t - (τ₀ + a / s)| ≤ ε / s ∧ v t = 0 := by
  have hlin : ∀ t : ℝ, a - s * (t - τ₀) = s * (τ₀ + a / s - t) := by
    intro t; field_simp; ring
  have haa : -(|a| / s) ≤ a / s ∧ a / s ≤ |a| / s := by
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le a) hs.le
    · exact div_le_div_of_nonneg_right (le_abs_self a) hs.le
  obtain ⟨t, ht, hvt⟩ := exists_zero_mem_Icc_of_transversal (u := fun t => s * (τ₀ + a / s - t))
    (v := v) (a := τ₀ - r) (b := τ₀ + r) (τ₀ := τ₀ + a / s) hs hε (by linarith [haa.1])
    (by linarith [haa.2]) hv (fun t ht => by rw [← hlin]; exact h t ht)
    (fun t _ => le_rfl) (fun t _ => le_rfl)
  exact ⟨t, abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩, hvt⟩

/-- Polarization for `2 × 2` symmetric matrices: if `wᵀ R w = 0` for every `w`, then `R = 0`. -/
theorem eq_zero_of_quadForm_eq_zero {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSymm)
    (h : ∀ w : Fin 2 → ℝ, w ⬝ᵥ R.mulVec w = 0) : R = 0 := by
  have h0 := h ![1, 0]
  have h1 := h ![0, 1]
  have h2 := h ![1, 1]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0 h1 h2
  have hs : R 1 0 = R 0 1 := hR.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end MathlibExt.Analysis.ODE.ReturnTimeCrossing
