/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RescaledSecondOrder
public import MathlibExt.Analysis.ODE.UniformLinearization
public import MathlibExt.Analysis.ODE.ParabolicJetStep
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The jet step for rescaled second-order systems

Pieces J3a + J3b of the boundary jet determination (BR2 rung J). Two second-order systems

`ẍ' = A(x', x₃, ẋ', ẋ₃)`, `ẍ₃ = P(x', x₃, ẋ', ẋ₃)`  and
`ẍ' = A + x₃^{k-1} B`,     `ẍ₃ = P + x₃^{k-1} Q`

(with `A`, `P` of class `C¹` and `B`, `Q` continuous) are rescaled as in `RescaledSecondOrder`
(`x₃ = λ² u`, `t = λ τ`). For the geodesics of `dx₃² + h` and `dx₃² + ĥ` with `ĥ - h = x₃^k R`,
the differences of the accelerations have this form, and `Q(y, 0, w, 0) = (k/2) R(y, 0)(w, w)`.

If `P(y, 0, w, 0) = -κ < 0` (strict convexity) and `k ≥ 2`, the rescaled fields satisfy every field
hypothesis of the abstract jet step `jetCoeff_eq_zero_of_common_zero` with `δ λ = (λ²)^{k-1}`
along the parabolic limit `Y t = (y, w, t - κ t²/2, 1 - κ t)`. Hence, if the rescaled solutions
from `(y, w, 0, 1)` have common first return times for all small `λ > 0`, then
`Q(y, 0, w, 0) = 0` (`forcing_eq_zero_of_common_zero`).

The solutions on `[0, T]` are hypotheses here; their existence for small `λ` is a separate piece.

## Main results

* `contDiff_rescaledField`: `(λ, X) ↦ rescaledField A P λ X` is `C¹`.
* `rescaledField_sub`: the difference of the two rescaled fields.
* `partialD_rescaledField_zero`: the limit derivative sends `(0, 0, u, U)` to `(0, 0, U, 0)`.
* `forcing_eq_zero_of_common_zero`: equal return times ⇒ `Q(y, 0, w, 0) = 0`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.RescaledJetStep

open MathlibExt.Analysis.ODE.RescaledSecondOrder MathlibExt.Analysis.ODE.UniformLinearization
  MathlibExt.Analysis.ODE.ParabolicJetStep

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uncurried form of a function of `(x', x₃, ẋ', ẋ₃)`. -/
def unc4 {W : Type*} (f : V → ℝ → V → ℝ → W) (p : V × ℝ × V × ℝ) : W :=
  f p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The argument `(a, λ² u, b, λ U)` at which the rescaled field evaluates `A` and `P`. -/
def rescArg (p : ℝ × (V × V × ℝ × ℝ)) : V × ℝ × V × ℝ :=
  (p.2.1, p.1 ^ 2 * p.2.2.2.1, p.2.2.1, p.1 * p.2.2.2.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem rescArg_zero (y w : V) (u U : ℝ) : rescArg ((0 : ℝ), (y, w, u, U)) = (y, 0, w, 0) := by
  simp [rescArg]

theorem rescaledField_eq (A : V → ℝ → V → ℝ → V) (P : V → ℝ → V → ℝ → ℝ) (lam : ℝ)
    (X : V × V × ℝ × ℝ) :
    rescaledField A P lam X =
      (lam • X.2.1, lam • unc4 A (rescArg (lam, X)), X.2.2.2, unc4 P (rescArg (lam, X))) := rfl

theorem contDiff_rescArg : ContDiff ℝ 1 (rescArg (V := V)) := by
  unfold rescArg; fun_prop

/-- The rescaled field is `C¹` jointly in `(λ, X)`. -/
theorem contDiff_rescaledField {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) :
    ContDiff ℝ 1 (fun p : ℝ × (V × V × ℝ × ℝ) => rescaledField A P p.1 p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × (V × V × ℝ × ℝ) => unc4 A (rescArg p)) :=
    hA.comp contDiff_rescArg
  have h2 : ContDiff ℝ 1 (fun p : ℝ × (V × V × ℝ × ℝ) => unc4 P (rescArg p)) :=
    hP.comp contDiff_rescArg
  simp only [rescaledField_eq]
  exact (contDiff_fst.smul contDiff_snd.snd.fst).prodMk
    ((contDiff_fst.smul h1).prodMk (contDiff_snd.snd.snd.snd.prodMk h2))

/-- The difference of the rescaled fields of `(A + x₃^{k-1} B, P + x₃^{k-1} Q)` and `(A, P)`. -/
theorem rescaledField_sub (A B : V → ℝ → V → ℝ → V) (P Q : V → ℝ → V → ℝ → ℝ) (k : ℕ)
    (lam : ℝ) (X : V × V × ℝ × ℝ) :
    rescaledField (fun a x b v => A a x b v + x ^ (k - 1) • B a x b v)
        (fun a x b v => P a x b v + x ^ (k - 1) * Q a x b v) lam X - rescaledField A P lam X =
      ((0 : V), lam • ((lam ^ 2 * X.2.2.1) ^ (k - 1) • unc4 B (rescArg (lam, X))), (0 : ℝ),
        (lam ^ 2 * X.2.2.1) ^ (k - 1) * unc4 Q (rescArg (lam, X))) := by
  simp only [rescaledField, unc4, rescArg, Prod.mk_sub_mk, sub_self, smul_add,
    add_sub_cancel_left]

omit [NormedSpace ℝ V] in
/-- `‖(0, x, 0, s)‖ ≤ ‖x‖ + |s|`. -/
theorem norm_zero_x_zero_s_le (x : V) (s : ℝ) :
    ‖((0 : V), x, (0 : ℝ), s)‖ ≤ ‖x‖ + |s| := by
  refine norm_prod_le_iff.mpr ⟨by rw [norm_zero]; positivity, norm_prod_le_iff.mpr
    ⟨by simp, norm_prod_le_iff.mpr
      ⟨by rw [norm_zero]; positivity, by simp [Real.norm_eq_abs]⟩⟩⟩

/-- **The limit derivative.** At `λ = 0` the derivative of the rescaled field in the state sends
`(0, 0, u, U)` to `(0, 0, U, 0)`: the limit acceleration `P(a, 0, b, 0)` ignores the depth and the
depth velocity. -/
theorem partialD_rescaledField_zero {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (ξ : V × V × ℝ × ℝ) (u U : ℝ) :
    partialD (fun p : ℝ × (V × V × ℝ × ℝ) => rescaledField A P p.1 p.2) (0, ξ)
      ((0 : V), (0 : V), u, U) = (0, 0, U, 0) := by
  set Φ := fun p : ℝ × (V × V × ℝ × ℝ) => rescaledField A P p.1 p.2
  set v : V × V × ℝ × ℝ := ((0 : V), (0 : V), u, U)
  have hF := hasFDerivAt_partialD (contDiff_rescaledField hA hP) 0 ξ
  have hline : HasDerivAt (fun s : ℝ => ξ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hF' : HasFDerivAt (fun ξ' => Φ (0, ξ')) (partialD Φ (0, ξ)) (ξ + (0 : ℝ) • v) := by
    simpa using hF
  have h1 : HasDerivAt (fun s : ℝ => Φ (0, ξ + s • v)) (partialD Φ (0, ξ) v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun ξ' => Φ (0, ξ')) (0 : ℝ) hF' hline
  have hexp : (fun s : ℝ => Φ (0, ξ + s • v)) =
      fun s => ((0 : V), (0 : V), ξ.2.2.2 + s * U, P ξ.1 0 ξ.2.1 0) := by
    funext s
    simp [Φ, v, rescaledField]
  have h2 : HasDerivAt (fun s : ℝ => ((0 : V), (0 : V), ξ.2.2.2 + s * U, P ξ.1 0 ξ.2.1 0))
      ((0 : V), (0 : V), U, (0 : ℝ)) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id (0 : ℝ)).mul_const U).const_add _ |>.congr_deriv (by simp) |>.prodMk
        (hasDerivAt_const _ _)))
  rw [hexp] at h1
  exact h1.unique h2

/-- The depth of a solution of the rescaled system has derivative its depth velocity. -/
theorem hasDerivAt_depth {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ} {lam t : ℝ}
    {X : ℝ → V × V × ℝ × ℝ} (h : HasDerivAt X (rescaledField A P lam (X t)) t) :
    HasDerivAt (fun t => (X t).2.2.1) (X t).2.2.2 t := by
  set L : (V × V × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ V (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ V (V × ℝ × ℝ)))
  have h2 := L.hasFDerivAt.comp_hasDerivAt t h
  convert h2 using 1
  all_goals rfl

/-- **Jet step for rescaled second-order systems.** Let `A`, `P` be `C¹`, `B`, `Q` continuous,
`k ≥ 2`, and `P(y, 0, w, 0) = -κ < 0`. If, for all small `λ > 0`, the rescaled solutions of
`(A, P)` and of `(A + x₃^{k-1} B, P + x₃^{k-1} Q)` from `(y, w, 0, 1)` exist on `[0, T]`
(`T > 2/κ`) and their depths have a common first positive zero, then `Q(y, 0, w, 0) = 0`. -/
theorem forcing_eq_zero_of_common_zero [FiniteDimensional ℝ V]
    {A B : V → ℝ → V → ℝ → V} {P Q : V → ℝ → V → ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (hB : Continuous (unc4 B))
    (hQ : Continuous (unc4 Q)) (hκ : P y 0 w 0 < 0) (hT : 2 / (-P y 0 w 0) < T)
    {X Xh : ℝ → ℝ → V × V × ℝ × ℝ} {τ : ℝ → ℝ}
    (hX : ∀ᶠ lam in 𝓝[>] (0 : ℝ), X lam 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (X lam) (rescaledField A P lam (X lam t)) t)
    (hXh : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Xh lam 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (Xh lam)
        (rescaledField (fun a x b v => A a x b v + x ^ (k - 1) • B a x b v)
          (fun a x b v => P a x b v + x ^ (k - 1) * Q a x b v) lam (Xh lam t)) t)
    (hτ : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < τ lam ∧ (X lam (τ lam)).2.2.1 = 0 ∧
      (Xh lam (τ lam)).2.2.1 = 0 ∧ ∀ t ∈ Ioo 0 (τ lam), 0 < (X lam t).2.2.1) :
    Q y 0 w 0 = 0 := by
  set κ := -P y 0 w 0 with hκdef
  have hκ0 : 0 < κ := by linarith
  set Φ := fun p : ℝ × (V × V × ℝ × ℝ) => rescaledField A P p.1 p.2 with hΦdef
  have hΦ : ContDiff ℝ 1 Φ := contDiff_rescaledField hA hP
  set Ah : V → ℝ → V → ℝ → V := fun a x b v => A a x b v + x ^ (k - 1) • B a x b v
  set Ph : V → ℝ → V → ℝ → ℝ := fun a x b v => P a x b v + x ^ (k - 1) * Q a x b v
  set Y : ℝ → V × V × ℝ × ℝ := fun t => (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) with hYdef
  have hYc : ContinuousOn Y (Icc 0 T) := by
    have : Continuous Y := by simp only [hYdef]; fun_prop
    exact this.continuousOn
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  -- field hypotheses from the uniform C¹ lemma
  obtain ⟨K, hlip⟩ := exists_lipschitzOnWith_tube hΦ hYc
  obtain ⟨K', hK', hM⟩ := exists_norm_partialD_le hΦ hYc
  have hlin := eventually_linearization hΦ hYc
  have hFY := eventually_norm_sub_le_along hΦ hYc
  -- the bound functions for the forcing
  have hcB : Continuous fun p : ℝ × (V × V × ℝ × ℝ) =>
      ‖unc4 B (rescArg p)‖ * |p.2.2.2.1| ^ (k - 1) +
        |unc4 Q (rescArg p)| * |p.2.2.2.1| ^ (k - 1) := by
    have := hB.comp (contDiff_rescArg (V := V)).continuous
    have := hQ.comp (contDiff_rescArg (V := V)).continuous
    fun_prop
  obtain ⟨C0, hC0⟩ := (isCompact_tubeSet hYc).exists_bound_of_continuousOn hcB.continuousOn
  set C := max C0 0 with hC
  have hCn : 0 ≤ C := le_max_right _ _
  set δ : ℝ → ℝ := fun lam => (lam ^ 2) ^ (k - 1) with hδdef
  have hk1 : k - 1 ≠ 0 := by omega
  have hδpos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < δ lam := by
    filter_upwards [self_mem_nhdsWithin] with lam hl
    exact pow_pos (pow_pos hl 2) _
  have hδ0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto δ (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous δ := by simp only [hδdef]; fun_prop
      simpa [hδdef, zero_pow hk1] using hc.tendsto 0
    exact this.mono_left hle
  have h1 : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ 1 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with lam hl
    exact abs_le.mpr hl
  -- the identity `|(λ² u)^{k-1}| = δ λ * |u|^{k-1}`
  have hpow : ∀ lam u : ℝ, |(lam ^ 2 * u) ^ (k - 1)| = δ lam * |u| ^ (k - 1) := by
    intro lam u
    rw [abs_pow, abs_mul, mul_pow, abs_of_nonneg (sq_nonneg lam)]
  -- hFF on the unit tube
  have hFF : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) 1,
      ‖rescaledField Ah Ph lam ξ - rescaledField A P lam ξ‖ ≤ C * δ lam := by
    filter_upwards [h1.filter_mono hle] with lam hl t ht ξ hξ
    rw [rescaledField_sub]
    refine (norm_zero_x_zero_s_le _ _).trans ?_
    have hb := (hC0 _ (mem_tubeSet ht hl hξ)).trans (le_max_left C0 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hpow]
    have hδn : 0 ≤ δ lam := by positivity
    calc |lam| * (δ lam * |ξ.2.2.1| ^ (k - 1) * ‖unc4 B (rescArg (lam, ξ))‖) +
          δ lam * |ξ.2.2.1| ^ (k - 1) * |unc4 Q (rescArg (lam, ξ))|
        ≤ 1 * (δ lam * |ξ.2.2.1| ^ (k - 1) * ‖unc4 B (rescArg (lam, ξ))‖) +
          δ lam * |ξ.2.2.1| ^ (k - 1) * |unc4 Q (rescArg (lam, ξ))| := by gcongr
      _ = δ lam * (‖unc4 B (rescArg (lam, ξ))‖ * |ξ.2.2.1| ^ (k - 1) +
          |unc4 Q (rescArg (lam, ξ))| * |ξ.2.2.1| ^ (k - 1)) := by ring
      _ ≤ δ lam * C := mul_le_mul_of_nonneg_left hb hδn
      _ = C * δ lam := mul_comm _ _
  -- hforce near `Y t`
  set r : ℝ := 2 * Q y 0 w 0 / k with hr
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hforce : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      ∀ ξ ∈ closedBall (Y t) ρ, ‖rescaledField Ah Ph lam ξ - rescaledField A P lam ξ -
        δ lam • ((0 : V), (0 : V), (0 : ℝ), (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r)‖ ≤
        ε * δ lam := by
    intro ε hε
    have hχc : Continuous fun p : ℝ × (V × V × ℝ × ℝ) =>
        p.2.2.2.1 ^ (k - 1) * unc4 Q (rescArg p) := by
      have := hQ.comp (contDiff_rescArg (V := V)).continuous
      fun_prop
    obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_tubeSet hYc).uniformContinuousOn_of_continuous hχc.continuousOn) (ε / 2)
      (by linarith)
    set ρ := min (η / 2) 1 with hρ
    have hρ0 : 0 < ρ := lt_min (by linarith) one_pos
    refine ⟨ρ, hρ0, ?_⟩
    have hsmall : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| < min ρ (ε / (2 * (C + 1))) := by
      have hm : 0 < min ρ (ε / (2 * (C + 1))) := lt_min hρ0 (by positivity)
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hm) hm] with lam hl
      exact abs_lt.mpr hl
    filter_upwards [hsmall.filter_mono hle, hδpos] with lam hl hδl t ht ξ hξ
    have hlρ : |lam| < ρ := hl.trans_le (min_le_left _ _)
    have hlC : |lam| * (C + 1) ≤ ε / 2 := by
      have := hl.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    have hξ1 : ξ ∈ closedBall (Y t) 1 := closedBall_subset_closedBall (min_le_right _ _) hξ
    have hl1 : |lam| ≤ 1 := hlρ.le.trans (min_le_right _ _)
    have hY1 : Y t ∈ closedBall (Y t) 1 := mem_closedBall_self zero_le_one
    have hd : dist (lam, ξ) (0, Y t) < η := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      have h2 : dist ξ (Y t) ≤ ρ := hξ
      refine max_lt (hlρ.trans_le (min_le_left _ _) |>.trans (by linarith)) ?_
      linarith [min_le_left (η / 2) 1]
    have hχ := hU _ (mem_tubeSet ht hl1 hξ1) _ (mem_tubeSet ht (by simp) hY1) hd
    rw [Real.dist_eq] at hχ
    have hχ0 : (Y t).2.2.1 ^ (k - 1) * unc4 Q (rescArg (0, Y t)) =
        (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r := by
      simp only [hYdef, rescArg_zero, unc4, hr]
      field_simp
    rw [hχ0] at hχ
    have hb := (hC0 _ (mem_tubeSet ht hl1 hξ1)).trans (le_max_left C0 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
    rw [rescaledField_sub,
      show ∀ a b : V × V × ℝ × ℝ, a - b = a + (-b) from fun a b => sub_eq_add_neg a b]
    simp only [Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, Prod.mk_add_mk, add_zero]
    refine (norm_zero_x_zero_s_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hpow, smul_eq_mul]
    have hdep : (lam ^ 2 * ξ.2.2.1) ^ (k - 1) * unc4 Q (rescArg (lam, ξ)) +
        -(δ lam * ((k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r)) =
        δ lam * (ξ.2.2.1 ^ (k - 1) * unc4 Q (rescArg (lam, ξ)) -
          (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r) := by
      simp only [hδdef, mul_pow]; ring
    rw [hdep, abs_mul, abs_of_pos hδl]
    have hBb : |ξ.2.2.1| ^ (k - 1) * ‖unc4 B (rescArg (lam, ξ))‖ ≤ C := by
      have : 0 ≤ |unc4 Q (rescArg (lam, ξ))| * |ξ.2.2.1| ^ (k - 1) := by positivity
      linarith [mul_comm (|ξ.2.2.1| ^ (k - 1)) ‖unc4 B (rescArg (lam, ξ))‖]
    have hδn : 0 ≤ δ lam := hδl.le
    calc |lam| * (δ lam * |ξ.2.2.1| ^ (k - 1) * ‖unc4 B (rescArg (lam, ξ))‖) +
          δ lam * |ξ.2.2.1 ^ (k - 1) * unc4 Q (rescArg (lam, ξ)) -
            (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r|
        = δ lam * (|lam| * (|ξ.2.2.1| ^ (k - 1) * ‖unc4 B (rescArg (lam, ξ))‖) +
          |ξ.2.2.1 ^ (k - 1) * unc4 Q (rescArg (lam, ξ)) -
            (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r|) := by ring
      _ ≤ δ lam * (|lam| * (C + 1) + ε / 2) := by
          gcongr
          nlinarith [abs_nonneg lam]
      _ ≤ δ lam * (ε / 2 + ε / 2) := by gcongr
      _ = ε * δ lam := by ring
  -- assemble
  have hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (Φ (0, Y t)) t := by
    intro t _
    have h3 : HasDerivAt (fun t : ℝ => t - κ * t ^ 2 / 2) (1 - κ * t) t := by
      have := ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul κ).div_const 2))
      exact this.congr_deriv (by norm_num; ring)
    have h4 : HasDerivAt (fun t : ℝ => 1 - κ * t) (P y 0 w 0) t := by
      have := ((hasDerivAt_id t).const_mul κ).const_sub 1
      exact this.congr_deriv (by simp [hκdef])
    have := (hasDerivAt_const t y).prodMk ((hasDerivAt_const t w).prodMk (h3.prodMk h4))
    convert this using 1
    simp [hΦdef, hYdef, rescaledField]
  have key := jetCoeff_eq_zero_of_common_zero (l := 𝓝[>] (0 : ℝ)) (F := fun lam => Φ.curry lam)
    (Fh := fun lam => rescaledField Ah Ph lam) (F0 := fun ξ => Φ (0, ξ)) (K := K) (X := X)
    (Xh := Xh) (M := fun t => partialD Φ (0, Y t)) (δ := δ) (τ := τ) (C := C) (K' := K')
    (T := T) (κ := κ) (r := r) (k := k) (by omega) (y := y) (w := w) (ρ0 := 1) one_pos hCn hK'
    hκ0 hT (hlip.filter_mono hle) hY
    (fun ε hε => (hFY ε hε).filter_mono hle) hδpos hδ0 hFF
    (fun ε hε => by
      obtain ⟨ρ, hρ, h⟩ := hlin ε hε
      exact ⟨ρ, hρ, h.filter_mono hle⟩) hforce hM
    (fun t u U => partialD_rescaledField_zero hA hP (Y t) u U)
    hX hXh
    (by filter_upwards [hX] with lam hl t ht using hasDerivAt_depth (hl.2 t ht)) hτ
  rw [hr] at key
  have : 2 * Q y 0 w 0 = 0 := by
    rcases div_eq_zero_iff.mp key with h | h
    · exact h
    · exact absurd h hk0
  linarith

end MathlibExt.Analysis.ODE.RescaledJetStep
