/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform linearization of a C¹ family of fields along a compact curve

Piece J3a of the boundary jet determination (BR2 rung J). Let `Φ : ℝ × E → E` be `C¹` on a
finite-dimensional space, read as a family of fields `ξ ↦ Φ (λ, ξ)`, and let `Y` be continuous on
`[0, T]`. Then, for `λ` near `0` and uniformly in `t ∈ [0, T]`:

* the fields are `K`-Lipschitz on the unit balls around `Y t` (`exists_lipschitzOnWith_tube`);
* `Φ (λ, Y t) → Φ (0, Y t)` (`eventually_norm_sub_le_along`);
* they are strictly differentiable near `Y t` with the derivative `partialD Φ (0, Y t)` of the
  limit field (`eventually_linearization`), and that derivative is bounded on `[0, T]`.

These are the field hypotheses `hlip`, `hFY`, `hlin`, `hM` of the abstract jet step
(`MathlibExt.Analysis.ODE.PerturbedFirstZero.depth_response_eq_zero_of_common_zero`).

## Main results

* `partialD`: the derivative in `ξ`, `(fderiv ℝ Φ p).comp (inr ℝ ℝ E)`.
* `hasFDerivAt_partialD`: it is the derivative of `ξ ↦ Φ (λ, ξ)`.
* `exists_lipschitzOnWith_tube`, `eventually_norm_sub_le_along`, `eventually_linearization`,
  `exists_norm_partialD_le`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.UniformLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative in the second variable. -/
noncomputable def partialD (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- `partialD Φ (λ, ξ)` is the derivative of `ξ ↦ Φ (λ, ξ)`. -/
theorem hasFDerivAt_partialD {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) (lam : ℝ) (ξ : E) :
    HasFDerivAt (fun ξ => Φ (lam, ξ)) (partialD Φ (lam, ξ)) ξ :=
  ((hΦ.differentiable one_ne_zero) (lam, ξ)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right lam ξ)

/-- `partialD Φ` is continuous. -/
theorem continuous_partialD {Φ : ℝ × E → E} (hΦ : ContDiff ℝ 1 Φ) : Continuous (partialD Φ) :=
  (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E) |>.continuous.comp
    (hΦ.continuous_fderiv one_ne_zero)

/-- The compact parameter set `[-1, 1] × cthickening 1 (Y '' [0, T])`. -/
theorem isCompact_tubeSet [FiniteDimensional ℝ E] {Y : ℝ → E} {T : ℝ}
    (hY : ContinuousOn Y (Icc 0 T)) :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ cthickening 1 (Y '' Icc 0 T)) :=
  isCompact_Icc.prod ((isCompact_Icc.image_of_continuousOn hY).cthickening)

omit [NormedSpace ℝ E] in
/-- Points of the unit tube with `|λ| ≤ 1` lie in the compact parameter set. -/
theorem mem_tubeSet {Y : ℝ → E} {T lam : ℝ} {t : ℝ} {ξ : E} (ht : t ∈ Icc 0 T)
    (hlam : |lam| ≤ 1) (hξ : ξ ∈ closedBall (Y t) 1) :
    (lam, ξ) ∈ Icc (-1 : ℝ) 1 ×ˢ cthickening 1 (Y '' Icc 0 T) :=
  ⟨abs_le.mp hlam, closedBall_subset_cthickening (mem_image_of_mem Y ht) 1 hξ⟩

/-- **Uniform Lipschitz bound on tubes.** -/
theorem exists_lipschitzOnWith_tube [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ∃ K : NNReal, ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun ξ => Φ (lam, ξ)) (closedBall (Y t) 1) := by
  obtain ⟨B, hB⟩ := (isCompact_tubeSet hY).exists_bound_of_continuousOn
    (continuous_partialD hΦ).continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
  have h1 : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ 1 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with lam hl
    exact abs_le.mpr hl
  filter_upwards [h1] with lam hl t ht
  refine (convex_closedBall (Y t) 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (f' := fun ξ => partialD Φ (lam, ξ))
    (fun ξ _ => (hasFDerivAt_partialD hΦ lam ξ).hasFDerivWithinAt) ?_
  intro ξ hξ
  change (‖partialD Φ (lam, ξ)‖₊ : ℝ) ≤ max B 0
  rw [coe_nnNorm]
  exact (hB _ (mem_tubeSet ht hl hξ)).trans (le_max_left _ _)

/-- **Convergence along the curve.** `Φ (λ, Y t) → Φ (0, Y t)` uniformly in `t ∈ [0, T]`. -/
theorem eventually_norm_sub_le_along [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, ‖Φ (lam, Y t) - Φ (0, Y t)‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_tubeSet hY).uniformContinuousOn_of_continuous hΦ.continuous.continuousOn) ε hε
  filter_upwards [Ioo_mem_nhds (show -min δ 1 < 0 by simp [hδ]) (lt_min hδ one_pos)]
    with lam hl t ht
  have hl' : |lam| < min δ 1 := abs_lt.mpr hl
  have hY1 : Y t ∈ closedBall (Y t) 1 := mem_closedBall_self zero_le_one
  have hd : dist (lam, Y t) (0, Y t) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
    exact hl'.trans_le (min_le_left _ _)
  have := hU _ (mem_tubeSet ht (hl'.le.trans (min_le_right _ _)) hY1) _
    (mem_tubeSet ht (by simp) hY1) hd
  rw [dist_eq_norm] at this
  exact this.le

/-- **Uniform linearization.** Near `Y t`, `Φ (λ, ·)` is strictly differentiable with the
derivative `partialD Φ (0, Y t)` of the limit field, uniformly in `t` and small `λ`. -/
theorem eventually_linearization [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ∀ ε > 0, ∃ ρ > 0, ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ a ∈ closedBall (Y t) ρ,
      ∀ b ∈ closedBall (Y t) ρ,
        ‖Φ (lam, b) - Φ (lam, a) - partialD Φ (0, Y t) (b - a)‖ ≤ ε * ‖b - a‖ := by
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_tubeSet hY).uniformContinuousOn_of_continuous
      (continuous_partialD hΦ).continuousOn) ε hε
  set ρ := min (δ / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) one_pos
  refine ⟨ρ, hρ0, ?_⟩
  filter_upwards [Ioo_mem_nhds (show -ρ < 0 by linarith) hρ0] with lam hl t ht a ha b hb
  have hl' : |lam| < ρ := abs_lt.mpr hl
  have hY1 : Y t ∈ closedBall (Y t) 1 := mem_closedBall_self zero_le_one
  -- the derivative of `ξ ↦ Φ (λ, ξ) - D ξ` is within `ε` of zero on the ball
  have hderiv : ∀ ξ ∈ closedBall (Y t) ρ, HasFDerivWithinAt
      (fun ξ => Φ (lam, ξ) - partialD Φ (0, Y t) ξ)
      (partialD Φ (lam, ξ) - partialD Φ (0, Y t)) (closedBall (Y t) ρ) ξ := fun ξ _ =>
    ((hasFDerivAt_partialD hΦ lam ξ).sub (partialD Φ (0, Y t)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ ξ ∈ closedBall (Y t) ρ,
      ‖partialD Φ (lam, ξ) - partialD Φ (0, Y t)‖ ≤ ε := by
    intro ξ hξ
    have hξ1 : ξ ∈ closedBall (Y t) 1 := closedBall_subset_closedBall (min_le_right _ _) hξ
    have hd : dist (lam, ξ) (0, Y t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      have h2 : dist ξ (Y t) ≤ ρ := hξ
      refine max_lt (hl'.trans_le (min_le_left _ _) |>.trans (by linarith)) ?_
      linarith [min_le_left (δ / 2) 1]
    have := hU _ (mem_tubeSet ht (hl'.le.trans (min_le_right _ _)) hξ1) _
      (mem_tubeSet ht (by simp) hY1) hd
    rw [dist_eq_norm] at this
    exact this.le
  have key := (convex_closedBall (Y t) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound ha hb
  have hrw : (Φ (lam, b) - partialD Φ (0, Y t) b) - (Φ (lam, a) - partialD Φ (0, Y t) a) =
      Φ (lam, b) - Φ (lam, a) - partialD Φ (0, Y t) (b - a) := by
    rw [map_sub]; abel
  rw [hrw] at key
  exact key

/-- The limit derivative is bounded along the curve. -/
theorem exists_norm_partialD_le [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ t ∈ Icc 0 T, ‖partialD Φ (0, Y t)‖ ≤ K' := by
  obtain ⟨B, hB⟩ := (isCompact_tubeSet hY).exists_bound_of_continuousOn
    (continuous_partialD hΦ).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t ht =>
    (hB _ (mem_tubeSet ht (by simp) (mem_closedBall_self zero_le_one))).trans (le_max_left _ _)⟩

end MathlibExt.Analysis.ODE.UniformLinearization
