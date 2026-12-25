/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.TubeExistence

/-!
# The base case of the jet step: the first normal derivative

Piece J3d of the boundary jet determination (BR2 rung J).

For `k = 1` the perturbation `(A + B, P + Q)` changes the limit system itself: the rescaled
solutions of `(A, P)` and of `(A + B, P + Q)` from `(y, w, 0, 1)` converge to the parabolas with
curvatures `κ = -P(y, 0, w, 0)` and `κ̂ = κ - Q(y, 0, w, 0)`. The first return times of the base
system tend to `2/κ` (`tendsto_firstZero`), so if the perturbed depth vanishes at the same times,
then `2/κ - κ̂ (2/κ)²/2 = 0`, that is `κ̂ = κ` and `Q(y, 0, w, 0) = 0` (`jetCoeff_eq_zero_base`).

For geodesics of `dx₃² + h` this is the statement that equal return times determine the second
fundamental form `-½ ∂₃h(y, 0)(w, w)` of the boundary.

## Main results

* `eventually_abs_sub_parabola_le`: the depth and the depth velocity of every rescaled solution
  from `(y, w, 0, 1)` converge uniformly on `[0, T]` to those of the parabola.
* `jetCoeff_eq_zero_base`: equal return times ⇒ `Q(y, 0, w, 0) = 0`, for `B`, `Q` of class `C¹`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.BaseJetStep

open MathlibExt.Analysis.ODE.UniformLinearization MathlibExt.Analysis.ODE.PerturbedFirstZero
  MathlibExt.Analysis.ODE.FirstZeroLimit MathlibExt.Analysis.ODE.RescaledSecondOrder
  MathlibExt.Analysis.ODE.RescaledJetStep MathlibExt.Analysis.ODE.ParabolicJetStep
  MathlibExt.Analysis.ODE.TubeExistence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rescaled solutions from `(y, w, 0, 1)` converge uniformly on `[0, T]` to the parabola, in the
depth and in the depth velocity. No convexity is needed. -/
theorem eventually_abs_sub_parabola_le [FiniteDimensional ℝ V]
    {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ} {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) {X : ℝ → ℝ → V × V × ℝ × ℝ}
    (hX : ∀ᶠ lam in 𝓝[>] (0 : ℝ), X lam 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (X lam) (rescaledField A P lam (X lam t)) t) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      |(X lam t).2.2.1 - (t - -P y 0 w 0 * t ^ 2 / 2)| ≤ ε ∧
        |(X lam t).2.2.2 - (1 - -P y 0 w 0 * t)| ≤ ε := by
  set Φ := fun p : ℝ × (V × V × ℝ × ℝ) => rescaledField A P p.1 p.2 with hΦdef
  have hΦ : ContDiff ℝ 1 Φ := contDiff_rescaledField hA hP
  set Y : ℝ → V × V × ℝ × ℝ :=
    fun t => (y, w, t - -P y 0 w 0 * t ^ 2 / 2, 1 - -P y 0 w 0 * t) with hYdef
  have hYc : ContinuousOn Y (Icc 0 T) := by
    have : Continuous Y := by simp only [hYdef]; fun_prop
    exact this.continuousOn
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  obtain ⟨K, hlip⟩ := exists_lipschitzOnWith_tube hΦ hYc
  have hclose := eventually_norm_sub_le_of_tube (l := 𝓝[>] (0 : ℝ))
    (F := fun lam ξ => Φ (lam, ξ)) (Φ := fun lam ξ => Φ (lam, ξ)) (F0 := fun ξ => Φ (0, ξ))
    (X := X) (Y := Y) (ρ0 := 1) one_pos (hlip.filter_mono hle)
    (fun ε hε => (eventually_norm_sub_le_along hΦ hYc ε hε).filter_mono hle)
    (fun ε hε => Eventually.of_forall fun lam t _ ξ _ => by simp [hε.le])
    (by
      filter_upwards [hX] with lam hl
      exact ⟨by rw [hl.1]; simp [hYdef], hl.2⟩)
    (fun t _ => hasDerivAt_parabola A P y w t)
  intro ε hε
  filter_upwards [hclose ε hε] with lam hl t ht
  have h2 := norm_prod_le_iff.mp (norm_prod_le_iff.mp (norm_prod_le_iff.mp (hl t ht)).2).2
  simpa [hYdef, Real.norm_eq_abs] using h2

/-- **The base case `k = 1`.** Let `A`, `B`, `P`, `Q` be `C¹`, `P(y, 0, w, 0) = -κ < 0` and
`T > 2/κ`. If, for all small `λ > 0`, the rescaled solutions of `(A, P)` and `(A + B, P + Q)` from
`(y, w, 0, 1)` exist on `[0, T]` and the perturbed depth vanishes at a first return time of the
base depth, then `Q(y, 0, w, 0) = 0`. -/
theorem jetCoeff_eq_zero_base [FiniteDimensional ℝ V]
    {A B : V → ℝ → V → ℝ → V} {P Q : V → ℝ → V → ℝ → ℝ} {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (hB : ContDiff ℝ 1 (unc4 B))
    (hQ : ContDiff ℝ 1 (unc4 Q)) (hκ : P y 0 w 0 < 0) (hT : 2 / (-P y 0 w 0) < T)
    {X Xh : ℝ → ℝ → V × V × ℝ × ℝ} {τ : ℝ → ℝ}
    (hX : ∀ᶠ lam in 𝓝[>] (0 : ℝ), X lam 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (X lam) (rescaledField A P lam (X lam t)) t)
    (hXh : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Xh lam 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (Xh lam)
        (rescaledField (fun a x b v => A a x b v + B a x b v)
          (fun a x b v => P a x b v + Q a x b v) lam (Xh lam t)) t)
    (hτ : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < τ lam ∧ (X lam (τ lam)).2.2.1 = 0 ∧
      (Xh lam (τ lam)).2.2.1 = 0 ∧ ∀ t ∈ Ioo 0 (τ lam), 0 < (X lam t).2.2.1) :
    Q y 0 w 0 = 0 := by
  have hκ0 : 0 < -P y 0 w 0 := by linarith
  have hκne : -P y 0 w 0 ≠ 0 := hκ0.ne'
  have hτ0 : 0 < 2 / (-P y 0 w 0) := by positivity
  have hAB : ContDiff ℝ 1 (unc4 fun a x b v => A a x b v + B a x b v) := hA.add hB
  have hPQ : ContDiff ℝ 1 (unc4 fun a x b v => P a x b v + Q a x b v) := hP.add hQ
  have hc := eventually_abs_sub_parabola_le hA hP hX
  have hch := eventually_abs_sub_parabola_le hAB hPQ hXh
  -- the first return times of the base system tend to `2/κ`
  have htend : Tendsto τ (𝓝[>] 0) (𝓝 (2 / (-P y 0 w 0))) := by
    refine tendsto_firstZero (u := fun lam t => (X lam t).2.2.1)
      (U := fun lam t => (X lam t).2.2.2) (u0 := fun t => t - -P y 0 w 0 * t ^ 2 / 2)
      (U0 := fun t => 1 - -P y 0 w 0 * t) hτ0 hT (by fun_prop) (by fun_prop) (by simp)
      (fun t ht => parabola_pos hκ0 ht) ?_ hc ?_ ?_
    · intro ε hε
      refine ⟨min (2 / (-P y 0 w 0) + ε / 2) T,
        ⟨lt_min (by linarith) hT, (min_le_left _ _).trans_lt (by linarith)⟩, min_le_right _ _,
        parabola_neg hκ0 (lt_min (by linarith) hT)⟩
    · filter_upwards [hX] with lam hl
      exact ⟨by simp [hl.1], fun t ht => hasDerivAt_depth (hl.2 t ht)⟩
    · filter_upwards [hτ] with lam hl using ⟨hl.1, hl.2.1, hl.2.2.2⟩
  -- the perturbed parabola vanishes at `2/κ`
  have hlim0 : Tendsto (fun lam => τ lam - -(P y 0 w 0 + Q y 0 w 0) * τ lam ^ 2 / 2) (𝓝[>] 0)
      (𝓝 (2 / (-P y 0 w 0) - -(P y 0 w 0 + Q y 0 w 0) * (2 / (-P y 0 w 0)) ^ 2 / 2)) :=
    htend.sub (((htend.pow 2).const_mul _).div_const 2)
  have hlim1 : Tendsto (fun lam => τ lam - -(P y 0 w 0 + Q y 0 w 0) * τ lam ^ 2 / 2) (𝓝[>] 0)
      (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hτT : ∀ᶠ lam in 𝓝[>] (0 : ℝ), τ lam < T := htend.eventually (gt_mem_nhds hT)
    filter_upwards [hch (ε / 2) (by linarith), hτ, hτT] with lam hl hτl hTl
    have h := (hl (τ lam) ⟨hτl.1.le, hTl.le⟩).1
    rw [hτl.2.2.1, zero_sub, abs_neg] at h
    rw [Real.dist_eq, sub_zero]
    linarith
  have heq := tendsto_nhds_unique hlim0 hlim1
  have hfac : 2 / (-P y 0 w 0) - -(P y 0 w 0 + Q y 0 w 0) * (2 / (-P y 0 w 0)) ^ 2 / 2 =
      2 / (-P y 0 w 0) * (Q y 0 w 0 / (-P y 0 w 0)) := by
    field_simp; ring
  rw [hfac] at heq
  rcases mul_eq_zero.mp heq with h | h
  · exact absurd h hτ0.ne'
  · rcases div_eq_zero_iff.mp h with h | h
    · linarith
    · exact absurd h hκne

end MathlibExt.Analysis.ODE.BaseJetStep
