/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# First return times of converging trajectories

Let `u i` be a family of scalar curves (the depth of a rescaled geodesic) with `u i 0 = 0` and
derivative `U i`, converging uniformly on `[0, T]`, together with `U i`, to a limit `u₀`, `U₀`.
If `u₀` is positive on `(0, τ₀)`, takes negative values just after `τ₀`, and `U₀ 0 > 0`, then the
first positive zeros of `u i` converge to `τ₀`.

This is the step of the boundary jet determination (BR2 rung J) that turns uniform convergence
of the rescaled geodesics into convergence of the rescaled return times. The derivative is needed
only near `t = 0`, where `u i` and `u₀` both vanish and uniform closeness alone cannot rule out an
early zero.

## Main results

* `pos_of_hasDerivAt_pos`: a curve leaving `0` with positive derivative is positive just after.
* `tendsto_firstZero`: first positive zeros converge to the first positive zero of the limit.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE.FirstZeroLimit

/-- A curve with `u 0 = 0` and positive derivative on `[0, s]` is positive on `(0, s]`. -/
theorem pos_of_hasDerivAt_pos {u U : ℝ → ℝ} {s : ℝ} (h0 : u 0 = 0)
    (hd : ∀ t ∈ Icc 0 s, HasDerivAt u (U t) t) (hU : ∀ t ∈ Icc 0 s, 0 < U t) :
    ∀ t ∈ Ioc 0 s, 0 < u t := by
  intro t ht
  have hcont : ContinuousOn u (Icc 0 s) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn u (Icc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    exact hU x (Ioo_subset_Icc_self hx)
  have := hmono ⟨le_refl 0, ht.1.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  rwa [h0] at this

/-- **First zeros converge.** Uniform convergence of `(u i, U i)` to `(u₀, U₀)` on `[0, T]`, with
`u i 0 = 0`, `u i' = U i` on `[0, T]`, `U₀ 0 > 0`, `u₀ > 0` on `(0, τ₀)` and `u₀` negative at
points just after `τ₀`, forces the first positive zeros `τ i` of `u i` to converge to `τ₀`. -/
theorem tendsto_firstZero {ι : Type*} {l : Filter ι} {u U : ι → ℝ → ℝ} {u0 U0 : ℝ → ℝ}
    {τ : ι → ℝ} {τ0 T : ℝ} (hτ0 : 0 < τ0) (hT : τ0 < T)
    (hu0c : ContinuousOn u0 (Icc 0 T)) (hU0c : ContinuousOn U0 (Icc 0 T))
    (hU00 : 0 < U0 0) (hu0pos : ∀ t ∈ Ioo 0 τ0, 0 < u0 t)
    (hu0neg : ∀ ε > 0, ∃ t ∈ Ioo τ0 (τ0 + ε), t ≤ T ∧ u0 t < 0)
    (hconv : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, |u i t - u0 t| ≤ ε ∧ |U i t - U0 t| ≤ ε)
    (hsol : ∀ᶠ i in l, u i 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (u i) (U i t) t)
    (hτ : ∀ᶠ i in l, 0 < τ i ∧ u i (τ i) = 0 ∧ ∀ t ∈ Ioo 0 (τ i), 0 < u i t) :
    Tendsto τ l (𝓝 τ0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- upper side: a negative value of `u₀` just after `τ₀`
  obtain ⟨t1, ht1, ht1T, hneg⟩ := hu0neg ε hε
  -- lower side: positivity of `u i` on `(0, a]` with `a` close to `τ₀`
  set a : ℝ := max (τ0 - ε / 2) (τ0 / 2) with ha
  have ha0 : 0 < a := lt_max_of_lt_right (by linarith)
  have haτ : a < τ0 := max_lt (by linarith) (by linarith)
  have haε : τ0 - ε < a := lt_max_of_lt_left (by linarith)
  -- near `0`, `U₀ > U₀ 0 / 2`
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, by linarith⟩
  obtain ⟨s, hs, hsU⟩ := Metric.continuousWithinAt_iff.mp (hU0c 0 h0T) (U0 0 / 2)
    (by linarith)
  set s' : ℝ := min (s / 2) a with hs'
  have hs'0 : 0 < s' := lt_min (by linarith) ha0
  have hs'a : s' ≤ a := min_le_right _ _
  have hU0s : ∀ t ∈ Icc 0 s', U0 0 / 2 < U0 t := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, by linarith [ht.2, min_le_right (s / 2) a]⟩
    have hd : dist t 0 < s := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (s / 2) a]
    have := hsU htT hd
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (U0 t - U0 0)]
  -- on `[s', a]`, `u₀` has a positive minimum
  have hsub : Icc s' a ⊆ Ioo 0 τ0 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs'a)
    (hu0c.mono (fun t ht => ⟨(hsub ht).1.le, by linarith [(hsub ht).2]⟩))
  set m : ℝ := u0 tm with hm
  have hm0 : 0 < m := hu0pos tm (hsub htm)
  have hneg' : 0 < -u0 t1 / 2 := by linarith
  filter_upwards [hconv (U0 0 / 4) (by linarith), hconv (m / 2) (by linarith),
    hconv (-u0 t1 / 2) hneg', hsol, hτ] with i hU hu hu1 hsi hτi
  obtain ⟨hτpos, hτz, hτfirst⟩ := hτi
  have ht1I : t1 ∈ Icc 0 T := ⟨by linarith [ht1.1], ht1T⟩
  -- `u i t1 < 0`, so `τ i ≤ t1`
  have hut1 : u i t1 < 0 := by
    have := (hu1 t1 ht1I).1
    linarith [le_abs_self (u i t1 - u0 t1)]
  have hτle : τ i ≤ t1 := by
    by_contra h
    push Not at h
    have := hτfirst t1 ⟨by linarith [ht1.1], h⟩
    linarith
  -- `u i > 0` on `(0, a]`, so `a < τ i`
  have hpos1 : ∀ t ∈ Ioc 0 s', 0 < u i t := by
    refine pos_of_hasDerivAt_pos hsi.1 (fun t ht => hsi.2 t ⟨ht.1, by linarith [ht.2]⟩) ?_
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
    have h1 := (hU t htT).2
    have h2 := hU0s t ht
    linarith [neg_abs_le (U i t - U0 t)]
  have hpos2 : ∀ t ∈ Icc s' a, 0 < u i t := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨(hsub ht).1.le, by linarith [(hsub ht).2]⟩
    have h1 := (hu t htT).1
    have h2 : m ≤ u0 t := hmin ht
    linarith [neg_abs_le (u i t - u0 t)]
  have hlt : a < τ i := by
    by_contra h
    push Not at h
    have : 0 < u i (τ i) := by
      by_cases hc : τ i ≤ s'
      · exact hpos1 _ ⟨hτpos, hc⟩
      · exact hpos2 _ ⟨(not_le.mp hc).le, h⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht1.2]

end MathlibExt.Analysis.ODE.FirstZeroLimit
