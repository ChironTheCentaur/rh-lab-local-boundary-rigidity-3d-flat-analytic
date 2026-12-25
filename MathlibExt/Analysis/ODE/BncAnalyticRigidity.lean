/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncJetDetermination
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Local rigidity near a strictly convex boundary point for analytic boundary normal forms

Piece J3' of BR2 rung J. This is the classical consequence of boundary jet determination for
real-analytic metrics (Lassas–Sharafutdinov–Uhlmann 2003; Stefanov–Uhlmann); it is a known
result, formalized here, not a new one.

**Statement** (`eq_near_of_analytic_of_returnTimes`). Let `g = dx₃² + H` and `ĝ = dx₃² + Ĥ` be
metrics in boundary normal form on `V × ℝ` (`IsBncMetric`), `U ⊆ V` open, `y ∈ U`, and assume on
`U`: equal induced boundary metrics, strict convexity of the boundary for `g`, and agreeing return
times in every direction (`ReturnTimesAgree`). **Assume moreover, as a hypothesis on the metrics,
that the boundary normal forms `H` and `Ĥ` are real-analytic at `(y, 0)`.** Then `H = Ĥ` on a
neighbourhood of `(y, 0)` in `V × ℝ`: the two metrics coincide near the boundary point in their
boundary normal coordinates.

The analyticity of `H` is not derived from analyticity of the metric in other coordinates: that
would need analytic dependence of the normal exponential map, which Mathlib does not have. The
passage from a metric on a manifold to its boundary normal form, and the boundary-fixing
isometry `ψ = (bnc of ĝ)⁻¹ ∘ (bnc of g)`, are not formalized here.

## Main results

* `eventually_eq_zero_of_flat`: an analytic function of one real variable that is
  `x^n • (continuous)` for every `n` vanishes near `0`.
* `eq_near_of_analytic_of_returnTimes`: local rigidity in boundary normal form.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.ODE.BncAnalyticRigidity

open MathlibExt.Analysis.Calculus.HadamardDivision MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.ODE.BncJetDetermination

/-- An analytic function of one real variable that is `x^n` times a function continuous at `0`,
for every `n`, vanishes on a neighbourhood of `0`. -/
theorem eventually_eq_zero_of_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AnalyticAt ℝ g 0)
    (hflat : ∀ n : ℕ, ∃ G : ℝ → E, ContinuousAt G 0 ∧ ∀ x, g x = x ^ n • G x) :
    ∀ᶠ x in 𝓝 0, g x = 0 := by
  rw [← analyticOrderAt_eq_top]
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  obtain ⟨φ, hφa, hφ0, hφ⟩ := (hg.analyticOrderAt_eq_natCast (n := n)).mp hn.symm
  obtain ⟨G, hGc, hG⟩ := hflat (n + 1)
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), φ x = x • G x := by
    filter_upwards [nhdsWithin_le_nhds hφ, self_mem_nhdsWithin] with x hx hx0
    have hx0' : x ≠ 0 := hx0
    rw [hG x, sub_zero, pow_succ, mul_smul] at hx
    exact (smul_right_injective E (pow_ne_zero n hx0')) hx.symm
  have h1 : Tendsto φ (𝓝[≠] (0 : ℝ)) (𝓝 (φ 0)) :=
    hφa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => x • G x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => x • G x) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • G 0)) :=
      (continuousAt_id.smul hGc).tendsto
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact hφ0 (tendsto_nhds_unique h1 (h2.congr' (hev.mono fun x hx => hx.symm)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Local rigidity near a strictly convex boundary point, for boundary normal forms that are
real-analytic (a hypothesis on the metrics).** Under the hypotheses of
`jetCoeff_eq_zero_of_returnTimes` on an open set `U ∋ y`, if `H` and `Ĥ` are real-analytic at
`(y, 0)`, then `Ĥ = H` on `ball y r × (-r, r)` for some `r > 0`. -/
theorem eq_near_of_analytic_of_returnTimes {H Hh : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H)
    (hHh : IsBncMetric Hh) {U : Set V} (hU : IsOpen U) (h0 : ∀ a ∈ U, Hh a 0 = H a 0)
    (hconv : ∀ a ∈ U, ∀ w : V, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hlens : ∀ a ∈ U, ∀ w : V, w ≠ 0 → ReturnTimesAgree H Hh a w) {y : V} (hy : y ∈ U)
    (hHa : AnalyticAt ℝ (unc2 H) (y, 0)) (hHha : AnalyticAt ℝ (unc2 Hh) (y, 0)) :
    ∃ r > 0, ∀ a : V, dist a y < r → ∀ x : ℝ, |x| < r → Hh a x = H a x := by
  set Δ := unc2 Hh - unc2 H with hΔdef
  have hΔs : ContDiff ℝ (⊤ : ℕ∞) Δ := hHh.smooth.sub hH.smooth
  have hjets := jetCoeff_eq_zero_of_returnTimes hH hHh hU h0 hconv hlens
  have hΔa : AnalyticAt ℝ Δ (y, 0) := hHha.sub hHa
  obtain ⟨r1, hr1, hr1a⟩ := Metric.eventually_nhds_iff.mp hΔa.eventually_analyticAt
  obtain ⟨r2, hr2, hr2U⟩ := Metric.isOpen_iff.mp hU y hy
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  intro a ha x hx
  have haU : a ∈ U := hr2U (lt_of_lt_of_le ha (min_le_right _ _))
  set g : ℝ → (V →L[ℝ] V) := fun x => Δ (a, x) with hgdef
  have hpt : ∀ x : ℝ, |x| < min r1 r2 → AnalyticAt ℝ g x := by
    intro x hx
    have hd : dist ((a, x) : V × ℝ) (y, 0) < r1 := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (lt_of_lt_of_le ha (min_le_left _ _)) (lt_of_lt_of_le hx (min_le_left _ _))
    have hA := hr1a hd
    exact hA.comp (analyticAt_const.prod analyticAt_id)
  have hflat : ∀ n : ℕ, ∃ G : ℝ → (V →L[ℝ] V), ContinuousAt G 0 ∧ ∀ x, g x = x ^ n • G x := by
    intro n
    refine ⟨fun x => (hdiv^[n] Δ) (a, x), ?_, ?_⟩
    · exact ((contDiff_iterate_hdiv hΔs n).continuous.comp (by fun_prop)).continuousAt
    · intro x
      exact eq_pow_smul_of_jetCoeff hΔs (U := U) (k := n) (fun j _ => hjets j) a haU x
  have hev := eventually_eq_zero_of_flat (hpt 0 (by simpa using lt_min hr1 hr2)) hflat
  have hon : AnalyticOnNhd ℝ g (ball 0 (min r1 r2)) := by
    intro x hx
    apply hpt x
    simpa [Real.dist_eq] using hx
  have hEq := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 _).isPreconnected
    (mem_ball_self (lt_min hr1 hr2)) hev
  have hx' : x ∈ ball (0 : ℝ) (min r1 r2) := by simpa [Real.dist_eq] using hx
  have := hEq hx'
  simp only [hgdef, hΔdef, Pi.sub_apply, Pi.zero_apply, unc2, sub_eq_zero] at this
  exact this

end MathlibExt.Analysis.ODE.BncAnalyticRigidity
