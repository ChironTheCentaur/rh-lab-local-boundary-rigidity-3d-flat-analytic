/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# The vertical lens condition from equal boundary distances (AH104, rung 2d-5)

`gaugeMap_eq_self` (in `SemigeodesicGauge3D`) shows that the semigeodesic gauge `ψ` is the
identity off the perturbation, given the named `VerticalLensAgree` at the top height `b`: the
`g`-geodesic shot upward from the foot of `x` reaches height `b` at the same point, with the same
covector and at the same time as the `g₀`-line. Here that hypothesis is derived from the boundary
distance function on the cube `Q_L = (-L/2, L/2)³`, with `c = -L/2` (bottom face) and `b = L/2`
(top face).

## Main results
* `metricExitPoint_eq_of_boundaryDist_eq_tangential`: under equal boundary distances, minimizing
  `g₂`-chords and first variation for both metrics, two inward unit data at the same boundary point
  with the same tangential components have the same **exit point** (the travel-time statement
  `unitTravelTime_eq_of_boundaryDist_eq_tangential` is in `MetricBoundaryDistance3D`).
* `verticalLensAgree_of_boundaryDist_eq`: if `g = G⁻¹` is simple on an open `U ⊇ closure Q_L`,
  cube-convex, non-trapping with minimizing chords, `G = g₀⁻¹` on `∂Q_L`, and `d_g = d_{g₀}` on
  `∂Q_L × ∂Q_L`, where `g₀ = e^{2m(x₀)}δ` is non-trapping with minimizing chords and first
  variation, then `VerticalLensAgree` holds at every `x` with `|x_j| < L/2` (`j ≠ 0`).
* `gaugeMap_eq_self_of_boundaryDist_eq`: with `gaugeMap_eq_self`, `ψ = id` off a closed,
  vertically convex `K₀` outside which `g = g₀`, for every such `x` with `|x₀| ≤ L/2`.

Proof of the second: the `g₀`-line from the foot `x̄` (bottom face) to the top point `p` has travel
time `τ(b)`. Equal distances give the same exit point `p` and the same travel time for `g`, both for
the upward datum at `x̄` and for the downward datum at `p`. Shooting back from `x̄` along the
reversed downward `g`-chord gives a polar covector `ζ` with `exp_{x̄} ζ = p` and final covector
`e^{m(b)} e₀`; the upward `g`-chord gives `τ(b) e^{m(c)} e₀` with `exp_{x̄} = p` too. Injectivity of
`exp_{x̄}` on its polar domain (simplicity) identifies the two, so the upward geodesic arrives with
covector `e^{m(b)} e₀`.

Only the flat background `m = 0` is known in this repository to satisfy the cube hypotheses
(`isMetricCubeConvex_flat`); the tilt `e^{2εx₀}δ` is not cube-convex.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## Equal boundary distances give equal exit points -/

section Exit

variable {d : ℕ}

/-- **Equal boundary distances give the same exit point** (tangential form). Under equal boundary
distances, minimizing `g₂`-chords and the boundary first variation for both metrics, an inward
unit datum `q` of `G₁` and an inward unit datum `q'` of `G₂` at the same boundary point with the
same tangential components leave the cube at the same point. -/
theorem metricExitPoint_eq_of_boundaryDist_eq_tangential (hd : 0 < d)
    {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g₁ g₂ : AnisoMatR d}
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hmin₂ : MetricChordsMinimize hG₂ hR g₂ L)
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p')
    {q q' : Phase d} (hq : q ∈ unitInflow (G := G₁) L) (hq' : q' ∈ unitInflow (G := G₂) L)
    (hx : q'.1 = q.1)
    (htan : ∀ i s, q.1 ∈ openFace L i s → ∀ j, j ≠ i → q'.2 j = q.2 j) :
    metricExitPoint hG₁ hR L q = metricExitPoint hG₂ hR L q' := by
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hfr : q.1 ∈ frontier (openCube d L) := openFace_subset_frontier hL i s hface
  have htan' := htan i s hface
  set y₂ := metricExitPoint hG₂ hR L q'
  have hy₂ : y₂ ∈ frontier (openCube d L) := metricExitPoint_mem_frontier hG₂ hR hL hNT₂ hq'
  have hne : y₂ ≠ q.1 := by
    intro hyx
    have hpos := travelTimeH_pos (contDiff_metricHam hG₂.smooth) hR (isCoerciveOn_metricHam hG₂ R)
      hL hRL (by norm_num) (by norm_num) hNT₂ hq'
    have h1 := metricTravelTime_eq_riemDist hG₂ hR hd hL hRL hg₂ hNT₂ hmin₂ hq'
    change 0 < metricTravelTime hG₂ hR L q' at hpos
    rw [show metricExitPoint hG₂ hR L q' = q'.1 by rw [hx]; exact hyx] at h1
    have h0 := riemDist_self_le (hx ▸ hfr) (g := g₂)
    linarith
  have hp₂ := hfv₂.exit_partials q' hq' i s (hx ▸ hface)
  have hp₁ : HasFacePartials g₁ L i q.1 y₂ (-q.2) := by
    intro j hj
    have h2 := hp₂ j hj
    rw [hx] at h2
    simp only [PiLp.neg_apply, htan' j hj] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_openFace hface hj] with h hh
    exact hdist _ (openFace_subset_frontier hL i s hh) _ hy₂
  obtain ⟨η, hηE, hηtan, hcase⟩ := hfv₁.partials_exit i s q.1 hface y₂ hy₂ hne (-q.2) hp₁
  have hE' : metricHam G₁ (q.1, q.2) = 1 / 2 := le_antisymm hE.2 hE.1
  have hin : faceSign s * (G₁ q.1 q.2) i < 0 := by rwa [momGrad_metricHam hG₁] at hinw
  have hηt : ∀ j, j ≠ i → η j = q.2 j := fun j hj => by
    have := hηtan j hj; simp only [PiLp.neg_apply] at this; linarith
  have hηin : faceSign s * (G₁ q.1 η) i < 0 ∨ (G₁ q.1 η) i = 0 := by
    rcases hcase with ⟨⟨⟨i', s', hface', hinw'⟩, -⟩, -⟩ | h
    · obtain ⟨rfl, rfl⟩ := openFace_unique hL hface hface'
      left; rwa [momGrad_metricHam hG₁] at hinw'
    · exact Or.inr h
  have hηeq : η = q.2 := eq_of_tangential_eq hG₁ hE' hηE hηt hin hηin
  rcases hcase with ⟨-, h⟩ | h
  · rw [hηeq] at h; exact h
  · exfalso; rw [hηeq] at h; rw [h, mul_zero] at hin; exact lt_irrefl _ hin

/-- Membership in the unit inflow set depends on the cometric only at the base point. -/
lemma mem_unitInflow_of_eq {G G' : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    (hG' : IsCometric G') {L : ℝ} {q : Phase d} (h : G q.1 = G' q.1)
    (hq : q ∈ unitInflow (G := G') L) : q ∈ unitInflow (G := G) L := by
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hH : metricHam G q = metricHam G' q := by simp [metricHam, h]
  refine ⟨⟨i, s, hface, ?_⟩, by rwa [hH]⟩
  rw [momGrad_metricHam hG, h]
  rwa [momGrad_metricHam hG'] at hinw

end Exit

/-! ## The vertical lines in the cube -/

lemma linePoint_apply_ne (c : ℝ) (x : E3) (s : ℝ) {j : Fin 3} (hj : j ≠ 0) :
    linePoint c x s j = x j := by
  simp [linePoint, gaugeBase, e0_apply, hj]

lemma linePoint_start (c : ℝ) (x : E3) : linePoint c x c = gaugeBase c x := by
  simp [linePoint]

lemma heightCometric_apply (m : ℝ → ℝ) (z ξ : E3) :
    heightCometric m z ξ = Real.exp (-2 * m (z 0)) • ξ := by
  simp [heightCometric, conformalCometric]

lemma linePoint_mem_openCube {L : ℝ} {c b : ℝ} (hc : c = -(L / 2)) (hb : b = L / 2) {x : E3}
    (hx : ∀ j, j ≠ 0 → |x j| < L / 2) {s : ℝ} (hs : s ∈ Ioo c b) :
    linePoint c x s ∈ openCube 3 L := by
  intro j
  by_cases hj : j = 0
  · subst hj; rw [linePoint_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  · rw [linePoint_apply_ne c x s hj]; exact hx j hj

lemma linePoint_mem_closure {L : ℝ} (hL : 0 < L) {c b : ℝ} (hc : c = -(L / 2))
    (hb : b = L / 2) {x : E3} (hx : ∀ j, j ≠ 0 → |x j| < L / 2) {s : ℝ} (hs : s ∈ Icc c b) :
    linePoint c x s ∈ closure (openCube 3 L) := by
  refine mem_closure_openCube_of_abs_le ⟨0, fun j => by simp; linarith⟩ fun j => ?_
  by_cases hj : j = 0
  · subst hj; rw [linePoint_zero, abs_le]; constructor <;> linarith [hs.1, hs.2]
  · rw [linePoint_apply_ne c x s hj]; exact (hx j hj).le

lemma linePoint_mem_openFace_bot {L : ℝ} {c : ℝ} (hc : c = -(L / 2)) {x : E3}
    (hx : ∀ j, j ≠ 0 → |x j| < L / 2) : linePoint c x c ∈ openFace L 0 false := by
  refine ⟨by rw [linePoint_zero, hc]; simp [faceSign]; ring, fun j hj => ?_⟩
  rw [linePoint_apply_ne c x c hj]; exact hx j hj

lemma linePoint_mem_openFace_top {L : ℝ} (c : ℝ) {b : ℝ} (hb : b = L / 2) {x : E3}
    (hx : ∀ j, j ≠ 0 → |x j| < L / 2) : linePoint c x b ∈ openFace L 0 true := by
  refine ⟨by rw [linePoint_zero, hb]; simp [faceSign], fun j hj => ?_⟩
  rw [linePoint_apply_ne c x b hj]; exact hx j hj

/-! ## The vertical lens condition -/

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The vertical lens condition from equal boundary distances** (rung 2d-5). Let `g = G⁻¹` be
simple on an open `U ⊇ closure Q_L`, cube-convex, non-trapping, with minimizing chords; let
`g₀ = e^{2m(x₀)}δ` be non-trapping with minimizing chords and the boundary first variation; let
`G = g₀⁻¹` on `∂Q_L` and `d_g = d_{g₀}` on `∂Q_L × ∂Q_L`. Then for every `x` with `|x_j| < L/2`
(`j ≠ 0`), the `g`-geodesic shot upward from the foot of `x` on the bottom face reaches the top
face at time `τ(L/2)`, at the point and with the covector of the `g₀`-line. -/
theorem verticalLensAgree_of_boundaryDist_eq {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R) {g g₀ : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (heightCometric m x v).ofLp = v.ofLp)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    (hNT₀ : IsNonTrappingBandMetric (isCometric_height hm) hR L (1 / 2) (1 / 2))
    (hmin : MetricChordsMinimize hG hR g L)
    (hmin₀ : MetricChordsMinimize (isCometric_height hm) hR g₀ L)
    {U : Set E3} (hU : IsMetricSimpleOn hG hR U) (hQU : closure (openCube 3 L) ⊆ U)
    (hconv : IsMetricCubeConvex hG hR L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_height hm) hR g₀ L)
    (hGb : ∀ z ∈ frontier (openCube 3 L), G z = heightCometric m z)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g p p' = riemDist (closure (openCube 3 L)) g₀ p p')
    {x : E3} (hx : ∀ j, j ≠ 0 → |x j| < L / 2) :
    VerticalLensAgree hG hR m (-(L / 2)) (L / 2) x := by
  set c := -(L / 2) with hc
  set b := L / 2 with hb
  have hG₀ := isCometric_height hm
  set G₀ := heightCometric m with hG₀def
  have hfv := hasBoundaryFirstVariation_of_simple hG hR hL hRL hNT hU hQU hconv hg
  have hd : (0 : ℕ) < 3 := by norm_num
  have hcb : c < b := by rw [hc, hb]; linarith
  -- the time function
  have hτd : ∀ s, HasDerivAt (gaugeTime m c) (Real.exp (m s)) s := fun s =>
    (hasStrictDerivAt_gaugeTime hm.continuous c s).hasDerivAt
  have hτmono : StrictMono (gaugeTime m c) :=
    strictMono_of_hasDerivAt_pos hτd fun s => Real.exp_pos _
  have hτc : gaugeTime m c c = 0 := by simp [gaugeTime]
  set τ₀ := gaugeTime m c b with hτ₀def
  have hτ₀ : 0 < τ₀ := by have := hτmono hcb; rwa [hτc] at this
  -- the points
  set foot := linePoint c x c with hfootdef
  set p := linePoint c x b with hpdef
  have hfoot : foot ∈ openFace L 0 false := linePoint_mem_openFace_bot hc hx
  have hp : p ∈ openFace L 0 true := linePoint_mem_openFace_top c hb hx
  have hfootF := openFace_subset_frontier hL 0 false hfoot
  have hpF := openFace_subset_frontier hL 0 true hp
  have hfootO : foot ∉ openCube 3 L := not_mem_openCube_of_mem_openFace hfoot
  have hpO : p ∉ openCube 3 L := not_mem_openCube_of_mem_openFace hp
  -- the `g₀`-line
  set q := gaugeDatum m c x with hqdef
  have hq1 : q = (foot, Real.exp (m c) • e0) := by
    rw [hqdef, ← lineDatum_start]; rfl
  have hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R := fun s hs => by
    have := norm_le_of_mem_closure_openCube hd (linePoint_mem_closure hL hc hb hx hs)
    push_cast at this
    linarith [show Real.sqrt 3 * (L / 2) = Real.sqrt 3 * L / 2 by ring]
  have hline : ∀ s ∈ Icc c b, metricFlow hG₀ hR (gaugeTime m c s) q = lineDatum m c x s :=
    fun s hs => by
    have h := metricFlow_lineDatum hG₀ hR hm hs.1 (fun _ _ => EventuallyEq.rfl)
      (fun t ht => hball t ⟨ht.1, ht.2.trans hs.2⟩)
    rwa [hτc, sub_zero, lineDatum_start] at h
  have hτcont : ContinuousOn (gaugeTime m c) (Icc c b) :=
    (fun s _ => (hτd s).continuousAt.continuousWithinAt)
  have hinside : ∀ t ∈ Ioo 0 τ₀, (metricFlow hG₀ hR t q).1 ∈ openCube 3 L := by
    intro t ht
    rw [← hτc] at ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hcb.le hτcont ht
    rw [hline s (Ioo_subset_Icc_self hs)]
    exact linePoint_mem_openCube hc hb hx hs
  have hlineb : metricFlow hG₀ hR τ₀ q = lineDatum m c x b := hline b ⟨hcb.le, le_rfl⟩
  have htrav₀ : metricTravelTime hG₀ hR L q = τ₀ :=
    metricTravelTime_eq_of_inside hG₀ hR hτ₀ hinside (by rw [hlineb]; exact hpO)
  have hexit₀ : metricExitPoint hG₀ hR L q = p := by
    rw [metricExitPoint, htrav₀, hlineb]; rfl
  -- unit inflow data
  have hqin₀ : q ∈ unitInflow (G := G₀) L := by
    refine ⟨⟨0, false, by rw [hq1]; exact hfoot, ?_⟩, ?_⟩
    · rw [momGrad_metricHam hG₀, hq1]
      simp only [hG₀def, heightCometric_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, faceSign]
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_one]
      have := Real.exp_pos (-2 * m (foot 0)); have := Real.exp_pos (m c)
      nlinarith
    · rw [hqdef, ← lineDatum_start, metricHam_lineDatum rfl]; norm_num
  have hqin : q ∈ unitInflow (G := G) L :=
    mem_unitInflow_of_eq hG hG₀ (by rw [hq1]; exact hGb foot hfootF) hqin₀
  set r₀ : P3 := velFlip (lineDatum m c x b) with hr₀def
  have hr₀1 : r₀ = (p, -(Real.exp (m b) • e0)) := rfl
  have hrev₀ : ∀ t, metricFlow hG₀ hR t r₀ = velFlip (metricFlow hG₀ hR (τ₀ - t) q) := by
    intro t; rw [hr₀def, ← hlineb]; exact metricFlow_reverse hG₀ hR τ₀ t q
  have hr₀in₀ : r₀ ∈ unitInflow (G := G₀) L := by
    refine ⟨⟨0, true, by rw [hr₀1]; exact hp, ?_⟩, ?_⟩
    · rw [momGrad_metricHam hG₀, hr₀1]
      simp only [hG₀def, heightCometric_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        e0_apply, faceSign, ite_true, one_mul, mul_one, map_neg]
      have := Real.exp_pos (-2 * m (p 0)); have := Real.exp_pos (m b)
      nlinarith
    · rw [hr₀def, metricHam_velFlip, metricHam_lineDatum rfl]; norm_num
  have hr₀in : r₀ ∈ unitInflow (G := G) L :=
    mem_unitInflow_of_eq hG hG₀ (by rw [hr₀1]; exact hGb p hpF) hr₀in₀
  have hexitr₀ : metricExitPoint hG₀ hR L r₀ = foot := by
    have hin : ∀ t ∈ Ioo 0 τ₀, (metricFlow hG₀ hR t r₀).1 ∈ openCube 3 L := fun t ht => by
      rw [hrev₀]; exact hinside _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hend : (metricFlow hG₀ hR τ₀ r₀).1 = foot := by
      rw [hrev₀, sub_self, metricFlow_zero, hq1]; rfl
    have htr := metricTravelTime_eq_of_inside hG₀ hR hτ₀ hin (by rw [hend]; exact hfootO)
    rw [metricExitPoint, htr, hend]
  -- equal distances: the same exit points and travel time for `g`
  have hexit : metricExitPoint hG hR L q = p := by
    rw [← hexit₀]
    exact metricExitPoint_eq_of_boundaryDist_eq_tangential hd hG hG₀ hR hL hRL hg₀ hNT₀ hmin₀
      hfv hfv₀ hdist hqin hqin₀ rfl (fun _ _ _ _ _ => rfl)
  have hexitr : metricExitPoint hG hR L r₀ = foot := by
    rw [← hexitr₀]
    exact metricExitPoint_eq_of_boundaryDist_eq_tangential hd hG hG₀ hR hL hRL hg₀ hNT₀ hmin₀
      hfv hfv₀ hdist hr₀in hr₀in₀ rfl (fun _ _ _ _ _ => rfl)
  have htrav : metricTravelTime hG hR L q = τ₀ := by
    rw [← htrav₀]
    exact unitTravelTime_eq_of_boundaryDist_eq_tangential hd hG hG₀ hR hL hRL hg hg₀ hNT hNT₀
      hmin hmin₀ hfv hfv₀ hdist hqin hqin₀ rfl (fun _ _ _ _ _ => rfl)
  -- the reversed downward chord: a polar covector at the foot
  obtain ⟨hζr, hexpr, hendr⟩ := exitCovector_mem_polarDomain hG hR hL hRL hNT hQU hr₀in
  rw [hexitr] at hζr hexpr hendr
  set ζr := metricTravelTime hG hR L r₀ • -(metricFlow hG hR (metricTravelTime hG hR L r₀) r₀).2
  -- the upward chord: another polar covector at the foot
  have hE : metricHam G (foot, Real.exp (m c) • e0) = 1 / 2 := by
    rw [← hq1]; exact le_antisymm hqin.2.2 hqin.2.1
  have hN1 := metricNorm_eq_one (G := G) hE
  have hD1 := metricDir_eq_self (G := G) hE
  set ζq := τ₀ • (Real.exp (m c) • e0) with hζqdef
  have hNq : metricNorm G foot ζq = τ₀ := by rw [metricNorm_smul _ _ hτ₀.le, hN1, mul_one]
  have hDq : metricDir G foot ζq = Real.exp (m c) • e0 := by rw [metricDir_smul hG _ _ hτ₀, hD1]
  have hexpq : metricExp hG hR foot ζq = p := by
    rw [metricExp, hNq, hDq, ← hq1, ← htrav]; exact hexit
  have hζq : ζq ∈ metricPolarDomain hG hR foot U := by
    refine ⟨?_, fun s hs => ?_⟩
    · refine smul_ne_zero hτ₀.ne' (smul_ne_zero (Real.exp_pos _).ne' ?_)
      intro h; have := congrArg (fun v : E3 => v 0) h; simp [e0] at this
    · rw [smul_smul, metricExp_smul hG hR _ _ (mul_pos hs.1 hτ₀), hN1, hD1, mul_one, ← hq1]
      exact hQU (by
        have h' := metricChord_mem_closure hG hR hL hNT hqin (s := s) ⟨hs.1.le, hs.2⟩
        rwa [metricChord, htrav, mul_comm] at h')
  have hfootU : foot ∈ U := hQU (frontier_subset_closure hfootF)
  have heq : ζq = ζr :=
    (hU.bijOn foot hfootU).injOn hζq hζr (hexpq.trans hexpr.symm)
  -- conclusion
  have hfin : metricFlow hG hR τ₀ q =
      (metricExp hG hR foot ζq, metricEndCovector hG hR foot ζq) := by
    rw [metricExp, metricEndCovector, hNq, hDq, hq1]
  rw [VerticalLensAgree, ← hτ₀def, hfin, heq, hexpr, hendr, hr₀1]
  simp [lineDatum, hpdef]

/-- **The semigeodesic gauge is the identity off the perturbation, from equal boundary distances**
(rungs 2d-4 + 2d-5). Under the hypotheses of `verticalLensAgree_of_boundaryDist_eq`, if moreover
`G = g₀⁻¹` off a closed set `K₀` that is convex along the `x₀`-lines, then `ψ(x) = x` at every
`x ∉ K₀` of the cube's closed vertical extent with `|x_j| < L/2` (`j ≠ 0`). -/
theorem gaugeMap_eq_self_of_boundaryDist_eq {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R) {g g₀ : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (heightCometric m x v).ofLp = v.ofLp)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    (hNT₀ : IsNonTrappingBandMetric (isCometric_height hm) hR L (1 / 2) (1 / 2))
    (hmin : MetricChordsMinimize hG hR g L)
    (hmin₀ : MetricChordsMinimize (isCometric_height hm) hR g₀ L)
    {U : Set E3} (hU : IsMetricSimpleOn hG hR U) (hQU : closure (openCube 3 L) ⊆ U)
    (hconv : IsMetricCubeConvex hG hR L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_height hm) hR g₀ L)
    (hGb : ∀ z ∈ frontier (openCube 3 L), G z = heightCometric m z)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g p p' = riemDist (closure (openCube 3 L)) g₀ p p')
    {K₀ : Set E3} (hK₀ : IsClosed K₀) (hGK : ∀ z ∉ K₀, G z = heightCometric m z)
    (hvc : ∀ x : E3, ∀ s₁ s₂ s, s₁ ≤ s → s ≤ s₂ → linePoint (-(L / 2)) x s₁ ∈ K₀ →
      linePoint (-(L / 2)) x s₂ ∈ K₀ → linePoint (-(L / 2)) x s ∈ K₀)
    {x : E3} (hxK : x ∉ K₀) (hx0 : |x 0| ≤ L / 2) (hx : ∀ j, j ≠ 0 → |x j| < L / 2) :
    gaugeMap hG hR m (-(L / 2)) x = x := by
  have hlens := verticalLensAgree_of_boundaryDist_eq hG hR hm hL hRL hg hg₀ hNT hNT₀ hmin hmin₀
    hU hQU hconv hfv₀ hGb hdist hx
  have hball : ∀ s ∈ Icc (-(L / 2)) (L / 2), ‖linePoint (-(L / 2)) x s‖ ≤ R := fun s hs => by
    have := norm_le_of_mem_closure_openCube (by norm_num : (0 : ℕ) < 3)
      (linePoint_mem_closure hL rfl rfl hx hs)
    push_cast at this
    linarith [show Real.sqrt 3 * (L / 2) = Real.sqrt 3 * L / 2 by ring]
  rw [abs_le] at hx0
  exact gaugeMap_eq_self hG hR hm hK₀ hGK hvc hxK hx0.1 hx0.2 hball hlens

end MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

end
