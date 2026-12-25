/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricCrokeVolume3D
public import MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/-!
# Boundary Distances Determine Unit Travel Times (AH66H, rung G5b)

For a smooth cometric `G = g⁻¹` on `ℝ^d` and the cube `Q_L`, the **lens data** step of Michel's
argument: if two metrics have the same boundary distance function
`d_{g₁} = d_{g₂}` on `∂Q × ∂Q`, they have the same unit-speed travel time at every inward unit
boundary datum. The conclusion is exactly the travel-time hypothesis of Croke's corollary
`volume_eq_of_unitTravelTime_eq` (G5-unit), so the two compose into
`volume_eq_of_boundaryDist_eq`: equal boundary distances give equal Riemannian volume.

## What is proved and what is named
The argument uses three consequences of simplicity, each stated as a named hypothesis:
* boundary agreement `G₁ = G₂` on `∂Q` (as in Croke's corollary);
* `MetricChordsMinimize`: every unit inflow chord is no longer than the distance between its
  endpoints (then `τ(q) = d_g(q.1, exit q)`, `metricTravelTime_eq_riemDist`);
* `HasBoundaryFirstVariation`: the face partial derivatives of `x' ↦ d_g(x', y)` at a face point
  `x` are minus the tangential components of a unit covector at `x`, which is the inflow covector
  of the geodesic reaching `y` when `y` is an exit point, and in general is either such an inflow
  covector or tangent to the face. The tangent alternative keeps the hypothesis true for the flat
  cube, whose same-face boundary points are reached along the face.

Proved here, with no further hypotheses:
* `riemCurveLen_metricChord`: the `g`-length of a unit-speed inflow chord is its travel time;
* `eq_of_tangential_eq`: at a face point, a unit covector is determined by its tangential
  components among the inflow-or-tangent ones (the two roots of the energy quadric in the normal
  component have opposite normal velocity);
* `openFace_unique`: a point lies on at most one open face;
* `unitTravelTime_eq_of_boundaryDist_eq_tangential`: the gauge-free form, with no boundary
  agreement: inward unit data of `G₁` and `G₂` at the same point with the same tangential
  components have the same travel time;
* `unitTravelTime_eq_of_boundaryDist_eq` (with `G₁ = G₂` on `∂Q`) and
  `volume_eq_of_boundaryDist_eq` (composed with Croke's corollary).

Scope: this is the lens-data step feeding Croke's volume corollary. Boundary rigidity itself for
general simple metrics in dimension `≥ 3` (Michel's conjecture) is open and not claimed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## Faces -/

/-- A point lies on at most one open face of the cube. -/
lemma openFace_unique {L : ℝ} (hL : 0 < L) {x : Ed d} {i i' : Fin d} {s s' : Bool}
    (h : x ∈ openFace L i s) (h' : x ∈ openFace L i' s') : i = i' ∧ s = s' := by
  have hi : i = i' := by
    by_contra hne
    have h1 := h'.2 i hne
    rw [h.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_of_pos hL, abs_two] at h1
    exact lt_irrefl _ h1
  subst hi
  refine ⟨rfl, ?_⟩
  have h2 : faceSign s * L / 2 = faceSign s' * L / 2 := h.1.symm.trans h'.1
  have h3 : faceSign s = faceSign s' := by
    have := h2; field_simp at this; nlinarith [this]
  cases s <;> cases s'
  · rfl
  · exfalso; simp only [faceSign] at h3; norm_num at h3
  · exfalso; simp only [faceSign] at h3; norm_num at h3
  · rfl

/-! ## A unit covector is determined by its tangential part -/

/-- **Inflow covectors are determined by their tangential components.** At a point `x`, let `ξ`
and `η` be unit covectors (`½ ⟨·, G ·⟩ = 1/2`) with the same components off the normal
direction `i`. If `ξ` is strictly inflow for the face sign `s` and `η` is inflow or tangent,
then `η = ξ`. -/
theorem eq_of_tangential_eq {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {x ξ η : Ed d}
    {i : Fin d} {s : Bool} (hξ : metricHam G (x, ξ) = 1 / 2) (hη : metricHam G (x, η) = 1 / 2)
    (htan : ∀ j, j ≠ i → η j = ξ j) (hin : faceSign s * (G x ξ) i < 0)
    (hη' : faceSign s * (G x η) i < 0 ∨ (G x η) i = 0) : η = ξ := by
  set e : Ed d := EuclideanSpace.single i (1 : ℝ)
  set t : ℝ := η i - ξ i
  have hηe : η = ξ + t • e := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [e, t]
    · simp [e, t, hj, htan j hj]
  have hcomp : ∀ v : Ed d, (G x v) i = ⟪e, G x v⟫ := fun v => by
    simp [e, EuclideanSpace.inner_single_left]
  set A : ℝ := ⟪e, G x ξ⟫
  set B : ℝ := ⟪e, G x e⟫
  have hB : 0 < B := hG.pos x e (by simp [e])
  have hsym : ⟪ξ, G x e⟫ = A := by rw [← hG.symm, real_inner_comm]
  have hquad : t * (2 * A + t * B) = 0 := by
    have h1 : ⟪η, G x η⟫ = ⟪ξ, G x ξ⟫ + 2 * t * A + t ^ 2 * B := by
      rw [hηe]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym]
      have : ⟪e, G x ξ⟫ = A := rfl
      rw [this]; ring
    unfold metricHam at hξ hη
    simp only at hξ hη
    nlinarith [h1]
  have hGη : (G x η) i = A + t * B := by
    rw [hcomp, hηe]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    rfl
  have hA : (G x ξ) i = A := hcomp ξ
  rcases mul_eq_zero.1 hquad with ht | ht
  · rw [hηe, ht, zero_smul, add_zero]
  · exfalso
    have hflip : (G x η) i = -A := by rw [hGη]; linarith
    rw [hA] at hin
    rcases hη' with h | h
    · rw [hflip] at h; linarith
    · rw [hflip] at h
      have : A = 0 := by linarith
      rw [this, mul_zero] at hin
      exact lt_irrefl _ hin

section Metric

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-! ## Exit points and chords -/

/-- The **exit point** `x(τ(q))` of the trajectory of `q`. -/
noncomputable def metricExitPoint (L : ℝ) (q : Phase d) : Ed d :=
  (metricFlow hG hR (metricTravelTime hG hR L q) q).1

/-- The **chord** `s ↦ x(τ(q) s)`, `s ∈ [0, 1]`, of the trajectory of `q`. -/
noncomputable def metricChord (L : ℝ) (q : Phase d) : ℝ → Ed d :=
  fun s => (metricFlow hG hR (metricTravelTime hG hR L q * s) q).1

lemma contDiff_metricChord (L : ℝ) (q : Phase d) : ContDiff ℝ 1 (metricChord hG hR L q) := by
  have h := (metricFlow_contDiff hG hR 1).comp
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id) :
      ContDiff ℝ 1 fun s : ℝ => (q, metricTravelTime hG hR L q * s))
  exact contDiff_fst.comp h

/-- The unit-speed inward boundary data. -/
noncomputable abbrev unitInflow (L : ℝ) : Set (Phase d) :=
  inflowSetH (metricHam G) L (1 / 2) (1 / 2)

variable {L : ℝ}

lemma metricChord_mem_closure (hL : 0 < L) (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    {q : Phase d} (hq : q ∈ unitInflow (G := G) L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    metricChord hG hR L q s ∈ closure (openCube d L) := by
  obtain ⟨hfr, -, hτ0, hinside, hend⟩ :=
    inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) hL hNT hq
  set τ := metricTravelTime hG hR L q
  have hts : τ * s ∈ Icc 0 τ := ⟨mul_nonneg hτ0 hs.1, by nlinarith [hs.2]⟩
  change (metricFlow hG hR (τ * s) q).1 ∈ _
  rcases hts.1.eq_or_lt with h | h
  · rw [← h, metricFlow_zero]; exact frontier_subset_closure hfr
  rcases hts.2.lt_or_eq with h' | h'
  · exact subset_closure (hinside _ ⟨h, h'⟩)
  · rw [h']; exact frontier_subset_closure hend

lemma metricExitPoint_mem_frontier (hL : 0 < L)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {q : Phase d}
    (hq : q ∈ unitInflow (G := G) L) : metricExitPoint hG hR L q ∈ frontier (openCube d L) :=
  (inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) hL hNT
    hq).2.2.2.2

/-- The chord of an inward unit datum is an admissible curve in the closed cube from `q.1` to
its exit point. -/
lemma metricChord_admissible (hL : 0 < L)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {q : Phase d}
    (hq : q ∈ unitInflow (G := G) L) :
    AdmissibleCurve (closure (openCube d L)) q.1 (metricExitPoint hG hR L q)
      (metricChord hG hR L q) :=
  ⟨by simp [metricChord, metricFlow_zero], by simp [metricChord, metricExitPoint],
    fun _ hs => metricChord_mem_closure hG hR hL hNT hq hs, contDiff_metricChord hG hR L q⟩

/-- **Length of a unit-speed chord** (rung B1). If `g(x) G(x) = id` (as matrices acting on
coordinates), the `g`-length of the chord of an inward unit datum is its travel time. -/
theorem riemCurveLen_metricChord (hd : 0 < d) (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {q : Phase d}
    (hq : q ∈ unitInflow (G := G) L) :
    riemCurveLen g (metricChord hG hR L q) 0 1 = metricTravelTime hG hR L q := by
  obtain ⟨-, hE, hτ0, -, -⟩ :=
    inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) hL hNT hq
  set τ := metricTravelTime hG hR L q
  have hE' : metricHam G q = 1 / 2 := le_antisymm hE.2 hE.1
  have hband : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hE']; norm_num
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      riemSpeed g (metricChord hG hR L q s) (deriv (metricChord hG hR L q) s) = τ := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hball : ‖(metricFlow hG hR (τ * s) q).1‖ ≤ R := by
      have := norm_le_of_mem_closure_openCube hd (metricChord_mem_closure hG hR hL hNT hq hs)
      change ‖metricChord hG hR L q s‖ ≤ R
      linarith
    have hlin : HasDerivAt (fun s : ℝ => τ * s) τ s := by
      simpa using (hasDerivAt_id' s).const_mul τ
    have hdv := (metricFlow_velocity hG hR hband hball).scomp s hlin
    set y := metricFlow hG hR (τ * s) q
    have hder : deriv (metricChord hG hR L q) s = τ • G y.1 y.2 := by
      rw [show metricChord hG hR L q = (fun u => (metricFlow hG hR u q).1) ∘
        (fun s => τ * s) from rfl, hdv.deriv]
    have hunit := metricFlow_unitSpeed hG hR hE' (τ * s)
    rw [riemSpeed, hder, show metricChord hG hR L q s = y.1 from rfl]
    change Real.sqrt (dotProduct (τ • (G y.1 y.2)).ofLp ((g _).mulVec (τ • G y.1 y.2).ofLp)) = τ
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hg, smul_dotProduct, dotProduct_smul]
    have hdot : dotProduct (G y.1 y.2).ofLp y.2.ofLp = 1 := by
      rw [← hunit, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
      rfl
    rw [hdot, smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sqrt_sq hτ0]
  rw [riemCurveLen, intervalIntegral.integral_congr hpt]
  simp

/-! ## The named hypotheses -/

/-- **Minimizing chords** (named hypothesis; consequence of simplicity): every unit inflow chord
is no longer, for `g`, than the distance in the closed cube between its endpoints. -/
def MetricChordsMinimize (g : AnisoMatR d) (L : ℝ) : Prop :=
  ∀ q ∈ unitInflow (G := G) L,
    riemCurveLen g (metricChord hG hR L q) 0 1 ≤
      riemDist (closure (openCube d L)) g q.1 (metricExitPoint hG hR L q)

/-- `x' ↦ d_g(x', y)` has, at `x`, the partial derivative `ω j` along every coordinate
direction `j ≠ i` (the directions of the face with normal `i`). -/
def HasFacePartials (g : AnisoMatR d) (L : ℝ) (i : Fin d) (x y ω : Ed d) : Prop :=
  ∀ j, j ≠ i → HasDerivAt
    (fun h : ℝ => riemDist (closure (openCube d L)) g (x + h • EuclideanSpace.single j 1) y)
    (ω j) 0

/-- **First variation of the boundary distance** (named hypothesis; consequence of simplicity,
the exponential diffeomorphism and the Gauss lemma), in two halves.
* `exit_partials`: at the start `x = q.1` of an inward unit datum `q = (x, ξ)`, the face partial
  derivatives of `x' ↦ d_g(x', exit q)` are `-ξ_j`.
* `partials_exit`: whenever `x' ↦ d_g(x', y)` (`y ∈ ∂Q`, `y ≠ x`) has face partial derivatives
  `ω` at a face point `x`, they are `-η_j` for a unit covector `η` at `x` that is either inflow with
  exit point `y`, or tangent to the face (`(G η)_i = 0`). -/
structure HasBoundaryFirstVariation (g : AnisoMatR d) (L : ℝ) : Prop where
  exit_partials : ∀ q ∈ unitInflow (G := G) L, ∀ i s, q.1 ∈ openFace L i s →
    HasFacePartials g L i q.1 (metricExitPoint hG hR L q) (-q.2)
  partials_exit : ∀ i s x, x ∈ openFace L i s → ∀ y ∈ frontier (openCube d L), y ≠ x →
    ∀ ω : Ed d, HasFacePartials g L i x y ω →
    ∃ η : Ed d, metricHam G (x, η) = 1 / 2 ∧ (∀ j, j ≠ i → ω j = -η j) ∧
      (((x, η) ∈ unitInflow (G := G) L ∧ metricExitPoint hG hR L (x, η) = y) ∨ (G x η) i = 0)

/-- **Travel time is boundary distance** (rung B2): under `MetricChordsMinimize`, the travel time
of an inward unit datum is the distance between its endpoints. -/
theorem metricTravelTime_eq_riemDist (hd : 0 < d) (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) (hmin : MetricChordsMinimize hG hR g L)
    {q : Phase d} (hq : q ∈ unitInflow (G := G) L) :
    metricTravelTime hG hR L q =
      riemDist (closure (openCube d L)) g q.1 (metricExitPoint hG hR L q) := by
  have hlen := riemCurveLen_metricChord hG hR hd hL hRL hg hNT hq
  refine le_antisymm ?_ ?_
  · rw [← hlen]; exact hmin q hq
  · rw [← hlen]; exact riemDist_le_riemCurveLen (metricChord_admissible hG hR hL hNT hq)

end Metric

/-! ## The capstone -/

/-- The distance from a point of the closed cube to itself is at most `0` (constant curve). -/
lemma riemDist_self_le {L : ℝ} {x : Ed d} (hx : x ∈ frontier (openCube d L)) {g : AnisoMatR d} :
    riemDist (closure (openCube d L)) g x x ≤ 0 := by
  have h := riemDist_le_riemCurveLen (Ω := closure (openCube d L)) (g := g) (γ := fun _ => x)
    ⟨rfl, rfl, fun _ _ => frontier_subset_closure hx, contDiff_const⟩
  simpa [riemCurveLen, riemSpeed] using h

/-- Along a coordinate direction tangent to a face, a face point stays on that face for small
steps. -/
lemma eventually_mem_openFace {L : ℝ} {x : Ed d} {i j : Fin d} {s : Bool}
    (hx : x ∈ openFace L i s) (hj : j ≠ i) :
    ∀ᶠ h in 𝓝 (0 : ℝ), x + h • EuclideanSpace.single j (1 : ℝ) ∈ openFace L i s := by
  have hcont : ∀ k : Fin d,
      Continuous fun h : ℝ => (x + h • EuclideanSpace.single j (1 : ℝ) : Ed d) k :=
    fun k => by fun_prop
  have hall : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ k, k ≠ i →
      |(x + h • EuclideanSpace.single j (1 : ℝ) : Ed d) k| < L / 2 := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hk h
    · have := ((hcont k).abs.continuousAt (x := 0)).eventually
        (gt_mem_nhds (by simpa using hx.2 k hk))
      exact this.mono fun _ h _ => h
  filter_upwards [hall] with h hh
  refine ⟨?_, hh⟩
  simp [Ne.symm hj, hx.1]

/-- **Equal boundary distances match unit travel times, gauge-free form** (G5b). Let `g₁ = G₁⁻¹`,
`g₂ = G₂⁻¹` be smooth metrics on `ℝ^d`, non-trapping on the unit shell, with minimizing chords and
the boundary first-variation property, and with the same boundary distance function
`d_{g₁} = d_{g₂}` on `∂Q_L × ∂Q_L`. If `q` is an inward unit datum of `G₁` and `q'` an inward
unit datum of `G₂` at the same boundary point with the same tangential components, then they have
the same travel time. No agreement of the metrics on `∂Q` is assumed. -/
theorem unitTravelTime_eq_of_boundaryDist_eq_tangential (hd : 0 < d)
    {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hmin₁ : MetricChordsMinimize hG₁ hR g₁ L) (hmin₂ : MetricChordsMinimize hG₂ hR g₂ L)
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p')
    {q q' : Phase d} (hq : q ∈ unitInflow (G := G₁) L) (hq' : q' ∈ unitInflow (G := G₂) L)
    (hx : q'.1 = q.1)
    (htan : ∀ i s, q.1 ∈ openFace L i s → ∀ j, j ≠ i → q'.2 j = q.2 j) :
    metricTravelTime hG₁ hR L q = metricTravelTime hG₂ hR L q' := by
  have hq₁ := hq
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hfr : q.1 ∈ frontier (openCube d L) := openFace_subset_frontier hL i s hface
  have htan' := htan i s hface
  set y₂ := metricExitPoint hG₂ hR L q'
  have hy₂ : y₂ ∈ frontier (openCube d L) := metricExitPoint_mem_frontier hG₂ hR hL hNT₂ hq'
  -- the exit point is not the start: `τ₂ > 0` while `d_{g₂}(x, x) = 0`
  have hne : y₂ ≠ q.1 := by
    intro hyx
    have hpos := travelTimeH_pos (contDiff_metricHam hG₂.smooth) hR (isCoerciveOn_metricHam hG₂ R)
      hL hRL (by norm_num) (by norm_num) hNT₂ hq'
    have h1 := metricTravelTime_eq_riemDist hG₂ hR hd hL hRL hg₂ hNT₂ hmin₂ hq'
    change 0 < metricTravelTime hG₂ hR L q' at hpos
    rw [show metricExitPoint hG₂ hR L q' = q'.1 by rw [hx]; exact hyx] at h1
    have h0 := riemDist_self_le (hx ▸ hfr) (g := g₂)
    linarith
  -- first variation for `g₂` at `q'`, transported to `g₁` by the equal boundary distances
  have hp₂ := hfv₂.exit_partials q' hq' i s (hx ▸ hface)
  have hp₁ : HasFacePartials g₁ L i q.1 y₂ (-q.2) := by
    intro j hj
    have h2 := hp₂ j hj
    rw [hx] at h2
    simp only [PiLp.neg_apply, htan' j hj] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_openFace hface hj] with h hh
    exact hdist _ (openFace_subset_frontier hL i s hh) _ hy₂
  -- first variation for `g₁` identifies the covector, hence `y₂` is the `g₁`-exit point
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
  have hexit : metricExitPoint hG₁ hR L q = y₂ := by
    rcases hcase with ⟨-, h⟩ | h
    · rw [hηeq] at h; exact h
    · exfalso; rw [hηeq] at h; rw [h, mul_zero] at hin; exact lt_irrefl _ hin
  rw [metricTravelTime_eq_riemDist hG₁ hR hd hL hRL hg₁ hNT₁ hmin₁ hq₁,
    metricTravelTime_eq_riemDist hG₂ hR hd hL hRL hg₂ hNT₂ hmin₂ hq', hexit, hx]
  exact hdist _ hfr _ hy₂

/-- **Equal boundary distances give equal unit travel times** (G5b, Croke form). Under the
hypotheses of `unitTravelTime_eq_of_boundaryDist_eq_tangential` and boundary agreement
`G₁ = G₂` on `∂Q_L`, every inward unit datum has the same travel time for both metrics: exactly
the travel-time hypothesis of `volume_eq_of_unitTravelTime_eq`. -/
theorem unitTravelTime_eq_of_boundaryDist_eq (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (hmin₁ : MetricChordsMinimize hG₁ hR g₁ L) (hmin₂ : MetricChordsMinimize hG₂ hR g₂ L)
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p') :
    ∀ q ∈ inflowSetH (metricHam G₁) L (1 / 2) (1 / 2),
      metricTravelTime hG₁ hR L q = metricTravelTime hG₂ hR L q := fun _ hq =>
  unitTravelTime_eq_of_boundaryDist_eq_tangential hd hG₁ hG₂ hR hL hRL hg₁ hg₂ hNT₁ hNT₂ hmin₁
    hmin₂ hfv₁ hfv₂ hdist hq (inflowSetH_metricHam_congr hG₁ hG₂ hL hbd hq) rfl
    (fun _ _ _ _ _ => rfl)

/-- **Equal boundary distances give equal volume** (G5b composed with Croke's corollary G5-unit):
under the hypotheses of `unitTravelTime_eq_of_boundaryDist_eq`,
`∫_{Q_L} √det g₁ = ∫_{Q_L} √det g₂` (written `1 / √det Gₖ`). -/
theorem volume_eq_of_boundaryDist_eq (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (hmin₁ : MetricChordsMinimize hG₁ hR g₁ L) (hmin₂ : MetricChordsMinimize hG₂ hR g₂ L)
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p') :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ :=
  volume_eq_of_unitTravelTime_eq hd hG₁ hG₂ hR hL hRL hNT₁ hNT₂ hbd
    (unitTravelTime_eq_of_boundaryDist_eq hd hG₁ hG₂ hR hL hRL hg₁ hg₂ hNT₁ hNT₂ hbd hmin₁ hmin₂
      hfv₁ hfv₂ hdist)

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
