/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatSimple3D
public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

/-!
# The simplicity bundle `SimpleCubeHyps` for near-flat metrics (AH104 / BR1, rung S1 wiring)

STATUS: PARTIAL. `simpleCubeHyps_of_noConjugatePoints` gives all four fields of `SimpleCubeHyps`
(rung 2d-6) for a cometric `G` that is the identity off a closed `K ⊆ Q_L` and `C¹`-close to it,
**given** no conjugate points on `U = Q_{2L}` (`MetricNoConjugatePointsOn`, named; rung S2 proves it
from a `C²` bound).

* convex: `isMetricCubeConvex_of_eq_id_off` (no smallness);
* nonTrapping: `isNonTrappingBandMetric_of_near_flat` (`C¹`);
* simple on `U = Q_{2L}`: `isMetricSimpleOn_of_noConjugatePoints_of_convex`, with polar convexity
  `isMetricPolarConvexOn_openCube_of_eq_id_off` and non-trapping on `U`;
* chords: `metricChordsMinimize_of_isMetricSimpleOn` with `L' = 3L/2`.

`norm_sub_id_le_of_iteratedFDeriv` and `norm_fderiv_le_of_iteratedFDeriv` turn the capstone's
`‖D^k (G - id)‖ ≤ δ` into the `k = 0, 1` forms used here.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.NearFlatSimple3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

local notation "E3" => Ed 3

/-! ## From the capstone's `C^k` bound -/

lemma norm_sub_id_le_of_iteratedFDeriv {G : E3 → E3 →L[ℝ] E3} {δ : ℝ}
    (h : ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) (x : E3) :
    ‖G x - ContinuousLinearMap.id ℝ E3‖ ≤ δ := by
  have := h 0 (by norm_num) x
  rwa [norm_iteratedFDeriv_zero] at this

lemma norm_fderiv_le_of_iteratedFDeriv {G : E3 → E3 →L[ℝ] E3} {δ : ℝ}
    (h : ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) (x : E3) :
    ‖fderiv ℝ G x‖ ≤ δ := by
  have := h 1 (by norm_num) x
  rwa [norm_iteratedFDeriv_one, fderiv_sub_const] at this

lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

/-! ## The bundle -/

section Bundle

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG hR in
/-- **`SimpleCubeHyps` for a near-flat metric, from no conjugate points on `Q_{2L}`.**
`G = id` off a closed `K ⊆ Q_L`, `‖G - id‖ ≤ δ`, `‖DG‖ ≤ δ`, `δ ≤ 1/2`, `δ √3 L ≤ 1/2`,
`6 L ≤ R`. -/
theorem simpleCubeHyps_of_noConjugatePoints {L : ℝ} (hL : 0 < L) (hLR : 6 * L ≤ R)
    {g : AnisoMatR 3} (hgc : Continuous g) (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    {K : Set E3} (hK : IsClosed K) (hKQ : K ⊆ openCube 3 L)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ E3) {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ E3‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hδ : δ ≤ 1 / 2) (hδL : δ * (Real.sqrt 3 * L) ≤ 1 / 2)
    (hconj : MetricNoConjugatePointsOn hG hR (openCube 3 (2 * L))) :
    SimpleCubeHyps hG hR g L := by
  have hd : (0 : ℕ) < 3 := by norm_num
  have h3 := sqrt_three_le_two
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG0 0)
  have hcast : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
  -- the three cube sizes `L`, `3L/2`, `2L`
  have hR1 : Real.sqrt ((3 : ℕ) : ℝ) * (L / 2) ≤ R := by rw [hcast]; nlinarith
  have hR2 : Real.sqrt ((3 : ℕ) : ℝ) * (3 * L / 2 / 2) ≤ R := by rw [hcast]; nlinarith
  have hR3 : Real.sqrt ((3 : ℕ) : ℝ) * (2 * L / 2) ≤ R := by rw [hcast]; nlinarith
  have hδ1 : δ * (Real.sqrt ((3 : ℕ) : ℝ) * (L / 2)) ≤ 1 / 2 := by
    rw [hcast]; nlinarith [mul_nonneg hδ0 (mul_nonneg h30 hL.le)]
  have hδ2 : δ * (Real.sqrt ((3 : ℕ) : ℝ) * (3 * L / 2 / 2)) ≤ 1 / 2 := by
    rw [hcast]; nlinarith [mul_nonneg hδ0 (mul_nonneg h30 hL.le)]
  have hδ3 : δ * (Real.sqrt ((3 : ℕ) : ℝ) * (2 * L / 2)) ≤ 1 / 2 := by
    rw [hcast, show 2 * L / 2 = L by ring]; exact hδL
  have hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2) :=
    isNonTrappingBandMetric_of_near_flat hG hR hd hG0 hG1 hδ hR1 hδ1
  have hNT' : IsNonTrappingBandMetric hG hR (3 * L / 2) (1 / 2) (1 / 2) :=
    isNonTrappingBandMetric_of_near_flat hG hR hd hG0 hG1 hδ hR2 hδ2
  have hNTU := isMetricNonTrappingOn_openCube_of_near_flat hG hR hd hG0 hG1 hδ hR3 hδ3
  have hKU : K ⊆ openCube 3 (2 * L) :=
    hKQ.trans (subset_closure.trans (closure_openCube_subset_openCube_of_lt (by linarith)))
  have hQR : ∀ z ∈ closure (openCube 3 (2 * L)), ‖z‖ ≤ R := fun z hz =>
    (norm_le_of_mem_closure_openCube hd hz).trans hR3
  have hUb : openCube 3 (2 * L) ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]; exact hQR z (subset_closure hz)
  have hU : IsMetricSimpleOn hG hR (openCube 3 (2 * L)) :=
    isMetricSimpleOn_of_noConjugatePoints_of_convex hG hR (isOpen_openCube _) hUb
      (convex_openCube _) ⟨0, fun i => by simp; linarith⟩ hconj
      (isMetricPolarConvexOn_openCube_of_eq_id_off hG hR hK hKU hGK hQR) hNTU
  refine ⟨hNT, ?_, ⟨openCube 3 (2 * L), hU,
    closure_openCube_subset_openCube_of_lt (by linarith)⟩,
    isMetricCubeConvex_of_eq_id_off hG hR hK hL hKQ hGK⟩
  have hRL : Real.sqrt ((3 : ℕ) : ℝ) * L / 2 ≤ R := by rw [hcast]; nlinarith
  exact metricChordsMinimize_of_isMetricSimpleOn hG hR hd hL hRL hgc hg hNT hU
    (L' := 3 * L / 2) (by linarith) (closure_openCube_subset_openCube_of_lt (by linarith)) hNT'

end Bundle

end MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D
