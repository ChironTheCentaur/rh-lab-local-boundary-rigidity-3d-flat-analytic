/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D
public import MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D

/-!
# Local boundary rigidity of the flat cube: the ray bounds wired in (AH104 / BR1, rung 2d-6)

STATUS: PARTIAL. `LocalBoundaryRigidityFlat3D.local_boundary_rigidity_flat_cube` took three named
inputs about ray transforms and the gauge. Here two of them are discharged:

* `RayLowerBoundFlatCube` by `RayLowerBoundFlat3D.rayLowerBoundFlatCube` (straight cube chords);
* `RayUpperBoundFlatCube` by `RayUpperBoundFlat3D.rayTensor_le_of_riemDist_le_flat_cube` (the
  corrected calibration, with the flat corrector bound `radialCorrectorBound_flat_cube`), its chord
  hypothesis `hext` supplied by `RayLowerBoundFlat3D.flat_cube_chord_ext`.

The theorem `local_boundary_rigidity_flat_cube_of_small` keeps only the smallness estimate
`GaugeSmallnessFlatCube` as a named input, and the simplicity bundle `SimpleCubeHyps` as a
hypothesis on `g`. The radius condition becomes `6 L ≤ R` (the corrector bound needs it).

The mathematical incumbent is Burago–Ivanov (2010), who proved boundary rigidity for metrics near
the flat one on paper, in a stronger form; this is a formal proof of a local special case.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D
  (RayUpperBoundFlatCube RayLowerBoundFlatCube GaugeSmallnessFlatCube SimpleCubeHyps
    local_boundary_rigidity_flat_cube)

local notation "E3" => Ed 3

/-- **The upper ray bound on the flat cube** (named input (a) of the PARTIAL capstone), for any
support `K ⊆ ball 0 ρ`, `ρ < L / 2`, `6 L ≤ R`. -/
theorem rayUpperBoundFlatCube {L ρ R : ℝ} (hR : 0 < R) (hL : 0 < L) (hρL : ρ < L / 2)
    (hLR : 6 * L ≤ R) {K : Set E3} (hK : K ⊆ ball (0 : E3) ρ) :
    RayUpperBoundFlatCube L ρ hR K := by
  have h3 : Real.sqrt 3 ≤ 2 := RayLowerBoundFlat3D.sqrt_three_bounds.2
  have hRL : 3 * Real.sqrt 3 * L / 2 ≤ R := by nlinarith
  have hΩS : ball (0 : E3) ρ ⊆ openCube 3 L := fun x hx =>
    RayLowerBoundFlat3D.closedBall_subset_openCube (r := ρ) hρL (ball_subset_closedBall hx)
  obtain ⟨C₀, hC₀, hC⟩ := RayUpperBoundFlat3D.rayTensor_le_of_riemDist_le_flat_cube hR hL hLR
    (ℓ := 2 * L) (by linarith) hΩS (RayLowerBoundFlat3D.flat_cube_chord_ext hR hρL hRL)
  refine ⟨C₀, hC₀, fun f hf _ hfK _ hdist M hM hfM x hx s hs => ?_⟩
  exact hC f (fun i j => (hf i j).of_le (by norm_num)) (fun i j y hy => hK (hfK i j y hy)) M hM
    (fun i j m hm y => hfM i j m (hm.trans (by norm_num)) y) hdist x hx s hs

/-- **Local boundary rigidity of the flat cube, ray bounds discharged** (AH104 / BR1, rung 2d-6,
PARTIAL). As `local_boundary_rigidity_flat_cube`, with `6 L ≤ R`, and with the ray-data inputs
proved: the remaining named input is the smallness estimate `GaugeSmallnessFlatCube`, and `g` is
still assumed to satisfy `SimpleCubeHyps`. -/
theorem local_boundary_rigidity_flat_cube_of_small {L r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R)
    (hsmall : GaugeSmallnessFlatCube L hR (closedBall 0 r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      SimpleCubeHyps hG hR g L →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  have hL : 0 < L := by linarith
  have h3 : Real.sqrt 3 ≤ 2 := RayLowerBoundFlat3D.sqrt_three_bounds.2
  have hRL : 3 * Real.sqrt 3 * L / 2 ≤ R := by nlinarith
  have hKρ : closedBall (0 : E3) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  exact local_boundary_rigidity_flat_cube hR hr hrρ hρL hRL
    (rayUpperBoundFlatCube hR hL hρL hLR hKρ)
    (RayLowerBoundFlat3D.rayLowerBoundFlatCube hR hρL (hrρ.trans hρL) hRL) hsmall

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D
