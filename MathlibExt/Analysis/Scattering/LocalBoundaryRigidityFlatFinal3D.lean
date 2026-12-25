/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatWired3D
public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
public import MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D

/-!
# Local boundary rigidity of the flat cube, no named hypothesis (AH104 / BR1, rung 2d-6 final)

The two inputs that `LocalBoundaryRigidityFlatWired3D.local_boundary_rigidity_flat_cube_of_small`
still carried are now theorems:

* `GaugeSmallnessFlatCube`, from `SemigeodesicGaugeSmall3D.exists_gaugeSmall`
  (`gaugeSmallnessFlatCube`);
* `SimpleCubeHyps hG hR g L`, from `NearFlatNoConjugate3D.simpleCubeHyps_of_nearFlat`.

## The final statement, in words
Let `0 < r < ρ < L/2` and `6 L ≤ R` (`R` is the cut-off radius of the geodesic flow; `ρ` only
enters through `r < ρ < L/2`). There is `δ > 0` such that: if `g` is a smooth Riemannian metric on
`ℝ³` with inverse `G = g⁻¹`, `g = δ_{ij}` (Euclidean) outside the ball `closedBall 0 r` (which lies
inside the open cube `Q_L = (-L/2, L/2)³`), `G` is `δ`-close to the identity together with its
derivatives of order `≤ 18`, and the `g`-distances between points of `∂Q_L`, measured by curves in
the closed cube, equal the Euclidean ones, then `g = Φ^* δ` for a diffeomorphism `Φ` of `ℝ³` that is
the identity off `closedBall 0 r`.

This is a first formalization of a local case of boundary rigidity near the flat metric;
Burago–Ivanov (2010) proved the smooth-boundary version on paper, and in a stronger form.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (GaugeSmallnessFlatCube)

local notation "E3" => Ed 3

/-- **The smallness estimate** (named input (b) of the PARTIAL capstone) holds, for any `K₀`,
when `L ≤ R`. -/
theorem gaugeSmallnessFlatCube {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hRL : L ≤ R) (K₀ : Set E3) :
    GaugeSmallnessFlatCube L hR K₀ := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := SemigeodesicGaugeSmall3D.exists_gaugeSmall hL hR hRL hε
  refine ⟨δ, hδ, fun G hG gL hgG _ hGδ => ?_⟩
  have h' := h G hG gL hgG (fun k hk x => hGδ k hk x)
  exact ⟨fun x hx => (h' x hx).1, fun i j x hx => (h' x hx).2.1 i j,
    fun i j x hx => (h' x hx).2.2 i j⟩

/-- **Local boundary rigidity of the flat cube** (AH104 / BR1), with no named hypothesis.
See the module docstring for the statement in words. -/
theorem local_boundary_rigidity_flat_cube_final {L r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  have hL : 0 < L := by linarith
  obtain ⟨δ₀, hδ₀, hmain⟩ :=
    LocalBoundaryRigidityFlatWired3D.local_boundary_rigidity_flat_cube_of_small hR hr hrρ hρL hLR
      (gaugeSmallnessFlatCube hL hR (by linarith) (closedBall 0 r))
  obtain ⟨δ₁, hδ₁, hsimple⟩ := NearFlatNoConjugate3D.simpleCubeHyps_of_nearFlat hR hL hLR
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁,
    fun G hG gL g hgG hlink hsym hsm hGK hGδ hdist => ?_⟩
  have hgc : Continuous g :=
    continuous_pi fun k => continuous_pi fun l => (hsm k l 0).continuous
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink, ← ContinuousLinearMap.comp_apply, hgG]; rfl
  have hKQ : closedBall (0 : E3) r ⊆ openCube 3 L :=
    RayLowerBoundFlat3D.closedBall_subset_openCube (hrρ.trans hρL)
  have hS := hsimple hG hgc hg isClosed_closedBall hKQ hGK
    (fun k hk x => (hGδ k (hk.trans (by norm_num)) x).trans (min_le_right _ _))
  exact hmain G hG gL g hgG hlink hsym hsm hGK
    (fun k hk x => (hGδ k hk x).trans (min_le_left _ _)) hS hdist

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D
