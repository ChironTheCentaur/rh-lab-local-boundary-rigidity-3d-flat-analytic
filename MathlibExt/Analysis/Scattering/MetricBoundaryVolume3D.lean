/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordCalibration3D
public import MathlibExt.Analysis.Scattering.MetricSantaloTransport3D

/-!
# Boundary Distances Determine the Volume of a Simple General Metric (G5b assembly)

Croke's volume corollary for two general smooth metrics `g₁ = G₁⁻¹`, `g₂ = G₂⁻¹` on the cube
`Q_L ⊂ ℝ^d`, from equal boundary distances, with no boundary agreement `G₁ = G₂` on `∂Q` assumed
(that agreement holds only up to a boundary-fixing diffeomorphism). The pieces:

* boundary distances determine the tangential blocks of `g` on every open face
  (`faceTangential_eq_of_riemDist_eq_cometric`, piece C1);
* the face transport `T` keeps the base point and the tangential covector, and Croke's corollary
  holds when `τ₂ ∘ T = τ₁` on inward unit data (`volume_eq_of_unitTravelTime_eq_tangential`,
  piece C2);
* chords of a simple metric minimize (`metricChordsMinimize_of_isMetricSimpleOn`, piece P2c);
* equal distances give `τ₂(q') = τ₁(q)` for data with the same base point and tangential
  components (`unitTravelTime_eq_of_boundaryDist_eq_tangential`).

## Main result
* `volume_eq_of_boundaryDist_eq_of_simple`: equal boundary distances, simplicity on an open set
  containing a slightly larger closed cube, unit-shell non-trapping, and the named first-variation
  hypothesis `HasBoundaryFirstVariation` give equal volumes `∫ (det G)^{-1/2}`.

Scope: this is Croke's volume corollary. Boundary rigidity for general simple metrics in
dimension `≥ 3` (Michel's conjecture) is open and is not claimed. `HasBoundaryFirstVariation` is
still a named hypothesis here.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.MetricSantaloTransport3D
open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

variable {d : ℕ}

/-- **Boundary distances determine the volume of a simple general metric (Croke's corollary).**
Two smooth metrics `g₁ = G₁⁻¹`, `g₂ = G₂⁻¹`, each simple on an open set containing the closed
cube `Q_{L'}` (`L < L'`), non-trapping on the unit shell over `Q_L` and `Q_{L'}`, with the boundary
first-variation property and equal distances between boundary points of `Q_L`, have the same
volume on `Q_L`. No agreement of `G₁` and `G₂` on the boundary is assumed. -/
theorem volume_eq_of_boundaryDist_eq_of_simple (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2)) {L' : ℝ} (hLL : L < L')
    {U₁ U₂ : Set (Ed d)} (hU₁ : IsMetricSimpleOn hG₁ hR U₁) (hU₂ : IsMetricSimpleOn hG₂ hR U₂)
    (hK₁ : closure (openCube d L') ⊆ U₁) (hK₂ : closure (openCube d L') ⊆ U₂)
    (hNT₁' : IsNonTrappingBandMetric hG₁ hR L' (1 / 2) (1 / 2))
    (hNT₂' : IsNonTrappingBandMetric hG₂ hR L' (1 / 2) (1 / 2))
    (hfv₁ : HasBoundaryFirstVariation hG₁ hR g₁ L) (hfv₂ : HasBoundaryFirstVariation hG₂ hR g₂ L)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p') :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  have hmin₁ := metricChordsMinimize_of_isMetricSimpleOn hG₁ hR hd hL hRL
    (continuous_of_cometric hG₁ hg₁) hg₁ hNT₁ hU₁ hLL hK₁ hNT₁'
  have hmin₂ := metricChordsMinimize_of_isMetricSimpleOn hG₂ hR hd hL hRL
    (continuous_of_cometric hG₂ hg₂) hg₂ hNT₂ hU₂ hLL hK₂ hNT₂'
  have htanF : ∀ i s, ∀ y ∈ openFace L i s, ∀ j k, j ≠ i → k ≠ i → g₁ y j k = g₂ y j k :=
    fun i s y hy j k hj hk =>
      faceTangential_eq_of_riemDist_eq_cometric hG₁ hG₂ hL hg₁ hg₂ hdist hy hj hk
  refine volume_eq_of_unitTravelTime_eq_tangential hd hG₁ hG₂ hg₁ hg₂ hR hL hRL hNT₁ hNT₂ htanF
    fun i s q hq hin hE => ?_
  have hE' : metricHam G₁ q ∈ Icc (1 / 2 : ℝ) (1 / 2) := by rw [hE]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hmem, -⟩ := faceTransport_mem hG₁ hG₂ hg₁ hg₂ hq (htanF i s q.1 hq) hin hE'
  have hq₁ : q ∈ unitInflow (G := G₁) L :=
    ⟨⟨i, s, hq, by rw [momGrad_metricHam hG₁]; exact hin⟩, hE'⟩
  refine (unitTravelTime_eq_of_boundaryDist_eq_tangential hd hG₁ hG₂ hR hL hRL hg₁ hg₂ hNT₁ hNT₂
    hmin₁ hmin₂ hfv₁ hfv₂ hdist hq₁ hmem rfl fun i' s' h' j hj => ?_).symm
  obtain ⟨rfl, rfl⟩ := openFace_unique hL hq h'
  simp [faceTransport, fibreTransport, coordUpd_apply, hj]

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
