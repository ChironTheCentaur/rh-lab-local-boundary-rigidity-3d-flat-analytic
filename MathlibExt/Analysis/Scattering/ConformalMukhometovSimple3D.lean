/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalChordCalibration3D
public import MathlibExt.Analysis.Scattering.ConformalSantalo3D

/-!
# Mukhometov's Theorem on the 3D Cube with Santaló Discharged (AH66M, rung R5c)

This module plugs Santaló's formula (AH66S rung R4c, `santalo_volume`) into the Mukhometov
capstone of AH66M. The named hypotheses `SantaloFormula` and `IsInflowChord` are now PROVED from
non-trapping, and `ChordsMinimize` is reduced to `ChordsCalibrated` (rung R5b). What remains of
"simple" is exactly:
* `IsNonTrapping` (R4b): every unit-speed geodesic from the closed cube leaves it in bounded time;
* `ChordsCalibrated` (R5b): every inflow chord is calibrated by a `C¹` potential `u` with
  `‖Du‖ ≤ e^{μ}` on the closed cube. For a simple metric the distance from a point just behind the
  chord's start is such a potential; that step (no conjugate points ⇒ smooth distance) is
  classical Riemannian geometry and is not formalized here.

## Main results
* `santaloFormula_of_nonTrapping`, `ae_isInflowChord_of_nonTrapping`: the adapters.
* `mukhometov_conformal_rigidity_3D_simple`: two non-trapping conformal metrics with calibrated
  chords and equal boundary distances coincide on the closed cube.
* `mukhometov_conformal_flat_3D_simple`: a non-trapping conformal metric with calibrated chords
  and Euclidean boundary distances is Euclidean on the closed cube (the flat side is fully proved:
  `isNonTrapping_flat`, `chordsMinimize_flat`).

## Scope
Conformal class only; Michel's conjecture for general simple metrics in dimension 3 is open.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

section Adapters

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The Santaló constant for the band `[3/4, 5/4]`. -/
noncomputable def bandConst (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (5 / 4) ^ d - Real.sqrt (3 / 4) ^ d) * volume (ball (0 : Ed d) 1)

lemma bandConst_ne_zero (hd : 0 < d) : bandConst d ≠ 0 :=
  (santaloConst_ne_zero (by norm_num) (by norm_num) hd).1

lemma bandConst_ne_top (hd : 0 < d) : bandConst d ≠ ⊤ :=
  (santaloConst_ne_zero (by norm_num) (by norm_num) hd).2

/-- **Adapter:** R4c's `santalo_volume` is exactly AH66M's `SantaloFormula`. -/
theorem santaloFormula_of_nonTrapping {L T : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (hNT : IsNonTrapping hμ hR L T) :
    SantaloFormula hμ hR L (travelTime hμ hR L) (santaloMeasure μ L (3 / 4) (5 / 4))
      (bandConst d) := fun f hf hf0 =>
  santalo_volume hμ hR hL hRL le_rfl le_rfl (hNT.band hμ hR hRL) f hf hf0

/-- **Adapter:** the Santaló measure is carried by inflow chords. -/
theorem ae_isInflowChord_of_nonTrapping {L T : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (hNT : IsNonTrapping hμ hR L T) :
    ∀ᵐ q ∂(santaloMeasure μ L (3 / 4) (5 / 4)),
      IsInflowChord hμ hR L (travelTime hμ hR L q) q :=
  (santaloMeasure_ae_inflowChord hμ hR hL (hNT.band hμ hR hRL)).mono fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Adapters

lemma sqrt_three_half {L R : ℝ} (h : Real.sqrt 3 * (L / 2) ≤ R) :
    Real.sqrt ((3 : ℕ) : ℝ) * L / 2 ≤ R := by
  rw [Nat.cast_ofNat, mul_div_assoc]; exact h

/-- **Mukhometov's conformal boundary rigidity on the 3D cube**, with Santaló proved. Two smooth
conformal metrics `e^{2μ₁} I`, `e^{2μ₂} I` that are non-trapping on `Q_L`, whose inflow chords are
calibrated, and which have equal distances between boundary points, coincide on the closed cube. -/
theorem mukhometov_conformal_rigidity_3D_simple {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L T₁) (hNT₂ : IsNonTrapping hμ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated hμ₁ hR L) (hcal₂ : ChordsCalibrated hμ₂ hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∀ x ∈ closure (openCube 3 L), μ₁ x = μ₂ x :=
  mukhometov_conformal_rigidity_3D hμ₁ hμ₂ hR hLR (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num)) (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num))
    (santaloFormula_of_nonTrapping hμ₁ hR hL (sqrt_three_half hLR) hNT₁)
    (santaloFormula_of_nonTrapping hμ₂ hR hL (sqrt_three_half hLR) hNT₂)
    (ae_isInflowChord_of_nonTrapping hμ₁ hR hL (sqrt_three_half hLR) hNT₁)
    (ae_isInflowChord_of_nonTrapping hμ₂ hR hL (sqrt_three_half hLR) hNT₂)
    (chordsMinimize_of_calibrated hμ₁ hR hcal₁) (chordsMinimize_of_calibrated hμ₂ hR hcal₂)
    hdist

/-- **Flat form, flat side fully proved.** A smooth conformal metric `e^{2μ} I` on the 3D cube
that is non-trapping, has calibrated chords, and has Euclidean distances between boundary points
is Euclidean on the closed cube (`μ = 0`). The ball radius `R ≥ 3√3 L/2` is what the flat
non-trapping witness needs. -/
theorem mukhometov_conformal_flat_3D_simple {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hLR : 3 * Real.sqrt 3 * L / 2 ≤ R) {T : ℝ}
    (hNT : IsNonTrapping hμ hR L T) (hcal : ChordsCalibrated hμ hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric fun _ => 0) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = 0 := by
  have hLR' : Real.sqrt 3 * (L / 2) ≤ R := by
    have : 0 ≤ Real.sqrt 3 * L := mul_nonneg (Real.sqrt_nonneg _) hL.le
    nlinarith
  have hNT₀ := isNonTrapping_flat (d := 3) (by norm_num) hR (by rw [Nat.cast_ofNat]; exact hLR)
  exact mukhometov_conformal_flat_3D' hμ hR hLR' (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num)) (bandConst_ne_zero (by norm_num))
    (bandConst_ne_top (by norm_num))
    (santaloFormula_of_nonTrapping hμ hR hL (sqrt_three_half hLR') hNT)
    (santaloFormula_of_nonTrapping contDiff_flat3 hR hL (sqrt_three_half hLR') hNT₀)
    (ae_isInflowChord_of_nonTrapping hμ hR hL (sqrt_three_half hLR') hNT)
    (ae_isInflowChord_of_nonTrapping contDiff_flat3 hR hL (sqrt_three_half hLR') hNT₀)
    (chordsMinimize_of_calibrated hμ hR hcal) hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
