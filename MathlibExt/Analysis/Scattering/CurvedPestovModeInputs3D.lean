/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeEstimate3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsSplit3D

/-!
# `ModeEstimateInputs` for the fibre spherical-harmonic projection

AH84 rung 5, piece H3: for `μ ∈ C³` the fibre projection `fibreProj` meets every input of the
mode estimate (`ModeEstimateInputs`), so `ModeEstimate μ fibreProj Ω` follows from
`modeEstimate_of_inputs` on open convex `Ω`.
-/

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

@[expose] public section

/-- **H3 → E1.** For `μ ∈ C³`, `fibreProj` satisfies `ModeEstimateInputs`. -/
theorem modeEstimateInputs_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) (Ω : Set (Ed 3)) :
    ModeEstimateInputs μ fibreProj Ω := by
  intro u hu k hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    mode_inputs_fibreProj hμ hu (k := k) (by omega)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- `ModeEstimate μ fibreProj Ω` for `μ ∈ C³` and `Ω` open convex. -/
theorem modeEstimate_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) : ModeEstimate μ fibreProj Ω :=
  modeEstimate_of_inputs (hμ.of_le (by norm_num)) hΩo hΩc (modeEstimateInputs_fibreProj hμ Ω)

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
