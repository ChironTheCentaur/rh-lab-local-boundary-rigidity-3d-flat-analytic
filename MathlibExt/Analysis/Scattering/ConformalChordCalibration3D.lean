/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/-!
# Calibrated Geodesic Chords are Shortest Paths (AH66M, rung R5b)

The Mukhometov capstone `mukhometov_conformal_rigidity_3D` (AH66M) takes `ChordsMinimize` as a
named hypothesis: each inflow chord of `g = e^{2μ} I` is no longer than the distance between its
endpoints. This module reduces it to a **calibration** hypothesis and discharges it for the flat
metric.

A **calibration** for `g` on `Ω` is a `C¹` function `u` with `‖Du(x)‖ ≤ e^{μ(x)}` on `Ω` (the
`g`-gradient has `g`-length at most `1`). By the fundamental theorem of calculus, every
admissible curve from `p` to `p'` has `g`-length at least `u(p') - u(p)`. So a chord whose
length equals the rise of some calibration is length minimizing.

For a simple metric, the distance from a point just behind the chord's start (on the extended
geodesic, outside the closed cube) is such a calibration: it is smooth on the closed cube because
simple manifolds have no conjugate points and a strictly convex boundary, and the chord is one of
its gradient lines. That step is classical Riemannian geometry and is NOT formalized here:
`ChordsCalibrated` is the hypothesis that replaces `ChordsMinimize`.

## Main results
* `sub_le_riemCurveLen`: the calibration inequality `u(p') - u(p) ≤ len_g(γ)`.
* `chordsMinimize_of_calibrated`: `ChordsCalibrated → ChordsMinimize`.
* `flat_chord_eq`: for `μ = 0`, inflow chords are straight segments `x(t) = x₀ + t v`.
* `chordsMinimize_flat`: for `μ = 0`, `ChordsMinimize` holds with no hypothesis (calibration
  `u(x) = ⟨v/‖v‖, x⟩`).
* `mukhometov_conformal_flat_3D'`: the flat Mukhometov form without the flat minimizing
  hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-! ## Section 1: the calibration inequality -/

section Calibration

variable {d : ℕ}

/-- A **calibration** for `e^{2μ} I` on `Ω`: a `C¹` function with `‖Du‖ ≤ e^{μ}` on `Ω`. -/
def IsCalibration (μ : Ed d → ℝ) (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ Real.exp (μ x)

/-- **Calibration inequality.** If `u` calibrates `e^{2μ} I` on `Ω` (`μ` continuous), every
admissible curve from `p` to `p'` has length at least `u(p') - u(p)`. -/
theorem sub_le_riemCurveLen {μ : Ed d → ℝ} (hμ : Continuous μ) {Ω : Set (Ed d)}
    {u : Ed d → ℝ} (hu : IsCalibration μ Ω u) {p p' : Ed d} {γ : ℝ → Ed d}
    (hγ : AdmissibleCurve Ω p p' γ) :
    u p' - u p ≤ riemCurveLen (expConformalMetric μ) γ 0 1 := by
  obtain ⟨hγ0, hγ1, hγΩ, hγc⟩ := hγ
  have hud : Differentiable ℝ u := hu.1.differentiable one_ne_zero
  have hγd : Differentiable ℝ γ := hγc.differentiable one_ne_zero
  have hγ' : Continuous (deriv γ) := hγc.continuous_deriv le_rfl
  have hDu : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv one_ne_zero
  have hder : ∀ s, HasDerivAt (fun s => u (γ s)) (fderiv ℝ u (γ s) (deriv γ s)) s := fun s =>
    (hud (γ s)).hasFDerivAt.comp_hasDerivAt s (hγd s).hasDerivAt
  have hcont : Continuous fun s => fderiv ℝ u (γ s) (deriv γ s) :=
    (hDu.comp hγd.continuous).clm_apply hγ'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable 0 1)
  rw [← hγ0, ← hγ1, ← hftc, riemCurveLen]
  have hspeed : Continuous fun s => riemSpeed (expConformalMetric μ) (γ s) (deriv γ s) := by
    simp_rw [riemSpeed_expConformalMetric]
    exact (Real.continuous_exp.comp (hμ.comp hγd.continuous)).mul hγ'.norm
  refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    (hspeed.intervalIntegrable 0 1) fun s hs => ?_
  rw [riemSpeed_expConformalMetric]
  calc fderiv ℝ u (γ s) (deriv γ s) ≤ ‖fderiv ℝ u (γ s) (deriv γ s)‖ := le_norm_self _
    _ ≤ ‖fderiv ℝ u (γ s)‖ * ‖deriv γ s‖ := (fderiv ℝ u (γ s)).le_opNorm _
    _ ≤ Real.exp (μ (γ s)) * ‖deriv γ s‖ :=
        mul_le_mul_of_nonneg_right (hu.2 _ (hγΩ s hs)) (norm_nonneg _)

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Calibrated chords** (named hypothesis replacing `ChordsMinimize`): every inflow chord is
calibrated, i.e. its length is at most the rise of some calibration on the closed cube. -/
def ChordsCalibrated (L : ℝ) : Prop :=
  ∀ τ : ℝ, ∀ q : Phase d, IsInflowChord hμ hR L τ q →
    ∃ u : Ed d → ℝ, IsCalibration μ (closure (openCube d L)) u ∧
      riemCurveLen (expConformalMetric μ) (geodesicChord hμ hR τ q) 0 1 ≤
        u (conformalGeodesicFlow hμ hR τ q).1 - u q.1

/-- **Calibrated chords are minimizing.** -/
theorem chordsMinimize_of_calibrated {L : ℝ} (hcal : ChordsCalibrated hμ hR L) :
    ChordsMinimize hμ hR L := by
  intro τ q hq
  obtain ⟨u, hu, hlen⟩ := hcal τ q hq
  refine le_csInf ⟨_, ⟨_, hq.admissible hμ hR, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hlen.trans (sub_le_riemCurveLen hμ.continuous hu hγ)

end Calibration

/-! ## Section 2: the flat metric -/

section Flat

variable {d : ℕ} {R : ℝ} (hR : 0 < R)

local notation "φ₀" => conformalGeodesicFlow (ConformalGeodesicFlow3D.contDiff_zero_fun (d := d)) hR

lemma cutoffField_zero_snd (q : Phase d) : (cutoffField (fun _ : Ed d => (0 : ℝ)) hR q).2 = 0 := by
  simp [cutoffField, conformalSpray, gradient]

/-- For `μ = 0` the velocity is constant along every trajectory. -/
lemma flat_flow_snd (q : Phase d) (t : ℝ) : (φ₀ t q).2 = q.2 := by
  have hd : ∀ s, HasDerivAt (fun s => (φ₀ s q).2) 0 s := fun s => by
    have h := (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s
      (conformalGeodesicFlow_hasDerivAt (ConformalGeodesicFlow3D.contDiff_zero_fun (d := d)) hR
        q s)
    convert h using 1 <;> first | rfl | exact (cutoffField_zero_snd hR _).symm
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simpa [conformalGeodesicFlow_zero] using hc

/-- **Flat chords are straight.** For `μ = 0`, energy in the band and the trajectory in
`closedBall 0 R` on `[0, τ]`: `x(t) = x₀ + t v` there. -/
theorem flat_chord_eq {q : Phase d}
    (hE : conformalEnergy (fun _ : Ed d => (0 : ℝ)) q ∈ Icc (3 / 4 : ℝ) (5 / 4)) {τ : ℝ}
    (hball : ∀ t ∈ Icc 0 τ, ‖(φ₀ t q).1‖ ≤ R) :
    ∀ t ∈ Icc 0 τ, (φ₀ t q).1 = q.1 + t • q.2 := by
  set f : ℝ → Ed d := fun t => (φ₀ t q).1 - t • q.2
  have hderiv : ∀ t ∈ Icc 0 τ, HasDerivAt f 0 t := fun t ht => by
    have h1 := hasDerivAt_flow_fst_of_band (ConformalGeodesicFlow3D.contDiff_zero_fun (d := d))
      hR hE (hball t ht)
    rw [flat_flow_snd] at h1
    convert h1.sub ((hasDerivAt_id t).smul_const q.2) using 1 <;> first | rfl | simp
  have hcont : ContinuousOn f (Icc 0 τ) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont fun t ht =>
    (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  have := hconst t ht
  simp only [f, zero_smul, sub_zero, conformalGeodesicFlow_zero] at this
  rw [← this]; abel

/-- **Flat chords are minimizing**, with no hypothesis: the linear potential
`u(x) = ⟨v / ‖v‖, x⟩` calibrates every flat inflow chord. -/
theorem chordsMinimize_flat (hd : 0 < d) {L : ℝ} (hLR : Real.sqrt d * (L / 2) ≤ R) :
    ChordsMinimize (ConformalGeodesicFlow3D.contDiff_zero_fun (d := d)) hR L := by
  refine chordsMinimize_of_calibrated _ hR fun τ q hq => ?_
  have hball : ∀ t ∈ Icc 0 τ, ‖(φ₀ t q).1‖ ≤ R := fun t ht =>
    (norm_le_of_mem_closure_openCube hd (hq.mem_closure _ hR ht)).trans hLR
  have hE := hq.energy
  have hEv : conformalEnergy (fun _ : Ed d => (0 : ℝ)) q = ‖q.2‖ ^ 2 := by
    simp [conformalEnergy]
  have hv : 0 < ‖q.2‖ := by
    have h34 : (3 / 4 : ℝ) ≤ ‖q.2‖ ^ 2 := hEv ▸ hE.1
    rcases (norm_nonneg q.2).lt_or_eq with h | h
    · exact h
    · rw [← h] at h34; norm_num at h34
  set w : Ed d := ‖q.2‖⁻¹ • q.2
  refine ⟨innerSL ℝ w, ⟨(innerSL ℝ w).contDiff, fun x _ => ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.fderiv, innerSL_apply_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hv.ne', Real.exp_zero]
  · have hlen := riemCurveLen_geodesicChord (ConformalGeodesicFlow3D.contDiff_zero_fun (d := d))
      hR (fun _ => (0 : ℝ)) hE hq.nonneg hball
    simp only [sub_self, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, hEv, Real.sqrt_sq (norm_nonneg _)] at hlen
    rw [hlen, flat_chord_eq hR hE hball τ ⟨hq.nonneg, le_rfl⟩, innerSL_apply_apply,
      innerSL_apply_apply,
      inner_add_right, add_sub_cancel_left, inner_smul_right, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    exact le_rfl

end Flat

/-! ## Section 3: the flat Mukhometov form without the flat minimizing hypothesis -/

/-- **Flat Mukhometov form, flat side discharged.** Same as `mukhometov_conformal_flat_3D`, with
`ChordsMinimize` for the Euclidean metric proved (`chordsMinimize_flat`) instead of assumed. -/
theorem mukhometov_conformal_flat_3D' {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) {L : ℝ} (hLR : Real.sqrt 3 * (L / 2) ≤ R)
    {τ₁ τ₀ : Phase 3 → ℝ} {m₁ m₀ : Measure (Phase 3)} {c₁ c₀ : ℝ≥0∞}
    (hc₁ : c₁ ≠ 0) (hc₁' : c₁ ≠ ⊤) (hc₀ : c₀ ≠ 0) (hc₀' : c₀ ≠ ⊤)
    (hS₁ : SantaloFormula hμ hR L τ₁ m₁ c₁)
    (hS₀ : SantaloFormula contDiff_flat3 hR L τ₀ m₀ c₀)
    (hsupp₁ : ∀ᵐ q ∂m₁, IsInflowChord hμ hR L (τ₁ q) q)
    (hsupp₀ : ∀ᵐ q ∂m₀, IsInflowChord contDiff_flat3 hR L (τ₀ q) q)
    (hmin₁ : ChordsMinimize hμ hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric fun _ => 0) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = 0 :=
  mukhometov_conformal_flat_3D hμ hR hLR hc₁ hc₁' hc₀ hc₀' hS₁ hS₀ hsupp₁ hsupp₀ hmin₁
    (chordsMinimize_flat hR (by norm_num) hLR) hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
