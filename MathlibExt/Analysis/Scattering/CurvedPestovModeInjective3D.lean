/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeInputs3D
public import MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D

/-!
# `ModeInjective` for the fibre spherical-harmonic projection (AH84 rung 5, piece E2)

PSU (arXiv:1404.7009) Lemma 11.1(a) in the form the degree-2 assembly uses: for `g = e^{2μ} δ`
with `K ≤ 0` on an open convex non-trapping `Ω ⊆ ℝ³`, if `u = 0` on `∂Ω × ℝ³` and
`X₊ u_k = 0` on `Ω × ℝ³` (`k ≥ 2`), then `u_k = 0` on `Ω × ℝ³`.

Route.
1. `ModeEstimate` (E1, `modeEstimate_fibreProj`): `‖X₋ u_k‖² ≤ psuConst k · ‖X₊ u_k‖² = 0`, so
   `X₋ u_k = 0` on `Ω × ℝ³` (`wNormSq_eq_zero`), and `X u_k = X₊ u_k + X₋ u_k = 0` there (H3).
2. Transport uniqueness (`eq_zero_of_geoX_eq_zero`): a `C¹` solution of `X w = 0` on `Ω × ℝ³` with
   `w = 0` on `∂Ω × ℝ³` vanishes on `Ω × ℝ³`. On the energy band `|ξ|² ∈ [3/4, 5/4]` this is the
   flow argument: `w = U ∘ sphereLift`, `X w` is the derivative of `U` along the rung 4 cut-off
   field, so `U` is constant along a trajectory until its first exit from `Ω`, where `w = 0`
   (`NonTrappingOn`). Off the band, `X` is homogeneous of degree one in `ξ`
   (`geoX_scale`), so `w(x, c ξ)` solves the same problem and the band case applies;
   `ξ = 0` follows by continuity.

## Main results
* `geoX_scale`: `c · X(w(·, c ·))(x, ξ) = (X w)(x, c ξ)`.
* `eq_zero_of_geoX_eq_zero_band`, `eq_zero_of_geoX_eq_zero`: transport uniqueness.
* `modeInjective_fibreProj` : `ModeInjective μ fibreProj Ω` for `μ` smooth, `Ω` open convex,
  `Ω ⊆ closedBall 0 R`, `NonTrappingOn hμ hR Ω T`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set Filter Topology Metric

/-- Inverse of `sphereLift`: `(x, θ) ↦ (x, e^{μ(x)} θ)`. -/
def sphereDrop (μ : Ed 3 → ℝ) (p : Phase 3) : Phase 3 := (p.1, Real.exp (μ p.1) • p.2)

lemma sphereDrop_sphereLift (μ : Ed 3 → ℝ) (q : Phase 3) : sphereDrop μ (sphereLift μ q) = q := by
  simp [sphereDrop, sphereLift, smul_smul, ← Real.exp_add]

lemma sphereLift_sphereDrop (μ : Ed 3 → ℝ) (p : Phase 3) : sphereLift μ (sphereDrop μ p) = p := by
  simp [sphereDrop, sphereLift, smul_smul, ← Real.exp_add]

/-- `X` is homogeneous of degree one in the velocity. -/
lemma geoX_scale {μ : Ed 3 → ℝ} {w : Phase 3 → ℝ} (hw : Differentiable ℝ w) (c : ℝ)
    (q : Phase 3) :
    c * geoX μ (fun p => w (p.1, c • p.2)) q = geoX μ w (q.1, c • q.2) := by
  have hL : HasFDerivAt (fun p : Phase 3 => (p.1, c • p.2))
      ((ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)).prod
        (c • ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3))) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul c)
  have hfd : ∀ e : Phase 3, fderiv ℝ (fun p : Phase 3 => w (p.1, c • p.2)) q e =
      fderiv ℝ w (q.1, c • q.2) (e.1, c • e.2) := by
    intro e
    rw [show (fun p : Phase 3 => w (p.1, c • p.2)) = w ∘ (fun p => (p.1, c • p.2)) from rfl,
      ((hw _).hasFDerivAt.comp q hL).fderiv]
    simp
  simp only [geoX, sprayZ_eq_fderiv, hfd]
  rw [mul_left_comm, ← smul_eq_mul c (fderiv ℝ w _ _), ← map_smul]
  congr 2
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, ex, eξ, nsq, dotμ] <;> ring

section Transport

open CurvedPestovFlowSolution3D
open ConformalGeodesicFlow3D (conformalGeodesicFlow conformalGeodesicFlow_hasDerivAt
  conformalGeodesicFlow_energy conformalGeodesicFlow_zero cutoffField conformalEnergy)

variable {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Transport uniqueness on the energy band**: a `C¹` solution of `X w = 0` over a non-trapping
`Ω ⊆ closedBall 0 R` with `w = 0` on `∂Ω × ℝ³` vanishes on `Ω × {|ξ|² ∈ [3/4, 5/4]}`. -/
theorem eq_zero_of_geoX_eq_zero_band {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ} (hNT : NonTrappingOn hμ hR Ω T) {w : Phase 3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hX : ∀ q : Phase 3, q.1 ∈ Ω → geoX μ w q = 0)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) {q : Phase 3} (hq : q.1 ∈ Ω)
    (hE : ‖q.2‖ ^ 2 ∈ band) : w q = 0 := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hμC : ContDiff ℝ 1 μ := hμ.of_le (by exact_mod_cast le_top)
  have hdrop : ContDiff ℝ 1 (sphereDrop μ) :=
    contDiff_fst.prodMk ((hμC.comp contDiff_fst).exp.smul contDiff_snd)
  set U : Phase 3 → ℝ := fun p => w (sphereDrop μ p) with hUdef
  have hUd : Differentiable ℝ U := (hw.comp hdrop).differentiable (by simp)
  have hwU : w = fun p => U (sphereLift μ p) := by
    funext p; simp only [hUdef, sphereDrop_sphereLift]
  -- the derivative of `U` along the cut-off field vanishes over `Ω` on the band
  have hzero : ∀ p : Phase 3, p.1 ∈ Ω → conformalEnergy μ p ∈ band →
      fderiv ℝ U p (cutoffField μ hR p) = 0 := by
    intro p hp hpE
    have hq1 : ‖(sphereDrop μ p).1‖ ≤ R := by
      simpa [sphereDrop] using mem_closedBall_zero_iff.1 (hΩR hp)
    have hq2 : ‖(sphereDrop μ p).2‖ ^ 2 ∈ band := by
      rw [← conformalEnergy_sphereLift, sphereLift_sphereDrop]; exact hpE
    have h1 := geoX_comp_sphereLift_eq_cutoffField hR hμ1 hUd hq1 hq2
    rw [sphereLift_sphereDrop, ← hwU] at h1
    rw [← h1]; exact hX _ (by simpa [sphereDrop] using hp)
  set φ : ℝ → Phase 3 → Phase 3 := conformalGeodesicFlow hμ hR with hφ
  set p0 := sphereLift μ q with hp0
  have hp0Ω : p0.1 ∈ Ω := by simpa [hp0, sphereLift] using hq
  have hp0E : conformalEnergy μ p0 ∈ band := by
    rw [hp0, conformalEnergy_sphereLift]; exact hE
  have hcont : Continuous fun t => φ t p0 :=
    continuous_iff_continuousAt.2 fun t =>
      (conformalGeodesicFlow_hasDerivAt hμ hR p0 t).continuousAt
  have hcont1 : Continuous fun t => (φ t p0).1 := continuous_fst.comp hcont
  obtain ⟨s, hs, hout⟩ := hNT p0 (subset_closure hp0Ω) hp0E
  set S : Set ℝ := Icc 0 s ∩ (fun t => (φ t p0).1) ⁻¹' Ωᶜ with hSdef
  have hSc : IsClosed S := isClosed_Icc.inter (hΩo.isClosed_compl.preimage hcont1)
  have hsS : s ∈ S := ⟨⟨hs.1, le_rfl⟩, fun h => hout (subset_closure h)⟩
  have hSne : S.Nonempty := ⟨s, hsS⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have hφ0 : φ 0 p0 = p0 := conformalGeodesicFlow_zero hμ hR p0
  have hτpos : 0 < τ := by
    rcases hτS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hτS.2; rw [← h]; simp only [hφ0]; exact hp0Ω
  have hin : ∀ t ∈ Ico 0 τ, (φ t p0).1 ∈ Ω := by
    intro t ht
    by_contra hn
    have : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, hn⟩
    exact absurd (csInf_le hSbdd this) (not_le.2 ht.2)
  have hfront : (φ τ p0).1 ∈ frontier Ω := by
    rw [hΩo.frontier_eq]
    refine ⟨?_, hτS.2⟩
    refine mem_closure_of_tendsto (f := fun t => (φ t p0).1) (b := 𝓝[<] τ)
      ((hcont1.tendsto τ).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hτpos] with t ht using hin t ⟨ht.1.le, ht.2⟩
  -- `U` is constant along the trajectory up to the exit time
  set g : ℝ → ℝ := fun t => U (φ t p0) with hg
  have hgd : ∀ t, HasDerivAt g (fderiv ℝ U (φ t p0) (cutoffField μ hR (φ t p0))) t := fun t =>
    (hUd _).hasFDerivAt.comp_hasDerivAt t (conformalGeodesicFlow_hasDerivAt hμ hR p0 t)
  have hconst := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := τ)
    (fun t _ => (hgd t).continuousAt.continuousWithinAt) (fun t ht => by
      have h0 := hzero _ (hin t ht) (by rw [conformalGeodesicFlow_energy]; exact hp0E)
      have := (hgd t).hasDerivWithinAt (s := Ici t)
      rwa [h0] at this) τ ⟨hτpos.le, le_rfl⟩
  have hgτ : g τ = 0 := by
    simp only [hg, hUdef, sphereDrop]; exact hb _ hfront _
  have hg0 : g 0 = w q := by
    simp only [hg]; rw [hφ0]; simp only [hp0, hUdef, sphereDrop_sphereLift]
  rw [← hg0, ← hconst, hgτ]

/-- **Transport uniqueness**: a `C¹` solution of `X w = 0` over a non-trapping `Ω ⊆ closedBall 0 R`
with `w = 0` on `∂Ω × ℝ³` vanishes on `Ω × ℝ³`. -/
theorem eq_zero_of_geoX_eq_zero {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ} (hNT : NonTrappingOn hμ hR Ω T) {w : Phase 3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hX : ∀ q : Phase 3, q.1 ∈ Ω → geoX μ w q = 0)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) {q : Phase 3} (hq : q.1 ∈ Ω) : w q = 0 := by
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hne : ∀ q : Phase 3, q.1 ∈ Ω → q.2 ≠ 0 → w q = 0 := by
    intro q hq h0
    set c : ℝ := ‖q.2‖ with hc
    have hcpos : 0 < c := norm_pos_iff.2 h0
    set wc : Phase 3 → ℝ := fun p => w (p.1, c • p.2) with hwc
    have hwc1 : ContDiff ℝ 1 wc := hw.comp (contDiff_fst.prodMk (contDiff_snd.const_smul c))
    have hXc : ∀ p : Phase 3, p.1 ∈ Ω → geoX μ wc p = 0 := fun p hp => by
      have h := geoX_scale (μ := μ) hwd c p
      rw [hX (p.1, c • p.2) hp] at h
      exact (mul_eq_zero.1 h).resolve_left hcpos.ne'
    have hbc : ∀ x ∈ frontier Ω, ∀ ξ, wc (x, ξ) = 0 := fun x hx ξ => hb x hx _
    have hn1 : ‖c⁻¹ • q.2‖ ^ 2 ∈ band := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos, ← hc,
        inv_mul_cancel₀ hcpos.ne']
      norm_num [band]
    have h := eq_zero_of_geoX_eq_zero_band hμ hR hΩo hΩR hNT hwc1 hXc hbc
      (q := (q.1, c⁻¹ • q.2)) hq hn1
    simpa [hwc, smul_smul, mul_inv_cancel₀ hcpos.ne'] using h
  by_cases h0 : q.2 = 0
  · set e : Ed 3 := EuclideanSpace.single 0 1 with he
    have he0 : e ≠ 0 := by simp [he]
    set f : ℝ → ℝ := fun t => w (q.1, t • e) with hf
    have hfc : Continuous f := hw.continuous.comp (continuous_const.prodMk (continuous_id.smul
      continuous_const))
    have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := (hfc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hne (q.1, t • e) hq (smul_ne_zero ht he0)).symm
    have h3 := tendsto_nhds_unique h1 h2
    have hq0 : q = (q.1, (0 : ℝ) • e) := by rw [zero_smul, ← h0]
    rw [hq0]; exact h3
  · exact hne q hq h0

end Transport

/-- **E2 (PSU Lemma 11.1(a), `n = 3`).** For `μ` smooth and `Ω` open, convex, inside
`closedBall 0 R` and non-trapping, `fibreProj` satisfies `ModeInjective`. -/
theorem modeInjective_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)
    {Ω : Set (Ed 3)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ}
    (hNT : CurvedPestovFlowSolution3D.NonTrappingOn hμ hR Ω T) :
    ModeInjective μ fibreProj Ω := by
  intro hK u hA k hk hXp
  have hμ3 : ContDiff ℝ 3 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hw3, -, hwb, -, -, hXm2, -, hXmc, -, -, hsplit⟩ :=
    mode_inputs_fibreProj hμ3 hA (k := k) (by omega)
  have hP0 : wNormSq μ Ω (modeXplus μ fibreProj k u) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    rw [hXp p hp]; ring
  have hEst := modeEstimate_fibreProj hμ3 hΩo hΩc hK u hA k hk
  rw [hP0, mul_zero] at hEst
  have hM0 := wNormSq_eq_zero hμ3.continuous hΩo hXm2.continuous hXmc
    (le_antisymm hEst (wNormSq_nonneg _ _ _))
  have hX : ∀ q : Phase 3, q.1 ∈ Ω → geoX μ (fibreProj k u) q = 0 := fun q hq => by
    have hq' : q ∈ Ω ×ˢ (univ : Set (Ed 3)) := ⟨hq, mem_univ _⟩
    rw [hsplit q, hXp q hq', hM0 q hq', add_zero]
  intro p hp
  exact eq_zero_of_geoX_eq_zero hμ hR hΩo hΩR hNT (hw3.of_le (by norm_num)) hX hwb hp.1

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
