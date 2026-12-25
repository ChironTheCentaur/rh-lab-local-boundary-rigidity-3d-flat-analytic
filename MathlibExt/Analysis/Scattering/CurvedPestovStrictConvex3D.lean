/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

/-!
# Non-trapping from a strictly convex function on `closure Ω` (AH84, last geometric input)

Rung 4b (`CurvedPestovNoReturn3D`) proved `NoReturn` and `OneSidedAtBoundary` from a convex
foliation `Ω = {h < 0}`, but `NonTrappingOn` only from a *quantitative* hypothesis
(`nonTrappingOn_of_uniform`). The bare foliation does not give non-trapping: it constrains
`(h ∘ γ)''` only at critical points with `h ≥ 0`, i.e. on and outside `∂Ω`, so a metric can trap a
geodesic inside `Ω` (a photon sphere) without violating it.

Here we assume instead that `h` is **strictly convex along the cut-off geodesic flow over
`closure Ω`**:

  `q.1 ∈ closure Ω, E(q) ∈ band  ⟹  (h ∘ γ)''(q) > 0`

(`StrictlyConvexOver`; no critical-point guard). Since `closure Ω` is compact (`Ω` bounded) the
set of band points over it is compact, so `(h ∘ γ)''` has a positive minimum `c` there,
`(h ∘ γ)'` is bounded by some `B` and `h` by some `M`; a large `T` then makes
`nonTrappingOn_of_uniform` apply.

## Main results
* `isCompact_bandOver`: band points over a compact set form a compact set.
* `exists_uniformExit_of_strictlyConvexOver`: a uniform `T` such that every band trajectory over
  `closure Ω` leaves it both in `[0, T]` and in `[-T, 0]` (`UniformExit`; the backward half runs
  the same bound on `s ↦ h (γ (-s))`, `no_trap_1d`); `exists_nonTrappingOn_of_strictlyConvexOver`.
* `NonTrappingOn.mono`: non-trapping by `T` gives non-trapping by every `T' ≥ T`.
* `eq_zero_of_le_abs`, `xRayVanishes_of_line`: the window integrals stabilise. After the exit time
  an `Ω`-supported band datum vanishes along the chord in both directions (forward by `NoReturn`,
  backward by the mirrored maximum argument `no_bump_rev`), so the integral over `[-T, T]` equals
  the ordinary integral over the whole line for every `T ≥ T₀`.
* `exists_eq_symDeriv_of_xray_tensor_strictlyConvex`: the assembled curved 2-tensor tomography
  theorem (`f = dˢW`, `W = 0` on `∂Ω`) with `NonTrappingOn` replaced by `StrictlyConvexOver` and
  the X-ray hypothesis the ordinary integral over each whole geodesic (`XRayLineVanishes`).
  `_eventually`: the same from all large windows.
* Witnesses: `strictlyConvexOver_flat` (`μ = 0`) and `strictlyConvexOver_tilt` (`μ = ε x₀`,
  `K ≤ 0`), each with the ball `Ω = ball 0 ρ` and `h = |x|² − ρ²`, and the tilt instance
  `exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band NonTrappingOn XRayVanishes
  energyBump_eq_one_of_mem)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (foliationRate ConvexFoliation
  nonTrappingOn_of_uniform noReturn_of_convexFoliation le_zero_of_mem_closure hasDerivAt_comp_flow
  hasDerivAt_foliationRate_comp_flow ballDefining contDiff_ballDefining ball_eq_ballDefining
  cutoffFactor cutoffFactor_le_one foliationRate_ball fderiv_foliationRate_ball inner_accel tilt
  contDiff_tilt fderiv_tilt abs_apply_le_norm exp_third_le)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (curvForm)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv
  exists_eq_symDeriv_of_xray_tensor_fibreProj)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- `h` is **strictly convex along the cut-off geodesic flow over `S`**: at every band point over
`S`, `(h ∘ γ)'' > 0` (stated as the derivative of `foliationRate = (h ∘ γ)'` along the field). -/
def StrictlyConvexOver (μ : E3 → ℝ) {R : ℝ} (hR : 0 < R) (h : E3 → ℝ) (S : Set E3) : Prop :=
  ∀ q : P3, q.1 ∈ S → conformalEnergy μ q ∈ band →
    0 < fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q)

/-- The band points over `S`. -/
def bandOver (μ : E3 → ℝ) (S : Set E3) : Set P3 :=
  {q | q.1 ∈ S ∧ conformalEnergy μ q ∈ band}

lemma continuous_conformalEnergy' (hμc : Continuous μ) : Continuous (conformalEnergy μ) := by
  unfold conformalEnergy
  exact (Real.continuous_exp.comp (continuous_const.mul (hμc.comp continuous_fst))).mul
    ((continuous_norm.comp continuous_snd).pow 2)

/-- Band points over a compact set form a compact set. -/
theorem isCompact_bandOver (hμc : Continuous μ) {S : Set E3} (hS : IsCompact S) :
    IsCompact (bandOver μ S) := by
  obtain ⟨m, hm⟩ := hS.bddBelow_image hμc.continuousOn
  have hcl : IsClosed (bandOver μ S) :=
    (hS.isClosed.preimage continuous_fst).inter
      (isClosed_Icc.preimage (continuous_conformalEnergy' hμc))
  refine (hS.prod (isCompact_closedBall (0 : E3) (2 * Real.exp (-m)))).of_isClosed_subset hcl ?_
  rintro q ⟨hq1, hqE⟩
  refine ⟨hq1, ?_⟩
  have hmx : m ≤ μ q.1 := hm (mem_image_of_mem μ hq1)
  have he : Real.exp (2 * m) ≤ Real.exp (2 * μ q.1) := Real.exp_le_exp.mpr (by linarith)
  have hE2 : Real.exp (2 * μ q.1) * ‖q.2‖ ^ 2 ≤ 5 / 4 := hqE.2
  have h1 : Real.exp (-m) ^ 2 * Real.exp (2 * m) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (2 * m) := Real.exp_pos _
  have hn : Real.exp (2 * m) * ‖q.2‖ ^ 2 ≤ 5 / 4 :=
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans hE2
  simp only [mem_closedBall, dist_zero_right]
  by_contra hc
  push Not at hc
  have : (2 * Real.exp (-m)) ^ 2 < ‖q.2‖ ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) two_ne_zero
  nlinarith [mul_lt_mul_of_pos_left this hpos]

include hμ in
lemma contDiff_foliationRate {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (foliationRate μ hR h) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hW : ContDiff ℝ 1 (cutoffField μ hR) := (contDiff_cutoffField hμ hR).of_le (by simp)
  exact (hd.comp contDiff_fst).clm_apply (contDiff_fst.comp hW)

/-- `NonTrappingOn` is monotone in the time `T`. -/
theorem NonTrappingOn.mono {Ω : Set E3} {T T' : ℝ} (hNT : NonTrappingOn hμ hR Ω T)
    (hTT : T ≤ T') : NonTrappingOn hμ hR Ω T' := fun p hp hE => by
  obtain ⟨s, hs, hout⟩ := hNT p hp hE
  exact ⟨s, ⟨hs.1, hs.2.trans hTT⟩, hout⟩

/-- A one-dimensional trapping bound: `g'' ≥ c` on `[0, T]`, `g'(0) ≥ -B`, `g(0) ≥ -M` and
`M + B T < c T² / 2` force `g(T) > 0`. -/
theorem no_trap_1d {g g1 g2 : ℝ → ℝ} {c B M T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ s, HasDerivAt g (g1 s) s) (hg1 : ∀ s, HasDerivAt g1 (g2 s) s)
    (hc : ∀ s ∈ Icc 0 T, c ≤ g2 s) (h1 : -B ≤ g1 0) (h0 : -M ≤ g 0) (hTle : g T ≤ 0)
    (hbig : M + B * T < c * T ^ 2 / 2) : False := by
  have hint : interior (Icc (0 : ℝ) T) ⊆ Icc 0 T := interior_subset
  have hlin : ∀ (k s : ℝ), HasDerivAt (fun s => k * s) k s := fun k s => by
    simpa using (hasDerivAt_id s).const_mul k
  have hquad : ∀ s : ℝ, HasDerivAt (fun s => c * s ^ 2 / 2) (c * s) s := fun s => by
    have := ((hasDerivAt_pow 2 s).const_mul c).div_const 2
    convert this using 1; push_cast; ring
  have hk1 : MonotoneOn (fun s => g1 s - c * s) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (f' := fun s => g2 s - c)
      (fun s _ => ((hg1 s).sub (hlin c s)).continuousAt.continuousWithinAt)
      (fun s _ => ((hg1 s).sub (hlin c s)).hasDerivWithinAt)
      (fun s hs => by simp only [sub_nonneg]; exact hc s (hint hs))
  have hk2 : MonotoneOn (fun s => g s + B * s - c * s ^ 2 / 2) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (f' := fun s => g1 s + B - c * s)
      (fun s _ => (((hg s).add (hlin B s)).sub (hquad s)).continuousAt.continuousWithinAt)
      (fun s _ => (((hg s).add (hlin B s)).sub (hquad s)).hasDerivWithinAt)
      (fun s hs => by
        have hsI := hint hs
        have := hk1 ⟨le_rfl, hT⟩ hsI hsI.1
        simp only [mul_zero, sub_zero] at this
        linarith)
  have h0T := hk2 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0T
  linarith

/-- **Uniform exit in both time directions by `T`**: every band trajectory starting over
`closure Ω` leaves `closure Ω` at some time in `[0, T]` and at some time in `[-T, 0]`. -/
def UniformExit (Ω : Set E3) (T : ℝ) : Prop :=
  NonTrappingOn hμ hR Ω T ∧ ∀ p : P3, p.1 ∈ closure Ω → conformalEnergy μ p ∈ band →
    ∃ s ∈ Icc (-T) 0, (conformalGeodesicFlow hμ hR s p).1 ∉ closure Ω

include hμ in
/-- **Uniform exit from strict convexity over `closure Ω`**: for `Ω = {h < 0}` bounded and `h`
strictly convex along the flow over `closure Ω`, every band trajectory starting over `closure Ω`
leaves it, forwards and backwards, within a uniform time `T`. -/
theorem exists_uniformExit_of_strictlyConvexOver {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩb : Bornology.IsBounded Ω)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) :
    ∃ T, 0 ≤ T ∧ UniformExit hμ hR Ω T := by
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hKb : IsCompact (bandOver μ (closure Ω)) := isCompact_bandOver hμ.continuous hK
  have hFR := contDiff_foliationRate hμ hR hh
  have hWc : Continuous (cutoffField μ hR) := (contDiff_cutoffField hμ hR).continuous
  have hacc_c : Continuous fun q => fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q) :=
    (hFR.continuous_fderiv one_ne_zero).clm_apply hWc
  -- uniform positive lower bound `c` for `(h ∘ γ)''`
  obtain ⟨c, hc0, hc⟩ := hKb.exists_forall_le' hacc_c.continuousOn (a := 0)
    (fun q hq => hsc q hq.1 hq.2)
  -- bound `B` for `(h ∘ γ)'`
  obtain ⟨B, hB⟩ := hKb.exists_bound_of_continuousOn hFR.continuous.continuousOn
  -- lower bound `-M` for `h` over `closure Ω`
  obtain ⟨m, hm⟩ := hK.bddBelow_image hh.continuous.continuousOn
  set M := |m|
  set T := max 1 (2 * (|B| + M + 1) / c)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTc : 2 * (|B| + M + 1) / c ≤ T := le_max_right _ _
  have hcT : |B| + M + 1 ≤ c * T / 2 := by
    rw [div_le_iff₀ hc0] at hTc; linarith
  have hrate : ∀ q : P3, q.1 ∈ closure Ω → conformalEnergy μ q ∈ band →
      |foliationRate μ hR h q| ≤ |B| := fun q hq hE => by
    have := hB q ⟨hq, hE⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self B]
  have hlow : ∀ x ∈ closure Ω, -M ≤ h x := fun x hx => by
    have := hm (mem_image_of_mem h hx)
    linarith [neg_abs_le m]
  have hbig : M + |B| * T < c * T ^ 2 / 2 := by
    have hM0 : 0 ≤ M := abs_nonneg m
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have : (|B| + M + 1) * T ≤ c * T ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hcT (by linarith : (0 : ℝ) ≤ T); nlinarith
    nlinarith
  refine ⟨T, by linarith, nonTrappingOn_of_uniform hμ hR hh hΩ (B := |B|) (M := M) (c := c)
    (by linarith) (fun q hq hE => hc q ⟨hq, hE⟩)
    (fun q hq hE => by linarith [neg_abs_le (foliationRate μ hR h q), hrate q hq hE])
    hlow hbig, fun p hp hE => ?_⟩
  -- backward exit: the same bound for `s ↦ h (γ (-s))`
  by_contra hcon
  push Not at hcon
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  set γ := fun s => conformalGeodesicFlow hμ hR s p
  have hEs : ∀ s, conformalEnergy μ (γ s) ∈ band := fun s => by
    simp only [γ, conformalGeodesicFlow_energy]; exact hE
  have hd1 : ∀ s, HasDerivAt (fun s => h (γ (-s)).1) (-foliationRate μ hR h (γ (-s))) s :=
    fun s => by
      have := (hasDerivAt_comp_flow hμ hR hh1 p (-s)).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def, γ] using this
  have hd2 : ∀ s, HasDerivAt (fun s => -foliationRate μ hR h (γ (-s)))
      (fderiv ℝ (foliationRate μ hR h) (γ (-s)) (cutoffField μ hR (γ (-s)))) s := fun s => by
    have := ((hasDerivAt_foliationRate_comp_flow hμ hR hh p (-s)).comp s (hasDerivAt_neg s)).neg
    simp only [Function.comp_def, mul_neg, mul_one, neg_neg] at this
    exact this
  refine no_trap_1d (by linarith) hd1 hd2 (fun s hs => hc _ ⟨hcon (-s) ⟨by linarith [hs.2],
    by linarith [hs.1]⟩, hEs (-s)⟩) ?_ ?_ ?_ hbig
  · simp only [neg_zero, γ, conformalGeodesicFlow_zero]
    linarith [le_abs_self (foliationRate μ hR h p), hrate p hp hE]
  · simp only [neg_zero, γ, conformalGeodesicFlow_zero]; exact hlow p.1 hp
  · have := hcon (-T) ⟨le_rfl, by linarith⟩
    rw [hΩ] at this; exact le_zero_of_mem_closure hh.continuous this

include hμ in
/-- **Non-trapping from strict convexity over `closure Ω`**. -/
theorem exists_nonTrappingOn_of_strictlyConvexOver {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩb : Bornology.IsBounded Ω)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) :
    ∃ T, 0 ≤ T ∧ NonTrappingOn hμ hR Ω T := by
  obtain ⟨T, hT, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  exact ⟨T, hT, hU.1⟩

/-! ### The X-ray transform over the whole geodesic -/

include hμ in
/-- `no_bump_of_convexFoliation` with the strict end on the left. -/
theorem no_bump_rev {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {p : P3} (hE : conformalEnergy μ p ∈ band) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (ha : h (conformalGeodesicFlow hμ hR a p).1 < 0)
    (hb : h (conformalGeodesicFlow hμ hR b p).1 ≤ 0)
    (hc : 0 ≤ h (conformalGeodesicFlow hμ hR c p).1) : False := by
  set g : ℝ → ℝ := fun s => h (conformalGeodesicFlow hμ hR s p).1 with hg
  have hgc : Continuous g := (hh.continuous.comp continuous_fst).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  obtain ⟨m, hmI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hcI⟩ hgc.continuousOn
  have hgm : g c ≤ g m := hmax hcI
  obtain ⟨m', hm'I, hm'max⟩ : ∃ m' ∈ Ioo a b, IsMaxOn g (Icc a b) m' := by
    rcases eq_or_lt_of_le hmI.1 with hma | hma
    · exfalso; have : g a < 0 := ha; rw [hma] at this
      have : (0 : ℝ) ≤ g c := hc; linarith
    rcases eq_or_lt_of_le hmI.2 with hmb | hmb
    · refine ⟨c, ⟨hac, hcb⟩, fun x hx => ?_⟩
      have : g m ≤ g c := by
        have : g b ≤ 0 := hb
        rw [← hmb] at this; exact this.trans hc
      exact (hmax hx).trans this
    exact ⟨m, ⟨hma, hmb⟩, hmax⟩
  have hloc : IsLocalMax g m' := hm'max.isLocalMax (Icc_mem_nhds hm'I.1 hm'I.2)
  have hm'c : g c ≤ g m' := hm'max hcI
  refine CurvedPestovNoReturn3D.not_isLocalMax_of_convexFoliation hμ hR hh hfol hE hloc
    ((show (0 : ℝ) ≤ g c from hc).trans hm'c) ⟨a, fun e => ?_⟩
  have : g a = g m' := e
  have : (0 : ℝ) ≤ g c := hc
  have : g a < 0 := ha
  linarith

include hμ in
/-- **Along a chord, an `Ω`-supported band datum vanishes after the uniform exit time**: for
`p` over `closure Ω` and `|t| ≥ T`, `F (φ_t p) = 0`. -/
theorem eq_zero_of_le_abs {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) {T : ℝ} (hU : UniformExit hμ hR Ω T)
    {F : P3 → ℝ} (hFE : ∀ q, F q ≠ 0 → conformalEnergy μ q ∈ band)
    (hFΩ : ∀ q, F q ≠ 0 → q.1 ∈ Ω) {p : P3} (hp : p.1 ∈ closure Ω) {t : ℝ} (ht : T ≤ |t|) :
    F (conformalGeodesicFlow hμ hR t p) = 0 := by
  by_contra hne
  have hE : conformalEnergy μ p ∈ band := by
    have := hFE _ hne; rwa [conformalGeodesicFlow_energy] at this
  have hin := hFΩ _ hne
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    obtain ⟨s, hs, hout⟩ := hU.1 p hp hE
    exact noReturn_of_convexFoliation hμ hR hh hfol hΩ p hp hE s t hs.1 (hs.2.trans ht) hout hin
  · rw [abs_of_neg ht0] at ht
    obtain ⟨s, hs, hout⟩ := hU.2 p hp hE
    have hs0 : s < 0 := lt_of_le_of_ne hs.2 (by
      rintro rfl; rw [conformalGeodesicFlow_zero] at hout; exact hout hp)
    have hc : 0 ≤ h (conformalGeodesicFlow hμ hR s p).1 := by
      by_contra hneg; exact hout (subset_closure (by rw [hΩ]; exact not_le.mp hneg))
    have hb : h (conformalGeodesicFlow hμ hR 0 p).1 ≤ 0 := by
      rw [conformalGeodesicFlow_zero]; exact le_zero_of_mem_closure hh.continuous (hΩ ▸ hp)
    have ha : h (conformalGeodesicFlow hμ hR t p).1 < 0 := by rw [hΩ] at hin; exact hin
    rcases eq_or_lt_of_le (show t ≤ s by linarith [hs.1]) with hts | hts
    · subst hts; exact hout (subset_closure hin)
    · exact no_bump_rev hμ hR hh hfol hE hts hs0 ha hb hc

/-- **Vanishing X-ray transform over the whole geodesic**: `∫_ℝ F (φ_t p) dt = 0` for every
`p` over `∂Ω` (the ordinary Lebesgue integral over the full line). -/
def XRayLineVanishes (Ω : Set E3) (F : P3 → ℝ) : Prop :=
  ∀ p : P3, p.1 ∈ frontier Ω → ∫ t, F (conformalGeodesicFlow hμ hR t p) = 0

include hμ in
/-- **The window integrals stabilise**: after the uniform exit time the integral over `[-T, T]`
is the integral over the whole line, so the line X-ray hypothesis gives every large window. -/
theorem xRayVanishes_of_line {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hU : UniformExit hμ hR Ω T₀)
    {F : P3 → ℝ} (hFE : ∀ q, F q ≠ 0 → conformalEnergy μ q ∈ band)
    (hFΩ : ∀ q, F q ≠ 0 → q.1 ∈ Ω) (hI : XRayLineVanishes hμ hR Ω F) {T : ℝ} (hT : T₀ ≤ T) :
    XRayVanishes hμ hR Ω T F := by
  intro p hp
  rw [intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hI p hp
  · intro t ht
    refine eq_zero_of_le_abs hμ hR hh hfol hΩ hU hFE hFΩ (frontier_subset_closure hp) ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]

lemma tensorDatum_support {μ : E3 → ℝ} {φ : ℝ → ℝ} {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {f : Fin 3 → Fin 3 → E3 → ℝ} {Ω : Set E3}
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω) (q : P3) (hq : tensorDatum μ φ f q ≠ 0) :
    conformalEnergy μ q ∈ band ∧ q.1 ∈ Ω := by
  unfold tensorDatum at hq
  refine ⟨?_, ?_⟩
  · have := hφE _ (left_ne_zero_of_mul hq)
    exact ⟨ha.trans this.1, this.2.trans hb⟩
  · by_contra hx
    apply hq
    have : ∀ i j, f i j q.1 = 0 := fun i j => by
      by_contra h0; exact hx (hfΩ i j _ h0)
    simp [this]

include hμ in
/-- **Curved 3D 2-tensor tomography from strict convexity, window version**: as
`exists_eq_symDeriv_of_xray_tensor_strictlyConvex` with the X-ray hypothesis on all large
windows `[-T, T]`. -/
theorem exists_eq_symDeriv_of_xray_tensor_strictlyConvex_eventually
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : ∀ᶠ T in atTop, XRayVanishes hμ hR Ω T (tensorDatum μ φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  obtain ⟨T₀, hT₀, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver hμ hR hh hΩ
    (isBounded_closedBall.subset hΩR) hsc
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hI
  set T := max T₀ T₁
  exact exists_eq_symDeriv_of_xray_tensor_fibreProj hμ hK hR hh hfol hΩ hΩc hΩR
    (hT₀.trans (le_max_left _ _)) (NonTrappingOn.mono hμ hR hNT (le_max_left _ _)) hφ ha hb hφE
    hs hφs hf hfs hfΩ (hT₁ T (le_max_right _ _))

include hμ in
/-- **Curved 3D 2-tensor tomography from strict convexity** (rungs 4, 4b, 5, E2, W, 6 and the
non-trapping step). `Ω = {h < 0}` convex, `Ω ⊆ closedBall 0 R`; `h` a convex foliation outside
`Ω` and strictly convex along the flow over `closure Ω`; `K ≤ 0`. If the geodesic ray transform
of the symmetric `C³` tensor `f` (supported in `Ω`, energy cut-off `φ`, `φ(s²) ≠ 0`) vanishes,
as an ordinary integral over each whole geodesic through `∂Ω`, then `f = dˢW` on `Ω` for a `C³`
covector `W` with `W = 0` on `∂Ω`. No time `T` and no `NonTrappingOn` hypothesis. -/
theorem exists_eq_symDeriv_of_xray_tensor_strictlyConvex
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : XRayLineVanishes hμ hR Ω (tensorDatum μ φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  obtain ⟨T₀, hT₀, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ
    (isBounded_closedBall.subset hΩR) hsc
  refine exists_eq_symDeriv_of_xray_tensor_strictlyConvex_eventually hμ hR hK hh hfol hΩ hΩc hΩR
    hsc hφ ha hb hφE hs hφs hf hfs hfΩ (eventually_atTop.mpr ⟨T₀, fun T hT => ?_⟩)
  exact xRayVanishes_of_line hμ hR hh hfol hΩ hT₀ hU
    (fun q hq => (tensorDatum_support ha hb hφE hfΩ q hq).1)
    (fun q hq => (tensorDatum_support ha hb hφE hfΩ q hq).2) hI hT

/-! ### Witnesses: the ball, flat and tilted metric -/

lemma cutoffFactor_eq_one {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) : cutoffFactor hR μ q = 1 := by
  have h1 : spaceBump hR q.1 = 1 := (spaceBump hR).one_of_mem_closedBall (by
    simp only [spaceBump, mem_closedBall, dist_zero_right] at hq ⊢; linarith)
  simp [cutoffFactor, h1, energyBump_eq_one_of_mem hE]

lemma fderiv_cutoffFactor_eq_zero {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) : fderiv ℝ (cutoffFactor hR μ) q = 0 :=
  IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q' => by
    rw [cutoffFactor_eq_one hR hρR q hq hE]; exact cutoffFactor_le_one hR q')

include hμ in
/-- On the ball, over `closedBall 0 ρ` and the band, `(h ∘ γ)'' = 2|v|² + 2⟨x, accel⟩` for
`h = |x|² − ρ²`. -/
lemma accel_ball {ρ : ℝ} (hρR : ρ ≤ R) (q : P3) (hq : q.1 ∈ closedBall 0 ρ)
    (hE : conformalEnergy μ q ∈ band) :
    fderiv ℝ (foliationRate μ hR (ballDefining ρ)) q (cutoffField μ hR q) =
      2 * (‖q.2‖ ^ 2 * (1 + fderiv ℝ μ q.1 q.1) - 2 * fderiv ℝ μ q.1 q.2 * inner ℝ q.1 q.2) := by
  rw [fderiv_foliationRate_ball hμ, fderiv_cutoffFactor_eq_zero hR hρR q hq hE,
    cutoffFactor_eq_one hR hρR q hq hE]
  have hWe : cutoffField μ hR q = cutoffFactor hR μ q • conformalSpray μ q := rfl
  rw [hWe, cutoffFactor_eq_one hR hρR q hq hE, one_smul, inner_accel]
  simp only [zero_apply, zero_mul, one_mul, zero_add, conformalSpray,
    real_inner_self_eq_norm_sq]
  ring

/-- **Flat witness**: `μ = 0`, `h = |x|² − ρ²` is strictly convex along the flow over
`closedBall 0 ρ` (`(h ∘ γ)'' = 2|v|² > 0` on the band). -/
theorem strictlyConvexOver_flat {ρ : ℝ} (hρR : ρ ≤ R) :
    StrictlyConvexOver (fun _ : E3 => (0 : ℝ)) hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball ConformalGeodesicFlow3D.contDiff_zero_fun hR hρR q hq hE]
  have hE' : 3 / 4 ≤ ‖q.2‖ ^ 2 := by simpa [conformalEnergy] using hE.1
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero, mul_one]
  linarith

/-- **Curved witness** (`K ≤ 0`): `μ = ε x₀` with `0 ≤ ε`, `ε (R + 1) ≤ 1/6`; `h = |x|² − ρ²` is
strictly convex along the flow over `closedBall 0 ρ`, `ρ ≤ R`. -/
theorem strictlyConvexOver_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρR : ρ ≤ R) :
    StrictlyConvexOver (tilt ε) hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball (contDiff_tilt ε) hR hρR q hq hE]
  simp only [fderiv_tilt]
  have hx : ‖q.1‖ ≤ ρ := by simpa using hq
  have hs : |ε * q.1 0| ≤ 1 / 6 := by
    rw [abs_mul, abs_of_nonneg hε]
    have := abs_apply_le_norm q.1
    have : ε * |q.1 0| ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
    linarith
  have hs' := abs_le.mp hs
  have hup : Real.exp (2 * tilt ε q.1) ≤ 3 / 2 :=
    (Real.exp_le_exp.mpr (by simp only [tilt]; linarith)).trans exp_third_le
  have hv1 : 1 / 2 ≤ ‖q.2‖ ^ 2 := by
    have := hE.1; simp only [conformalEnergy] at this; nlinarith [sq_nonneg ‖q.2‖]
  have hxv' : |inner ℝ q.1 q.2| ≤ ρ * ‖q.2‖ :=
    (abs_real_inner_le_norm q.1 q.2).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hεv : |ε * q.2 0| ≤ ε * ‖q.2‖ := by
    rw [abs_mul, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm q.2) hε
  have hprod : |ε * q.2 0 * inner ℝ q.1 q.2| ≤ (ε * ‖q.2‖) * (ρ * ‖q.2‖) := by
    rw [abs_mul]; exact mul_le_mul hεv hxv' (abs_nonneg _) (by positivity)
  have h4 : ε * ρ ≤ 1 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hρR hε]
  have h5 : (ε * ‖q.2‖) * (ρ * ‖q.2‖) ≤ ‖q.2‖ ^ 2 / 6 := by
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖q.2‖); nlinarith
  have h3 : ‖q.2‖ ^ 2 * (5 / 6) ≤ ‖q.2‖ ^ 2 * (1 + ε * q.1 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h6 := le_abs_self (ε * q.2 0 * inner ℝ q.1 q.2)
  nlinarith

/-- **The tilt instance with no time window**: `μ = ε x₀` (`K ≤ 0`), `Ω = ball 0 ρ`, `ρ ≤ R`;
only the data hypotheses on `f` remain, and the X-ray transform is over the whole geodesic. -/
theorem exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex {ε : ℝ}
    (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hI : XRayLineVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) (tensorDatum (tilt ε) φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
      ∀ x ∈ ball (0 : E3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x :=
  exists_eq_symDeriv_of_xray_tensor_strictlyConvex (contDiff_tilt ε) hR
    (CurvedPestovNoReturn3D.curvForm_tilt_nonpos ε) (contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR hε hεR hρR)
    hφ ha hb hφE hs hφs hf hfs hfΩ hI

end

end MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
