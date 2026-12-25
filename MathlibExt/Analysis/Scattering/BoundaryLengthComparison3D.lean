/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
public import MathlibExt.Analysis.Scattering.ConformalSimpleCalibration3D
public import MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

/-!
# The length comparison from boundary distances (AH104, rung 2d, step 1)

Rung 2c assumes that no geodesic of the background `g₀ = e^{2μ}δ` is shorter in `g = g₀ + f` than
in `g₀`. Here this is derived from the boundary distances. Let `g₀` be simple on an open set that
contains `closure Ω`, let `f` be supported in `Ω = {h < 0}`, and suppose
`d_{g₀}(p, q) ≤ d_g(p, q)` for `p, q ∈ ∂Ω`, distances being infima over `C¹` curves in
`closure Ω`. A `g₀`-geodesic through `Ω` meets `Ω` in one time interval `(a, b)`. Its part in
`closure Ω` is calibrated, so `b - a ≤ d_{g₀} ≤ d_g`, and `d_g` is at most its `g`-length.

## Main results
* `exists_chord_times`: the time interval, with a point outside `closure Ω` just before it.
* `chord_le_riemDist`: the chord is shortest for `g₀` in `closure Ω`.
* `length_comparison_of_riemDist_le`.
* `exists_gauge_rigidity_of_riemDist_le`: rung 2c with boundary distances in place of the length
  comparison; `exists_gauge_rigidity_of_riemDist_le_tilt` on a ball in `e^{2a x₀}δ`, where
  `isSimpleOn_tilt_ball` gives simplicity.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd)
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D
open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemSpeed riemCurveLen riemDist
  AdmissibleCurve)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (AnisoMatR)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- The metric `e^{2μ}δ + f` as a matrix field. -/
def perturbedMetric (μ : E3 → ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) : AnisoMatR 3 :=
  fun x => Matrix.of fun i j => (if i = j then Real.exp (2 * μ x) else 0) + f i j x

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

lemma continuous_flow_fst (q : P3) : Continuous fun t => (conformalGeodesicFlow hμ hR t q).1 :=
  continuous_fst.comp ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
    (continuous_const.prodMk continuous_id))

/-- **The chord.** A band trajectory that starts in `Ω` is in `Ω` exactly for `t ∈ (a, b)`, it is
on `∂Ω` at `a` and `b`, and for times `t₀ < a` arbitrarily close to `a` it is outside
`closure Ω`. -/
theorem exists_chord_times {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {q : P3} (hq : q.1 ∈ Ω)
    (hE : conformalEnergy μ q ∈ band) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      (∀ t, (conformalGeodesicFlow hμ hR t q).1 ∈ Ω ↔ t ∈ Ioo a b) ∧
      (conformalGeodesicFlow hμ hR a q).1 ∈ frontier Ω ∧
      (conformalGeodesicFlow hμ hR b q).1 ∈ frontier Ω ∧
      ∀ η > 0, ∃ t₀ ∈ Ioo (a - η) a, (conformalGeodesicFlow hμ hR t₀ q).1 ∉ closure Ω := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  set γ := fun t => (conformalGeodesicFlow hμ hR t q).1 with hγ
  have hγc : Continuous γ := continuous_flow_fst hμ hR q
  set A : Set ℝ := {t | γ t ∈ Ω} with hA
  have hAo : IsOpen A := hΩo.preimage hγc
  have h0A : (0 : ℝ) ∈ A := by
    change (conformalGeodesicFlow hμ hR 0 q).1 ∈ Ω
    rwa [conformalGeodesicFlow_zero]
  have hAT : ∀ t ∈ A, |t| ≤ T := fun t ht => by
    by_contra hlt
    have hz := eq_zero_of_le_abs hμ hR hh hfol hΩ hU
      (F := (bandOver μ Ω).indicator fun _ => (1 : ℝ))
      (fun p hp => (mem_of_indicator_ne_zero hp).2) (fun p hp => (mem_of_indicator_ne_zero hp).1)
      (p := q) (subset_closure hq) (not_le.1 hlt).le
    have hb : conformalGeodesicFlow hμ hR t q ∈ bandOver μ Ω :=
      ⟨ht, by rw [conformalGeodesicFlow_energy]; exact hE⟩
    rw [indicator_of_mem hb] at hz
    exact one_ne_zero hz
  have hbb : BddBelow A := ⟨-T, fun t ht => (abs_le.1 (hAT t ht)).1⟩
  have hba : BddAbove A := ⟨T, fun t ht => (abs_le.1 (hAT t ht)).2⟩
  have hhA : ∀ t, t ∈ A ↔ h (γ t) < 0 := fun t => by
    change γ t ∈ Ω ↔ _; rw [hΩ]; rfl
  set a := sInf A with ha
  set b := sSup A with hb
  have haA : a ∉ A := fun hmem => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hAo a hmem
    have : a - ε / 2 ∈ A := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [csInf_le hbb this]
  have hbA : b ∉ A := fun hmem => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hAo b hmem
    have : b + ε / 2 ∈ A := hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [le_csSup hba this]
  have ha0 : a < 0 := (csInf_le hbb h0A).lt_of_ne fun he => haA (by rw [ha, he]; exact h0A)
  have hb0 : 0 < b := (le_csSup hba h0A).lt_of_ne fun he => hbA (by rw [hb, ← he]; exact h0A)
  have hiff : ∀ t, t ∈ A ↔ t ∈ Ioo a b := fun t => by
    constructor
    · intro ht
      exact ⟨(csInf_le hbb ht).lt_of_ne fun he => haA (by rw [ha, he]; exact ht),
        (le_csSup hba ht).lt_of_ne fun he => hbA (by rw [hb, ← he]; exact ht)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t₁, ht₁, h1'⟩ := exists_lt_of_csInf_lt ⟨0, h0A⟩ h1
      obtain ⟨t₂, ht₂, h2'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ h2
      rw [hhA]
      by_contra hc
      exact no_bump_rev hμ hR hh hfol hE h1' h2' ((hhA _).1 ht₁) ((hhA _).1 ht₂).le (not_lt.1 hc)
  have hcl : ∀ t ∈ closure A, γ t ∈ closure Ω := fun t ht =>
    map_mem_closure hγc ht fun _ hs => hs
  have hfr : ∀ t ∈ closure A, t ∉ A → γ t ∈ frontier Ω := fun t ht hn => by
    rw [hΩo.frontier_eq]; exact ⟨hcl t ht, hn⟩
  refine ⟨a, b, ha0, hb0, hiff, hfr a (csInf_mem_closure ⟨0, h0A⟩ hbb) haA,
    hfr b (csSup_mem_closure ⟨0, h0A⟩ hba) hbA, fun η hη => ?_⟩
  by_contra hcon
  push Not at hcon
  have hga : h (γ a) = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => haA ((hhA a).2 hlt))
    have := hcl a (csInf_mem_closure ⟨0, h0A⟩ hbb)
    rw [hΩ] at this; exact CurvedPestovNoReturn3D.le_zero_of_mem_closure hh.continuous this
  have hloc : IsLocalMax (fun t => h (conformalGeodesicFlow hμ hR t q).1) a := by
    filter_upwards [Ioo_mem_nhds (by linarith : a - η < a) (ha0.trans hb0)] with t ht
    change h (γ t) ≤ h (γ a)
    rw [hga]
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have := hcon t ⟨ht.1, hlt⟩
      rw [hΩ] at this; exact CurvedPestovNoReturn3D.le_zero_of_mem_closure hh.continuous this
    · rw [heq, hga]
    · exact ((hhA t).1 ((hiff t).2 ⟨hgt, ht.2⟩)).le
  refine CurvedPestovNoReturn3D.not_isLocalMax_of_convexFoliation hμ hR hh hfol hE hloc
    (by change 0 ≤ h (γ a); rw [hga]) ⟨0, fun he => ?_⟩
  have h1 : h (γ 0) = h (γ a) := he
  have h2 := (hhA 0).1 h0A
  rw [h1, hga] at h2
  exact lt_irrefl _ h2

/-- **The chord is shortest.** If `g₀` is simple on `U ⊇ closure Ω`, the time a unit-speed geodesic
spends in `Ω` is at most the `g₀`-distance in `closure Ω` of its two boundary points. -/
theorem chord_le_riemDist {Ω U : Set E3} (hΩR : Ω ⊆ closedBall 0 R) (hU : IsSimpleOn hμ hR U)
    (hΩU : closure Ω ⊆ U) {q : P3} (hE : conformalEnergy μ q = 1) {a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t ∈ Icc a b, (conformalGeodesicFlow hμ hR t q).1 ∈ closure Ω)
    (hout : ∀ η > 0, ∃ t₀ ∈ Ioo (a - η) a, (conformalGeodesicFlow hμ hR t₀ q).1 ∉ closure Ω) :
    b - a ≤ riemDist (closure Ω) (expConformalMetric μ) (conformalGeodesicFlow hμ hR a q).1
      (conformalGeodesicFlow hμ hR b q).1 := by
  have hγc := continuous_flow_fst hμ hR q
  -- a starting point `p` outside `closure Ω`, joined to the chord inside `U`
  have hopen : IsOpen {t | (conformalGeodesicFlow hμ hR t q).1 ∈ U} := hU.isOpen.preimage hγc
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hopen a (hΩU (hin a ⟨le_rfl, hab⟩))
  obtain ⟨t₀, ht₀, hpΩ⟩ := hout η hη
  have hUt : ∀ t ∈ Icc t₀ b, (conformalGeodesicFlow hμ hR t q).1 ∈ U := fun t ht => by
    rcases le_or_gt a t with h | h
    · exact hΩU (hin t ⟨h, ht.2⟩)
    · exact hηU (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht₀.1])
  set P := conformalGeodesicFlow hμ hR t₀ q with hP
  set p := P.1
  set w := P.2
  have hshift : ∀ s, conformalGeodesicFlow hμ hR s (p, w) =
      conformalGeodesicFlow hμ hR (s + t₀) q := fun s => by
    rw [show ((p, w) : P3) = P from rfl, hP, ← conformalGeodesicFlow_add]
  have hEp : conformalEnergy μ (p, w) = 1 := by
    rw [show ((p, w) : P3) = P from rfl, hP, conformalGeodesicFlow_energy, hE]
  have hEb : conformalEnergy μ (p, w) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hEp]; constructor <;> norm_num
  have hpU : p ∈ U := hUt t₀ ⟨le_rfl, by linarith [ht₀.2]⟩
  have hinU : ∀ s ∈ Icc 0 (b - t₀), (conformalGeodesicFlow hμ hR s (p, w)).1 ∈ U := fun s hs => by
    rw [hshift]; exact hUt _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hball : ∀ s ∈ Icc 0 (b - t₀), ‖(conformalGeodesicFlow hμ hR s (p, w)).1‖ ≤ R :=
    fun s hs => by simpa using hU.subset_ball (hinU s hs)
  have hw0 : w ≠ 0 := fun h => by
    have : conformalEnergy μ (p, w) = 0 := by simp [conformalEnergy, h]
    rw [this] at hEp; exact zero_ne_one hEp
  have hexp : ∀ s ∈ Ioc 0 (b - t₀), expPolar hμ hR p (s • w) =
      (conformalGeodesicFlow hμ hR s (p, w)).1 := fun s hs =>
    expPolar_smul hμ hR hEb hs.1 fun u hu => hball u ⟨hu.1, hu.2.trans hs.2⟩
  have hdom : ∀ s ∈ Ioc 0 (b - t₀), s • w ∈ polarDomain hμ hR p U := by
    intro s hs
    refine ⟨smul_ne_zero hs.1.ne' hw0, fun r hr => ?_⟩
    have hrs : r * s ∈ Ioc 0 (b - t₀) := ⟨mul_pos hr.1 hs.1, by nlinarith [hr.2, hs.2, hs.1]⟩
    rw [smul_smul, hexp _ hrs]
    exact hinU _ ⟨hrs.1.le, hrs.2⟩
  have hval : ∀ s ∈ Ioc 0 (b - t₀),
      polarCalib hμ hR U p (conformalGeodesicFlow hμ hR s (p, w)).1 = s := fun s hs => by
    rw [polarCalib, ← hexp s hs, (hU.bijOn p hpU).injOn.leftInvOn_invFunOn (hdom s hs),
      polarRadius_smul hs.1, polarRadius_eq_sqrt, hEp, Real.sqrt_one, mul_one]
  have hKc : IsCompact (closure Ω) := (isBounded_closedBall.subset hΩR).isCompact_closure
  obtain ⟨u, hu, hueq⟩ := exists_calibration_of_simple hμ hR hU hpU hKc
    fun x hx => ⟨hΩU hx, fun h => hpΩ (h ▸ hx)⟩
  have hut : ∀ t ∈ Icc a b, u (conformalGeodesicFlow hμ hR t q).1 = t - t₀ := fun t ht => by
    rw [hueq _ (hin t ht)]
    have := hval (t - t₀) ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2]⟩
    rwa [hshift, sub_add_cancel] at this
  have hne : ∃ c, AdmissibleCurve (closure Ω) (conformalGeodesicFlow hμ hR a q).1
      (conformalGeodesicFlow hμ hR b q).1 c := by
    refine ⟨fun s => (conformalGeodesicFlow hμ hR (a + (b - a) * s) q).1, by simp, by simp,
      fun s hs => hin _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
    have h1 : ContDiff ℝ 1 (fun p : P3 × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) := by
      exact_mod_cast conformalGeodesicFlow_contDiff hμ hR 1
    exact contDiff_fst.comp (h1.comp (contDiff_const.prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id))))
  obtain ⟨c, hc⟩ := hne
  refine le_csInf ⟨_, ⟨c, hc, rfl⟩⟩ ?_
  rintro _ ⟨c', hc', rfl⟩
  have h1 := sub_le_riemCurveLen hμ.continuous hu hc'
  rw [hut a ⟨le_rfl, hab⟩, hut b ⟨hab, le_rfl⟩] at h1
  linarith

/-- The `g`-length of the chord bounds `d_g` of its endpoints, `g = e^{2μ}δ + f`. -/
theorem riemDist_le_integral {f : Fin 3 → Fin 3 → E3 → ℝ} {S : Set E3} (hSR : S ⊆ closedBall 0 R)
    {q : P3} (hE : conformalEnergy μ q = 1) {a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t ∈ Icc a b, (conformalGeodesicFlow hμ hR t q).1 ∈ S) :
    riemDist S (perturbedMetric μ f) (conformalGeodesicFlow hμ hR a q).1
      (conformalGeodesicFlow hμ hR b q).1 ≤
        ∫ t in a..b, √(1 + ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t q).1 *
          (conformalGeodesicFlow hμ hR t q).2 i * (conformalGeodesicFlow hμ hR t q).2 j) := by
  set W : ℝ → ℝ := fun t => √(1 + ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t q).1 *
    (conformalGeodesicFlow hμ hR t q).2 i * (conformalGeodesicFlow hμ hR t q).2 j) with hW
  set c : ℝ → E3 := fun s => (conformalGeodesicFlow hμ hR (a + (b - a) * s) q).1 with hc
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hadm : AdmissibleCurve S (conformalGeodesicFlow hμ hR a q).1
      (conformalGeodesicFlow hμ hR b q).1 c := by
    refine ⟨by simp [hc], by simp [hc], fun s hs => hin _ (hmem s hs), ?_⟩
    have h1 : ContDiff ℝ 1 (fun p : P3 × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) := by
      exact_mod_cast conformalGeodesicFlow_contDiff hμ hR 1
    exact contDiff_fst.comp (h1.comp (contDiff_const.prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id))))
  have hbdd : BddBelow ((fun γ => riemCurveLen (perturbedMetric μ f) γ 0 1) ''
      {γ | AdmissibleCurve S (conformalGeodesicFlow hμ hR a q).1
        (conformalGeodesicFlow hμ hR b q).1 γ}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨γ, -, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  refine (csInf_le hbdd ⟨c, hadm, rfl⟩).trans (le_of_eq ?_)
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1, riemSpeed (perturbedMetric μ f) (c s) (deriv c s) =
      (b - a) * W (a + (b - a) * s) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hR' : ‖(conformalGeodesicFlow hμ hR (a + (b - a) * s) q).1‖ ≤ R := by
      simpa using hSR (hin _ (hmem s hs))
    have hd := hasDerivAt_flow_fst_of_band hμ hR (q := q)
      (by rw [hE]; constructor <;> norm_num) hR'
    have hi : HasDerivAt (fun s => a + (b - a) * s) (b - a) s := by
      simpa using ((hasDerivAt_id s).const_mul (b - a)).const_add a
    have hd2 : HasDerivAt c ((b - a) • (conformalGeodesicFlow hμ hR (a + (b - a) * s) q).2) s :=
      HasDerivAt.scomp (h := fun s => a + (b - a) * s)
        (g₁ := fun t => (conformalGeodesicFlow hμ hR t q).1) s hd hi
    rw [hd2.deriv]
    set v := (conformalGeodesicFlow hμ hR (a + (b - a) * s) q).2 with hv
    have hEt : Real.exp (2 * μ (c s)) * ‖v‖ ^ 2 = 1 := by
      have : conformalEnergy μ (conformalGeodesicFlow hμ hR (a + (b - a) * s) q) = 1 := by
        rw [conformalGeodesicFlow_energy, hE]
      simpa [conformalEnergy] using this
    have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    rw [hn] at hEt
    have hquad : dotProduct ((b - a) • v).ofLp
        ((perturbedMetric μ f (c s)).mulVec ((b - a) • v).ofLp) =
          (b - a) ^ 2 * (1 + ∑ i, ∑ j, f i j (c s) * v i * v j) := by
      rw [← hEt]
      simp only [perturbedMetric, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three,
        PiLp.smul_apply, smul_eq_mul]
      simp
      ring
    rw [riemSpeed, hquad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [show (fun γ => riemCurveLen (perturbedMetric μ f) γ 0 1) c =
    ∫ s in (0 : ℝ)..1, riemSpeed (perturbedMetric μ f) (c s) (deriv c s) from rfl,
    intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) W (b - a) a
  rw [smul_eq_mul] at this
  rw [this]; simp

/-- **Length comparison from boundary distances.** -/
theorem length_comparison_of_riemDist_le {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hdist : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
      riemDist (closure Ω) (expConformalMetric μ) p p' ≤
        riemDist (closure Ω) (perturbedMetric μ f) p p')
    {x : E3} (hx : x ∈ Ω) {s : E3} (hs : ‖s‖ = 1) :
    ∀ᶠ T in atTop, 2 * T ≤ perturbedLength hμ hR T f x s := by
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  obtain ⟨a, b, ha0, hb0, hiff, hfa, hfb, hout⟩ := exists_chord_times hμ hR hh hfol hΩ hΩR hsc
    (q := q) hx (by rw [hE]; constructor <;> norm_num)
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Icc a b, (conformalGeodesicFlow hμ hR t q).1 ∈ closure Ω := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact frontier_subset_closure hfa
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]; exact frontier_subset_closure hfb
    exact subset_closure ((hiff t).2 ⟨h1, h2⟩)
  have hΩcR : closure Ω ⊆ closedBall 0 R := closure_minimal hΩR isClosed_closedBall
  have hchord : b - a ≤ _ := (chord_le_riemDist hμ hR hΩR hU hΩU hE hab hin hout).trans
    ((hdist _ hfa _ hfb).trans (riemDist_le_integral hμ hR (f := f) hΩcR hE hab hin))
  set W : ℝ → ℝ := fun t => √(1 + ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t q).1 *
    (conformalGeodesicFlow hμ hR t q).2 i * (conformalGeodesicFlow hμ hR t q).2 j) with hW
  have hflow : Continuous fun t => conformalGeodesicFlow hμ hR t q :=
    (conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : ∀ i, Continuous fun t => (conformalGeodesicFlow hμ hR t q).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hflow)
  have hWc : Continuous W := Real.continuous_sqrt.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((hf i j).comp (continuous_fst.comp hflow)).mul (hv i)).mul (hv j)))
  have hW1 : ∀ t, t ∉ Ioo a b → W t = 1 := fun t ht => by
    have h0 : ∀ i j, f i j (conformalGeodesicFlow hμ hR t q).1 = 0 := fun i j => by
      by_contra hne; exact ht ((hiff t).1 (hfΩ i j _ hne))
    simp [hW, h0]
  have hii : ∀ c d, IntervalIntegrable W volume c d := fun c d => hWc.intervalIntegrable c d
  filter_upwards [eventually_ge_atTop (max (-a) b)] with T hT
  have hTa : -T ≤ a := by linarith [(le_max_left (-a) b).trans hT]
  have hTb : b ≤ T := (le_max_right (-a) b).trans hT
  have e1 : ∫ t in (-T)..a, W t = a + T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t fun h => by
      rw [uIcc_of_le hTa] at ht; linarith [ht.2, h.1]]
    simp
  have e2 : ∫ t in b..T, W t = T - b := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t fun h => by
      rw [uIcc_of_le hTb] at ht; linarith [ht.1, h.2]]
    simp
  have e3 : perturbedLength hμ hR T f x s = ∫ t in (-T)..T, W t := rfl
  rw [e3, ← intervalIntegral.integral_add_adjacent_intervals (hii (-T) a) (hii a T),
    ← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b T), e1, e2]
  have hchord' : b - a ≤ ∫ t in a..b, W t := hchord
  linarith

/-- **Local rigidity in semigeodesic gauge from boundary distances.** As
`LocalGaugeRigidity3D.exists_gauge_rigidity`, with the length comparison replaced by
`d_{g₀} ≤ d_g` on `∂Ω × ∂Ω` and with `g₀` simple on some `U ⊇ closure Ω`. -/
theorem exists_gauge_rigidity_of_riemDist_le (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3} (hU : IsSimpleOn hμ hR U)
    (hΩU : closure Ω ⊆ U) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 9 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 9 (f i j) x‖ ≤ ε) →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
        riemDist (closure Ω) (expConformalMetric μ) p p' ≤
          riemDist (closure Ω) (perturbedMetric μ f) p p') →
      (∫ x in Ω, √(perturbedMetric μ f x).det ≤ ∫ x in Ω, √(expConformalMetric μ x).det) →
        perturbedMetric μ f = expConformalMetric μ := by
  obtain ⟨ε, hε, H⟩ := exists_gauge_rigidity hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  refine ⟨ε, hε, fun f hf hfs hfK hfg hf9 hdist hvol => ?_⟩
  have hdet : ∀ x, √(expConformalMetric μ x).det = Real.exp (3 * μ x) := fun x => by
    rw [expConformalMetric, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Real.exp_nat_mul, ← Real.exp_half]
    congr 1; push_cast; ring
  simp only [hdet] at hvol
  have hf0 := H f hf hfs hfK hfg hf9
    (fun x hx s hs => length_comparison_of_riemDist_le hμ hR hh hfol hΩ hΩR hsc hU hΩU
      (fun i j => (hf i j).continuous) (fun i j x hx => hKΩ (hfK i j x hx)) hdist hx hs) hvol
  funext x
  ext i j
  simp only [perturbedMetric, expConformalMetric, Matrix.of_apply, hf0 i j x, add_zero,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The metric `e^{2a x₀}δ` is simple on `ball 0 r`, `0 ≤ a`, `a (R + 1) ≤ 1/6`, `0 < r ≤ R`. -/
theorem isSimpleOn_tilt_ball {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6) {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    IsSimpleOn (CurvedPestovNoReturn3D.contDiff_tilt a) hR (ball (0 : E3) r) := by
  have hsub : ball (0 : E3) r ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)
  have hH : ∀ x : E3, fderiv ℝ (fderiv ℝ (CurvedPestovNoReturn3D.tilt a)) x = 0 := fun x => by
    have : fderiv ℝ (CurvedPestovNoReturn3D.tilt a) =
        fun _ => fderiv ℝ (CurvedPestovNoReturn3D.tilt a) 0 := by
      funext y; ext v
      rw [CurvedPestovNoReturn3D.fderiv_tilt, CurvedPestovNoReturn3D.fderiv_tilt]
    rw [this]; simp
  have hconj : NoConjugatePointsOn (CurvedPestovNoReturn3D.contDiff_tilt a) hR
      (ball (0 : E3) r) :=
    ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hrR) fun x _ X Y =>
        ConformalNoConjugateSmall3D.curvForm_nonneg_of_hessian_zero (hH x) X Y
  have hbdry : IsStrictlyConvexBoundary (CurvedPestovNoReturn3D.tilt a) R
      (fun x : E3 => ‖x‖ ^ 2 - r ^ 2) := by
    refine isStrictlyConvexBoundary_ball R r fun x hx => ?_
    have hx' : ‖x‖ = r := by rwa [sq_eq_sq₀ (norm_nonneg _) hr.le] at hx
    exact (CurvedTomographyVolumeRigidity3D.tilt_mukhometov_criteria ha haR hrR).2.2 x hx'.le
  have hball : ball (0 : E3) r = {x | ‖x‖ ^ 2 - r ^ 2 < 0} := by
    ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hconv := isPolarConvexOn_of_strictlyConvex (CurvedPestovNoReturn3D.contDiff_tilt a) hR
    ((contDiff_norm_sq ℝ).sub contDiff_const) hball hsub hbdry
  obtain ⟨T, -, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver
    (CurvedPestovNoReturn3D.contDiff_tilt a) hR (CurvedPestovNoReturn3D.contDiff_ballDefining r)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hr) isBounded_ball
    (by rw [closure_ball 0 hr.ne']; exact strictlyConvexOver_tilt hR ha haR hrR)
  have hNT' : IsNonTrappingOn (CurvedPestovNoReturn3D.contDiff_tilt a) hR
      (ball (0 : E3) r) T := fun p hp θ hθ => by
    obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure hp) (by rw [hθ]; constructor <;> norm_num)
    refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2⟩, fun hin => hout (subset_closure hin)⟩
    rw [← h0, conformalGeodesicFlow_zero] at hout
    exact hout (subset_closure hp)
  exact isSimpleOn_of_noConjugatePoints_of_convex _ hR isOpen_ball hsub (convex_ball 0 r)
    ⟨0, mem_ball_self hr⟩ hconj hconv hNT'

include hR in
/-- `exists_gauge_rigidity_of_riemDist_le` on a ball in the metric `e^{2a x₀}δ`, `0 ≤ a`,
`a (R + 1) ≤ 1/6`, `0 < ρ < R`; every hypothesis on the background is proved. -/
theorem exists_gauge_rigidity_of_riemDist_le_tilt {a : ℝ} (ha : 0 ≤ a)
    (haR : a * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {K : Set E3}
    (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 9 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 9 (f i j) x‖ ≤ ε) →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball 0 ρ)) (expConformalMetric (CurvedPestovNoReturn3D.tilt a)) p p' ≤
          riemDist (closure (ball 0 ρ)) (perturbedMetric (CurvedPestovNoReturn3D.tilt a) f)
            p p') →
      (∫ x in ball (0 : E3) ρ, √(perturbedMetric (CurvedPestovNoReturn3D.tilt a) f x).det ≤
        ∫ x in ball (0 : E3) ρ, √(expConformalMetric (CurvedPestovNoReturn3D.tilt a) x).det) →
        perturbedMetric (CurvedPestovNoReturn3D.tilt a) f =
          expConformalMetric (CurvedPestovNoReturn3D.tilt a) :=
  exists_gauge_rigidity_of_riemDist_le (CurvedPestovNoReturn3D.contDiff_tilt a) hR
    (CurvedGaugeRigidity3D.pd_tilt a) (CurvedPestovNoReturn3D.curvForm_tilt_nonpos a)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_tilt hR ha haR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR.le))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR ha haR hρR.le)
    (isSimpleOn_tilt_ball hR ha haR hR le_rfl)
    (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρR) hKc hKρ

end

end MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D
