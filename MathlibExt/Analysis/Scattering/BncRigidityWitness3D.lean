/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncChartChords3D

/-!
# The analytic rigidity theorem is not vacuous (BR2 J9e witness)

An explicit metric meeting every hypothesis of `pb_eq_near_of_analytic_of_riemDist_eq'`:
`g = dx₀² + f(x₀) (dx₁² + dx₂²)` on `ℝ³` with `f(t) = 2 - t / (1 + t²)` (between `3/2` and `5/2`,
real analytic, `f'(0) = -1`), taken for both metrics, with `M = {x₀ ≥ 0}`, `V = ℝ³`, `y = 0`,
`R = 1`. Vertical lines are unit-speed normal geodesics, so the boundary normal chart is the
identity on the unit ball, the tangential block is `f(t) I`, and the boundary is strictly convex
(`∂ₙ(f I) = -I`).

* `rigidity_hypotheses_witness`: the theorem applies to this pair; every hypothesis is discharged.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncRigidityWitness3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BncMetricFlow3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D

noncomputable section

local notation "E3" => Ed 3

/-! ## The profile `f` -/

/-- The tangential factor `f(t) = 2 - t / (1 + t²)`. -/
def wf (t : ℝ) : ℝ := 2 - t / (1 + t ^ 2)

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma wf_pos (t : ℝ) : 0 < wf t := by
  have h1 := one_add_sq_pos t
  have : t / (1 + t ^ 2) < 2 := by
    rw [div_lt_iff₀ h1]; nlinarith [sq_nonneg (t - 1)]
  unfold wf; linarith

lemma contDiff_wf : ContDiff ℝ (⊤ : ℕ∞) wf :=
  contDiff_const.sub (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
    fun t => (one_add_sq_pos t).ne')

lemma analyticAt_wf (t : ℝ) : AnalyticAt ℝ wf t :=
  analyticAt_const.sub (analyticAt_id.div (analyticAt_const.add (analyticAt_id.pow 2))
    (one_add_sq_pos t).ne')

lemma hasDerivAt_wf_zero : HasDerivAt wf (-1) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).div (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1)
    (one_add_sq_pos 0).ne'
  have := h.const_sub 2
  convert this using 1
  · funext t; simp [wf]
  · simp

/-! ## The metric `P₀ + c (1 - P₀)` -/

/-- The projection `u ↦ u₀ e₀`. -/
def P0 : E3 →L[ℝ] E3 := (EuclideanSpace.proj (0 : Fin 3)).smulRight e0

/-- `mk c = diag(1, c, c)`. -/
def mk (c : ℝ) : E3 →L[ℝ] E3 := P0 + c • (ContinuousLinearMap.id ℝ E3 - P0)

lemma mk_apply (c : ℝ) (u : E3) (i : Fin 3) :
    mk c u i = if i = 0 then u 0 else c * u i := by
  fin_cases i <;> simp [mk, P0, e0]

lemma inner_mk (c : ℝ) (u w : E3) :
    ⟪mk c u, w⟫ = u 0 * w 0 + c * (u 1 * w 1 + u 2 * w 2) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, mk_apply, RCLike.inner_apply, conj_trivial]
  simp; ring

lemma mk_comp (a b : ℝ) : (mk a).comp (mk b) = mk (a * b) := by
  ext u i
  simp only [ContinuousLinearMap.comp_apply]
  rw [mk_apply, mk_apply, mk_apply, mk_apply]
  split_ifs <;> simp_all [mul_assoc]

lemma mk_one : mk 1 = ContinuousLinearMap.id ℝ E3 := by
  ext u i; rw [mk_apply]; split_ifs <;> simp_all

lemma isCometric_mk {c : E3 → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hpos : ∀ x, 0 < c x) :
    IsCometric fun x => mk (c x) where
  smooth := contDiff_const.add (hc.smul contDiff_const)
  symm x u w := by rw [inner_mk, real_inner_comm, inner_mk]; ring
  pos x u hu := by
    rw [real_inner_comm, inner_mk]
    have hc := hpos x
    by_cases h0 : u 0 = 0
    · have : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra h; push Not at h; apply hu; ext i; fin_cases i <;> simp [h0, h.1, h.2]
      rcases this with h | h
      · have := mul_pos hc (add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg (u 2)))
        nlinarith [mul_self_nonneg (u 0)]
      · have := mul_pos hc (add_pos_of_nonneg_of_pos (mul_self_nonneg (u 1)) (mul_self_pos.2 h))
        nlinarith [mul_self_nonneg (u 0)]
    · have := mul_self_pos.2 h0
      nlinarith [mul_nonneg hc.le (add_nonneg (mul_self_nonneg (u 1)) (mul_self_nonneg (u 2)))]

/-- The cometric `G = diag(1, 1/f(x₀), 1/f(x₀))`. -/
def wG (x : E3) : E3 →L[ℝ] E3 := mk (wf (x 0))⁻¹

/-- The metric `g = diag(1, f(x₀), f(x₀))`. -/
def wg (x : E3) : E3 →L[ℝ] E3 := mk (wf (x 0))

lemma contDiff_wf0 : ContDiff ℝ (⊤ : ℕ∞) fun x : E3 => wf (x 0) :=
  contDiff_wf.comp (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff

lemma isCometric_wG : IsCometric wG :=
  isCometric_mk (contDiff_wf0.inv fun _ => (wf_pos _).ne') fun _ => inv_pos.2 (wf_pos _)

lemma isCometric_wg : IsCometric wg := isCometric_mk contDiff_wf0 fun _ => wf_pos _

lemma wg_comp_wG (x : E3) : (wg x).comp (wG x) = ContinuousLinearMap.id ℝ E3 := by
  rw [wg, wG, mk_comp, mul_inv_cancel₀ (wf_pos _).ne', mk_one]

/-! ## Vertical lines are the normal geodesics; the chart is the identity -/

lemma wG_e0 (z : E3) : wG z e0 = e0 := by
  ext i; rw [wG, mk_apply]; split_ifs with h <;> simp [e0, h]

lemma metricHam_wG_e0 (z : E3) : metricHam wG (z, e0) = 1 / 2 := by
  simp only [metricHam, wG_e0]; simp [e0]

lemma hamField_wG_e0 (z : E3) : hamField (metricHam wG) (z, e0) = (e0, 0) := by
  have hm : momGrad (metricHam wG) (z, e0) = e0 := by
    rw [momGrad_metricHam isCometric_wG]; exact wG_e0 z
  have hp : posGrad (metricHam wG) (z, e0) = 0 := by
    refine ext_inner_right ℝ fun b => ?_
    rw [inner_posGrad, inner_zero_left]
    set q : Phase 3 := (z, e0)
    have hline : HasDerivAt (fun s : ℝ => q + s • (b, (0 : E3))) (b, (0 : E3)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b, (0 : E3))).const_add q
    have h1 := ((contDiff_metricHam isCometric_wG.smooth).differentiable (by simp) q).hasFDerivAt
    rw [show q = q + (0 : ℝ) • (b, (0 : E3)) by simp] at h1
    have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
    rw [zero_smul, add_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => metricHam wG (q + s • (b, (0 : E3))))
        (fderiv ℝ (metricHam wG) q (b, 0)) 0 := h1
    have hconst : (fun s : ℝ => metricHam wG (q + s • (b, (0 : E3)))) = fun _ => 1 / 2 := by
      funext s
      have : q + s • (b, (0 : E3)) = (z + s • b, e0) := by simp [q]
      rw [this, metricHam_wG_e0]
    rw [hconst] at h2
    exact ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).unique h2).symm
  rw [hamField, hm, hp, neg_zero]

/-- Along a vertical segment inside the ball, the flow from `(z, e₀)` is the line. -/
lemma metricFlow_wG_line {R : ℝ} (hR : 0 < R) {z : E3} {T : ℝ}
    (hball : ∀ s ∈ Icc 0 T, ‖z + s • e0‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow isCometric_wG hR s (z, e0) = (z + s • e0, e0) := by
  intro s hs
  have h := hamFlow_eq_of_hamilton (contDiff_metricHam isCometric_wG.smooth) hR
    (isCoerciveOn_metricHam isCometric_wG R) (q := ((z, e0) : Phase 3))
    (by rw [metricHam_wG_e0]; norm_num)
    (γ := fun s : ℝ => ((z + s • e0, e0) : Phase 3)) (by simp)
    (fun s hs => ⟨hball s hs, by
      rw [hamField_wG_e0]
      exact (((hasDerivAt_id s).smul_const e0).const_add z).prodMk (hasDerivAt_const s e0)
        |>.congr_deriv (by simp)⟩) s hs
  exact h.symm

lemma norm_add_e0_le {x : E3} {s : ℝ} (h : |x 0 + s| ≤ |x 0|) : ‖x + s • e0‖ ≤ ‖x‖ := by
  have h2 : (x 0 + s) ^ 2 ≤ x 0 ^ 2 := sq_le_sq.2 h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs]
  simp [e0]; linarith

lemma bncNorm_wG (z : E3) : bncNorm wG z = 1 := by
  rw [bncNorm, wG_e0]; simp [e0]

/-- **The boundary normal chart of `g` is the identity on `closedBall 0 R`.** -/
theorem bncMap_wG {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ ≤ R) :
    bncMap isCometric_wG hR x = x := by
  have hb : gaugeBase 0 x = x - x 0 • e0 := by simp [gaugeBase]
  simp only [bncMap, bncDatum, bncNorm_wG, one_smul]
  rcases le_or_gt 0 (x 0) with h | h
  · rw [metricFlow_wG_line hR (T := x 0) (fun s hs => ?_) _ ⟨h, le_rfl⟩, hb, sub_add_cancel]
    rw [hb, show x - x 0 • e0 + s • e0 = x + (s - x 0) • e0 by rw [sub_smul]; abel]
    refine (norm_add_e0_le ?_).trans hx
    rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ x 0 + (s - x 0)), abs_of_nonneg h]; linarith [hs.2]
  · have hl := metricFlow_wG_line hR (z := x) (T := -x 0) (fun s hs => by
      refine (norm_add_e0_le ?_).trans hx
      rw [abs_of_nonpos (by linarith [hs.2]), abs_of_neg h]; linarith [hs.1]) (-x 0)
      ⟨by linarith, le_rfl⟩
    rw [show x + -x 0 • e0 = gaugeBase 0 x by rw [hb, neg_smul, sub_eq_add_neg]] at hl
    rw [← hl, ← metricFlow_add, add_neg_cancel, metricFlow_zero]

/-! ## The tangential block is `f(t) I` -/

/-- The model boundary normal form `H(a, t) = f(t) I`. -/
def wH (_a : V2) (t : ℝ) : V2 →L[ℝ] V2 := wf t • ContinuousLinearMap.id ℝ V2

lemma fderiv_bncMap_wG {R : ℝ} (hR : 0 < R) {x : E3} (hx : ‖x‖ < R) :
    fderiv ℝ (bncMap isCometric_wG hR) x = ContinuousLinearMap.id ℝ E3 := by
  have h : bncMap isCometric_wG hR =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)) fun z hz =>
      bncMap_wG hR (mem_ball_zero_iff.1 hz).le
  rw [h.fderiv_eq, fderiv_id]

theorem chartTan_wg {R : ℝ} (hR : 0 < R) {a : V2} {t : ℝ} (h : ‖emb a t‖ < R) :
    chartTan isCometric_wG hR wg a t = wH a t := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [inner_chartTan, pb, bncMap_wG hR h.le, fderiv_bncMap_wG hR h]
  simp only [ContinuousLinearMap.id_apply, wg, inner_mk, tanIncl_apply, wH,
    smul_apply, inner_smul_left, RCLike.conj_to_real]
  have e : (emb u 0) 1 * (emb v 0) 1 + (emb u 0) 2 * (emb v 0) 2 = ⟪u, v⟫ := by
    simp [emb, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [emb_zero, emb_zero, mul_zero, zero_add, e, emb_zero]

lemma chartTan_wg_box :
    ∀ a : V2, ∀ t : ℝ, dist a 0 < 1 / 2 → |t| < 1 / 2 →
      chartTan isCometric_wG one_pos wg a t = wH a t := by
  intro a t ha ht
  refine chartTan_wg one_pos ?_
  rw [dist_zero_right] at ha
  have h1 := norm_emb_sq a t
  have h2 : t ^ 2 < 1 / 4 := by nlinarith [abs_nonneg t, sq_abs t]
  have h3 : ‖a‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg a]
  nlinarith [norm_nonneg (emb a t)]

lemma dNor_wH (a : V2) : dNor wH a 0 = (-1 : ℝ) • ContinuousLinearMap.id ℝ V2 := by
  have hF : DifferentiableAt ℝ (unc2 wH) (a, 0) :=
    ((contDiff_wf.differentiable (by simp)).comp differentiable_snd |>.smul_const
      (ContinuousLinearMap.id ℝ V2)) (a, 0)
  have hline : HasDerivAt (fun s : ℝ => ((a, s) : V2 × ℝ)) ((0 : V2), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 a).prodMk (hasDerivAt_id 0)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun s : ℝ => wH a s) ((-1 : ℝ) • ContinuousLinearMap.id ℝ V2) 0 := by
    change HasDerivAt (fun s : ℝ => wf s • ContinuousLinearMap.id ℝ V2) _ 0
    exact hasDerivAt_wf_zero.smul_const (ContinuousLinearMap.id ℝ V2)
  exact h1.unique h2

lemma wH_convex (a : V2) (w : V2) (hw : w ≠ 0) : ⟪dNor wH a 0 w, w⟫ < 0 := by
  rw [dNor_wH, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  nlinarith [norm_pos_iff.2 hw]

lemma analyticAt_wH : AnalyticAt ℝ (unc2 wH) ((0 : V2), (0 : ℝ)) := by
  have h : AnalyticAt ℝ (fun p : V2 × ℝ => wf p.2) ((0 : V2), (0 : ℝ)) :=
    AnalyticAt.comp (f := fun p : V2 × ℝ => p.2) (x := ((0 : V2), (0 : ℝ))) (analyticAt_wf 0)
      analyticAt_snd
  exact h.smul analyticAt_const

/-- **The analytic rigidity theorem is not vacuous.** `pb_eq_near_of_analytic_of_riemDist_eq'`
applies to `g = ĝ = dx₀² + f(x₀)(dx₁² + dx₂²)`, `f(t) = 2 - t/(1+t²)`, with `M = {x₀ ≥ 0}`,
`V = ℝ³`, `y = 0`, `R = 1`: every hypothesis is proved here. -/
theorem rigidity_hypotheses_witness :
    ∃ r > 0, ∀ a : V2, ∀ t : ℝ, dist a 0 < r → |t| < r → ∀ u : E3,
      pb isCometric_wG one_pos wg (emb a t) u u = pb isCometric_wG one_pos wg (emb a t) u u :=
  pb_eq_near_of_analytic_of_riemDist_eq' isCometric_wG isCometric_wG one_pos isCometric_wg
    isCometric_wg wg_comp_wG wg_comp_wG (y := 0)
    (by rw [show emb (0 : V2) 0 = 0 by ext i; fin_cases i <;> simp [emb]]; simp)
    (M := {x : E3 | 0 ≤ x 0}) isOpen_univ (mem_univ _) (by simp)
    ⟨1, one_pos, fun _ _ _ _ => rfl⟩
    ⟨1 / 2, by norm_num, fun a ha w hw => by
      rw [dNor_eq_of_agree chartTan_wg_box ha]; exact wH_convex a w hw⟩
    (fun w hw => by
      rw [dNor_eq_of_agree chartTan_wg_box (by simp : dist (0 : V2) 0 < 1 / 2)]
      exact wH_convex 0 w hw)
    (analyticAt_wH.congr (eventuallyEq_unc2 chartTan_wg_box (by simp)).symm)
    (analyticAt_wH.congr (eventuallyEq_unc2 chartTan_wg_box (by simp)).symm)

end

end MathlibExt.Analysis.Scattering.BncRigidityWitness3D
