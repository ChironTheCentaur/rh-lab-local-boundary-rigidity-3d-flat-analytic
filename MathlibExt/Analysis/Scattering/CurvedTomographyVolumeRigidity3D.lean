/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
public import MathlibExt.Analysis.Scattering.ConformalCurvedWitness3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDistance3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryVolume3D
public import MathlibExt.Analysis.Scattering.ConformalNoConjugateCurvature3D
public import MathlibExt.Analysis.Scattering.ConformalSimpleFromConvex3D
public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# Curved 3D tensor tomography and volume rigidity for a negatively curved metric (AH99)

This file joins three lines for one conformal metric `g₀ = e^{2μ} δ` on `ℝ³`:

1. **2-tensor tomography** (AH84, #1099/#1124/#1140): the geodesic ray transform of symmetric
   2-tensors is injective up to potential fields, `I₂ f = 0 ⇒ f = dˢW`, `W = 0` on `∂Ω`.
2. **Conformal boundary rigidity** (Mukhometov, AH66E, #1116/#1134): a conformal metric
   `e^{2μ'} δ` with the same boundary distances on `∂Q_L` equals `g₀` on the closed cube.
3. **Volume rigidity** (Croke's corollary, AH66H, #1125/#1147): an arbitrary smooth metric `g'`
   with the same boundary distances has the same volume, `∫_{Q_L} √det g' = ∫_{Q_L} e^{3μ}`.

Only the third item compares `g₀` with a **non-conformal** metric, and it gives equal volume,
not `g' = g₀`: boundary rigidity for general simple metrics in dimension `≥ 3` (Michel's
conjecture) is open and is not claimed here.

## Bridges proved here
* `isNonTrappingBandMetric_conformal`: non-trapping of the conformal flow on the unit shell over
  the closed cube gives non-trapping of the general-metric flow of `G = e^{-2μ} I`
  (momentum conjugacy `toMomentum_conformalGeodesicFlow` of #1115).
* `expConformalMetric_mulVec_conformalCometric`: `g₀ = e^{2μ} I` inverts `G = e^{-2μ} I`.
* `sqrt_det_conformalCometric_inv`: `(√det G)⁻¹ = e^{3μ}`.
* `volume_eq_of_boundaryDist_eq_conformal`: Croke's corollary with `g₁ = g₀` conformal.

## Capstone
* `tilt_tomography_and_rigidity`: for the tilt `μ = ε x₀` (`K ≤ 0`, `0 ≤ ε`, `ε (R + 1) ≤ 1/6`)
  all three conclusions at once. Every geometric hypothesis on `g₀` that the three lines use is
  proved (no conjugate points from `K ≤ 0`, #1156), except `MetricChordsMinimize` and
  `HasBoundaryFirstVariation` for `g₀` (used by Croke via #1147).
  The competing metrics `μ'`, `G'` carry their own hypotheses of the same kind, plus `G' = G₀` on
  `∂Q_L` for the volume statement. For the tilt, `HasBoundaryFirstVariation` has no known proof
  route: geodesics between points of the bottom face leave the cube.
* `bowl_tomography_and_rigidity`: the same three conclusions for the bowl `μ = ε |x|²`
  (`0 ≤ ε`, `12 ε R² ≤ 1`); item 3 via `volume_eq_of_boundaryDist_eq_conformal_simple`, with no
  boundary agreement and simplicity in place of chord minimization. This is the witness for volume
  rigidity: `K < 0` for `ε > 0` (`curvForm_bowl_nonpos`) and every face of the cube is strictly
  convex, so the boundary first-variation route applies. Its no conjugate points (#1156) and
  simplicity on `ball 0 (L''/2) ⊇ closure Q_{L'}` (`bowl_isMetricSimpleOn_ball`, via the bridge
  `isMetricSimpleOn_conformal_ball` and #1150) and its first variation of boundary distances
  (#1166, from simplicity and cube convexity) are proved: **no hypothesis is left on `g₀`**.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

open Real Metric Set Filter _root_.Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (tilt contDiff_tilt fderiv_tilt
  abs_apply_le_norm)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (XRayLineVanishes
  exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv)
open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D (bowl_noConjugatePointsOn_of_subset
  noConjugatePointsOn_of_curvForm_nonneg curvForm_nonneg_of_hessian_zero)

noncomputable section

variable {d : ℕ}

/-! ### Bridges from the conformal flow to the general-metric flow -/

/-- **Non-trapping transfers to the general-metric flow** of `G = e^{-2μ} I`: if every unit
conformal trajectory from the closed cube leaves the open cube, so does every trajectory of the
general-metric flow on the unit shell `H = 1/2`. -/
theorem isNonTrappingBandMetric_conformal {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) {L T : ℝ} (hNT : IsNonTrapping hμ hR L T) :
    IsNonTrappingBandMetric (isCometric_conformal hμ) hR L (1 / 2) (1 / 2) := by
  intro q hq hE
  set p : Phase d := (q.1, Real.exp (-2 * μ q.1) • q.2)
  have hp : toMomentum μ p = q := by
    simp only [toMomentum, p, smul_smul]
    rw [← Real.exp_add, show 2 * μ q.1 + -2 * μ q.1 = 0 by ring, Real.exp_zero, one_smul]
  have hEp : conformalEnergy μ p = 1 := by
    have h := metricHam_toMomentum (μ := μ) p
    rw [hp] at h
    have : metricHam (conformalCometric μ) q = 1 / 2 := le_antisymm hE.2 hE.1
    linarith
  obtain ⟨t, ht, hout⟩ := hNT p (subset_closure hq) hEp
  refine ⟨t, ht.1, ?_⟩
  have h := toMomentum_conformalGeodesicFlow hμ hR t p
  rw [hp] at h
  change (metricFlow (isCometric_conformal hμ) hR t q).1 ∉ openCube d L
  rw [← h]
  exact hout

/-- `g₀ = e^{2μ} I` is the inverse of the cometric `G = e^{-2μ} I`. -/
lemma expConformalMetric_mulVec_conformalCometric (μ : Ed d → ℝ) (x v : Ed d) :
    (expConformalMetric μ x).mulVec (conformalCometric μ x v).ofLp = v.ofLp := by
  simp only [expConformalMetric, conformalCometric, smul_apply,
    ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]
  rw [← Real.exp_add, show 2 * μ x + -2 * μ x = 0 by ring, Real.exp_zero, one_smul]

/-- The Riemannian density of `e^{2μ} δ` on `ℝ³`: `(√det G)⁻¹ = e^{3μ}` for `G = e^{-2μ} I`. -/
lemma sqrt_det_conformalCometric_inv (μ : Ed 3 → ℝ) (x : Ed 3) :
    (Real.sqrt (conformalCometric μ x).det)⁻¹ = Real.exp (3 * μ x) := by
  have hdet : (conformalCometric μ x).det = Real.exp (-2 * μ x) ^ 3 := by
    rw [conformalCometric, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul]
    simp
  rw [hdet, show Real.exp (-2 * μ x) ^ 3 = Real.exp (-3 * μ x) ^ 2 by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]
  ring_nf

/-- **Croke's volume corollary against a conformal metric**: a smooth metric `g'` (cometric
`G'`) with the boundary distances of `g₀ = e^{2μ} δ` on `∂Q_L` and `G' = e^{-2μ} I` on `∂Q_L`
has the volume of `g₀`, `∫_{Q_L} √det g' = ∫_{Q_L} e^{3μ}`. -/
theorem volume_eq_of_boundaryDist_eq_conformal {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hL : 0 < L) (hRL : Real.sqrt 3 * L / 2 ≤ R) {T : ℝ} (hNT : IsNonTrapping hμ hR L T)
    {g' : AnisoMatR 3} (hg' : ∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp)
    (hNT' : IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube 3 L), G' y = conformalCometric μ y)
    (hmin₀ : MetricChordsMinimize (isCometric_conformal hμ) hR (expConformalMetric μ) L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_conformal hμ) hR (expConformalMetric μ) L)
    (hmin' : MetricChordsMinimize hG' hR g' L) (hfv' : HasBoundaryFirstVariation hG' hR g' L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g' p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p') :
    ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * μ x)) := by
  have := volume_eq_of_boundaryDist_eq (by norm_num) hG' (isCometric_conformal hμ) hR hL hRL hg'
    (expConformalMetric_mulVec_conformalCometric μ) hNT'
    (isNonTrappingBandMetric_conformal hμ hR hNT) hbd hmin' hmin₀ hfv' hfv₀ hdist
  simpa only [sqrt_det_conformalCometric_inv] using this

/-- **Croke's volume corollary for a simple conformal `g₀ = e^{2μ} δ`, no boundary agreement**
(via `volume_eq_of_boundaryDist_eq_of_simple` of #1147/#1149/#1150): both metrics simple on open
sets containing `closure Q_{L'}` (`L < L'`) and non-trapping over `Q_L` and `Q_{L'}`. -/
theorem volume_eq_of_boundaryDist_eq_conformal_simple {μ : Ed 3 → ℝ}
    (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {R : ℝ}
    (hR : 0 < R) {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hRL : Real.sqrt 3 * L / 2 ≤ R)
    {T T' : ℝ} (hNT : IsNonTrapping hμ hR L T) (hNTL' : IsNonTrapping hμ hR L' T')
    {U₀ : Set (Ed 3)} (hU₀ : IsMetricSimpleOn (isCometric_conformal hμ) hR U₀)
    (hK₀ : closure (openCube 3 L') ⊆ U₀)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_conformal hμ) hR (expConformalMetric μ) L)
    {g' : AnisoMatR 3} (hg' : ∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp)
    (hNT' : IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2))
    (hNT'' : IsNonTrappingBandMetric hG' hR L' (1 / 2) (1 / 2))
    {U' : Set (Ed 3)} (hU' : IsMetricSimpleOn hG' hR U') (hK' : closure (openCube 3 L') ⊆ U')
    (hfv' : HasBoundaryFirstVariation hG' hR g' L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g' p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p') :
    ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * μ x)) := by
  have := volume_eq_of_boundaryDist_eq_of_simple (by norm_num) hG' (isCometric_conformal hμ) hR hL
    hRL hg' (expConformalMetric_mulVec_conformalCometric μ) hNT'
    (isNonTrappingBandMetric_conformal hμ hR hNT) hLL hU' hU₀ hK' hK₀ hNT''
    (isNonTrappingBandMetric_conformal hμ hR hNTL') hfv' hfv₀ hdist
  simpa only [sqrt_det_conformalCometric_inv] using this

/-! ### Simplicity of a conformal metric, from the conformal exponential map

For `G = e^{-2μ} I` the general-metric exponential map on covectors is the conformal polar
exponential map on vectors: `exp^G_p(ξ) = exp_p(e^{-2μ(p)} ξ)` (momentum conjugacy). So no
conjugate points, polar convexity and non-trapping transfer, and with them simplicity. -/

section ConformalSimple

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

lemma metricNorm_conformal (p ξ : Ed d) :
    metricNorm (conformalCometric μ) p ξ = Real.exp (-μ p) * ‖ξ‖ := by
  have he : Real.exp (-2 * μ p) = Real.exp (-μ p) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [metricNorm]
  simp only [conformalCometric, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [he, ← mul_pow]
  exact Real.sqrt_sq (by positivity)

include hμ in
lemma metricExp_conformal (p ξ : Ed d) :
    metricExp (isCometric_conformal hμ) hR p ξ =
      expPolar hμ hR p (Real.exp (-2 * μ p) • ξ) := by
  have hN : polarRadius μ p (Real.exp (-2 * μ p) • ξ) = metricNorm (conformalCometric μ) p ξ := by
    rw [metricNorm_conformal, polarRadius, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h1 : Real.exp (2 * μ p) * Real.exp (-2 * μ p) = 1 := by
    rw [← Real.exp_add]; simp
  have hD : toMomentum μ (p, polarDir μ p (Real.exp (-2 * μ p) • ξ)) =
      (p, metricDir (conformalCometric μ) p ξ) := by
    refine Prod.ext rfl ?_
    simp only [toMomentum, polarDir, metricDir, hN, smul_smul]
    congr 1
    rw [show Real.exp (2 * μ p) * ((metricNorm (conformalCometric μ) p ξ)⁻¹ *
        Real.exp (-2 * μ p)) = (metricNorm (conformalCometric μ) p ξ)⁻¹ *
          (Real.exp (2 * μ p) * Real.exp (-2 * μ p)) by ring, h1, mul_one]
  unfold metricExp expPolar
  rw [hN, ← hD, ← toMomentum_conformalGeodesicFlow hμ hR]
  rfl

include hμ in
lemma mem_metricPolarDomain_conformal {p : Ed d} {U : Set (Ed d)} {ξ : Ed d} :
    ξ ∈ metricPolarDomain (isCometric_conformal hμ) hR p U ↔
      Real.exp (-2 * μ p) • ξ ∈ polarDomain hμ hR p U := by
  have hc : Real.exp (-2 * μ p) ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · rintro ⟨hξ, h⟩
    refine ⟨smul_ne_zero hc hξ, fun s hs => ?_⟩
    rw [smul_comm s, ← metricExp_conformal hμ hR p (s • ξ)]
    exact h s hs
  · rintro ⟨hξ, h⟩
    refine ⟨fun h0 => hξ (by rw [h0, smul_zero]), fun s hs => ?_⟩
    rw [metricExp_conformal hμ hR, smul_comm]
    exact h s hs

include hμ in
theorem metricNoConjugatePointsOn_conformal {U : Set (Ed d)}
    (h : NoConjugatePointsOn hμ hR U) :
    MetricNoConjugatePointsOn (isCometric_conformal hμ) hR U := by
  intro p hp ξ hξ
  set e : Ed d ≃L[ℝ] Ed d := (LinearEquiv.smulOfNeZero ℝ (Ed d) _
    (Real.exp_pos (-2 * μ p)).ne').toContinuousLinearEquiv
  have hfun : metricExp (isCometric_conformal hμ) hR p = expPolar hμ hR p ∘ e := by
    funext ξ; exact metricExp_conformal hμ hR p ξ
  rw [hfun, e.comp_right_fderiv, ContinuousLinearMap.coe_comp]
  exact (h p hp _ ((mem_metricPolarDomain_conformal hμ hR).1 hξ)).comp e.surjective

include hμ in
theorem isMetricPolarConvexOn_conformal {U : Set (Ed d)} (h : IsPolarConvexOn hμ hR U) :
    IsMetricPolarConvexOn (isCometric_conformal hμ) hR U := by
  intro p hp ξ hξ hseg hend s hs
  have hc := (Real.exp_pos (-2 * μ p)).ne'
  have key := h p hp _ (smul_ne_zero hc hξ) (fun s hs => by
      rw [smul_comm s, ← metricExp_conformal hμ hR]; exact hseg s hs)
    (by rw [← metricExp_conformal hμ hR]; exact hend) s hs
  rw [metricExp_conformal hμ hR, smul_comm]
  exact key

include hμ in
theorem isMetricNonTrappingOn_conformal {U : Set (Ed d)} {T : ℝ}
    (h : IsNonTrappingOn hμ hR U T) :
    IsMetricNonTrappingOn (isCometric_conformal hμ) hR U T := by
  intro p hp θ hθ
  set q : Phase d := (p, Real.exp (-2 * μ p) • θ)
  have hq : toMomentum μ q = (p, θ) := by
    simp only [toMomentum, q, smul_smul]
    rw [← Real.exp_add, show 2 * μ p + -2 * μ p = 0 by ring, Real.exp_zero, one_smul]
  have hEq : conformalEnergy μ q = 1 := by
    have h' := metricHam_toMomentum (μ := μ) q
    rw [hq] at h'
    linarith
  obtain ⟨t, ht, hout⟩ := h p hp _ hEq
  refine ⟨t, ht, ?_⟩
  have h2 := toMomentum_conformalGeodesicFlow hμ hR t q
  rw [hq] at h2
  rw [← h2]
  exact hout

include hμ in
/-- **A conformal metric is simple on a ball** given no conjugate points, polar convexity and
non-trapping of its conformal flow there
(via #1150's `isMetricSimpleOn_of_noConjugatePoints_of_convex`). -/
theorem isMetricSimpleOn_conformal_ball {r T : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hconj : NoConjugatePointsOn hμ hR (ball 0 r)) (hconv : IsPolarConvexOn hμ hR (ball 0 r))
    (hNT : IsNonTrappingOn hμ hR (ball 0 r) T) :
    IsMetricSimpleOn (isCometric_conformal hμ) hR (ball (0 : Ed d) r) :=
  isMetricSimpleOn_of_noConjugatePoints_of_convex (isCometric_conformal hμ) hR isOpen_ball
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)) (convex_ball 0 r)
    ⟨0, mem_ball_self hr⟩ (metricNoConjugatePointsOn_conformal hμ hR hconj)
    (isMetricPolarConvexOn_conformal hμ hR hconv) (isMetricNonTrappingOn_conformal hμ hR hNT)

end ConformalSimple

/-- **The bowl metric is simple on `ball 0 r`** (general-metric sense) for `0 ≤ ε`,
`√3 r ≤ R` and `12 ε (√3 r)² ≤ 1`: no conjugate points for every `ε ≥ 0` (#1156), the ball is
strictly convex (#1134), and the small-gradient non-trapping of #1134 on the cube `Q_{2r}`. -/
theorem bowl_isMetricSimpleOn_ball {ε R r : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hr : 0 < r)
    (hrR : Real.sqrt 3 * r ≤ R) (hεr : 12 * ε * (Real.sqrt 3 * r) ^ 2 ≤ 1) :
    IsMetricSimpleOn (isCometric_conformal (contDiff_bowlFactor (d := 3) ε)) hR
      (ball (0 : Ed 3) r) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrR' : r ≤ R := by nlinarith
  have h2r : 2 * r / 2 = r := by ring
  obtain ⟨T, hNT⟩ := bowl_isNonTrapping (d := 3) (by norm_num) hR hε (L := 2 * r)
    (by rw [h2r]; exact_mod_cast hrR) (by rw [h2r]; exact_mod_cast hεr)
  have hNTon : IsNonTrappingOn (contDiff_bowlFactor (d := 3) ε) hR (ball (0 : Ed 3) r) T :=
    isNonTrappingOn_of_isNonTrapping _ hR hNT (by
      have := ball_subset_openCube (d := 3) (L := 2 * r); rwa [h2r] at this)
  have hUρ : ball (0 : Ed 3) r = {x | ‖x‖ ^ 2 - r ^ 2 < 0} := by
    ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hconv : IsPolarConvexOn (contDiff_bowlFactor (d := 3) ε) hR (ball (0 : Ed 3) r) :=
    isPolarConvexOn_of_strictlyConvex _ hR ((contDiff_norm_sq ℝ).sub contDiff_const) hUρ
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR'))
      (bowl_isStrictlyConvexBoundary (d := 3) hε R r)
  exact isMetricSimpleOn_conformal_ball _ hR hr hrR'
    (bowl_noConjugatePointsOn_of_subset hR hε (ball_subset_ball hrR')) hconv hNTon

/-! ### The tilt `μ = ε x₀` on the cube -/

lemma gradient_tilt (ε : ℝ) (x : Ed 3) :
    gradient (tilt ε) x = ε • (EuclideanSpace.single 0 1 : Ed 3) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient, fderiv_tilt, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

lemma norm_gradient_tilt {ε : ℝ} (hε : 0 ≤ ε) (x : Ed 3) : ‖gradient (tilt ε) x‖ = ε := by
  rw [gradient_tilt, norm_smul, Real.norm_of_nonneg hε]
  simp

/-- The Mukhometov criteria of #1134 hold for the tilt on the ball of radius `B ≤ R`:
`6 ‖x‖ ‖∇μ‖ ≤ 1`, `|μ| ≤ 1`, and `1 + Dμ(x) x > 0`. -/
lemma tilt_mukhometov_criteria {ε R B : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) (hBR : B ≤ R) :
    (∀ x : Ed 3, ‖x‖ ≤ B → 6 * (‖x‖ * ‖gradient (tilt ε) x‖) ≤ 1) ∧
    (∀ x : Ed 3, ‖x‖ ≤ B → |tilt ε x| ≤ 1) ∧
    (∀ x : Ed 3, ‖x‖ ≤ B → -1 < fderiv ℝ (tilt ε) x x) := by
  have hεR' : ε * R ≤ 1 / 6 := by nlinarith
  have hsmall : ∀ x : Ed 3, ‖x‖ ≤ B → |ε * x 0| ≤ 1 / 6 := fun x hx => by
    rw [abs_mul, abs_of_nonneg hε]
    have := abs_apply_le_norm x
    have : ε * |x 0| ≤ ε * R := mul_le_mul_of_nonneg_left (by linarith) hε
    linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [norm_gradient_tilt hε]
    have : ‖x‖ * ε ≤ R * ε := mul_le_mul_of_nonneg_right (hx.trans hBR) hε
    nlinarith
  · simp only [tilt]; linarith [hsmall x hx]
  · rw [fderiv_tilt]; linarith [(abs_le.mp (hsmall x hx)).1]

/-- **AH99 capstone on the negatively curved tilt metric** `g₀ = e^{2εx₀} δ` (`K ≤ 0`), with
`0 ≤ ε`, `ε (R + 1) ≤ 1/6`:

1. **Tensor tomography** on `Ω = ball 0 ρ`, `ρ ≤ R`: a symmetric `C³` tensor `f` supported in
   `Ω` whose geodesic ray transform vanishes is `f = dˢW` with `W = 0` on `∂Ω`.
2. **Conformal rigidity** on the cube `Q_L` (`L < L'`, `√3 L' < L''`, `√3 L''/2 ≤ R`): a conformal
   metric `e^{2μ'} δ` meeting the #1134 criteria with the boundary distances of `g₀` equals `g₀`
   on `closure Q_L`.
3. **Volume rigidity**: a smooth metric `g'` with the boundary distances of `g₀` and `g' = g₀` on
   `∂Q_L` has `∫_{Q_L} √det g' = ∫_{Q_L} e^{3εx₀}`.

Open hypotheses on `g₀`: `MetricChordsMinimize`,
`HasBoundaryFirstVariation` (item 3). Item 1 has none. -/
theorem tilt_tomography_and_rigidity {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hmin₀ : MetricChordsMinimize (isCometric_conformal (contDiff_tilt ε)) hR
      (expConformalMetric (tilt ε)) L)
    (hfv₀ : HasBoundaryFirstVariation (isCometric_conformal (contDiff_tilt ε)) hR
      (expConformalMetric (tilt ε)) L) :
    -- 1. tensor tomography
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ 3 φ → ∀ {a b : ℝ}, 3 / 4 ≤ a → b ≤ 5 / 4 →
      (∀ t, φ t ≠ 0 → t ∈ Icc a b) → ∀ {s : ℝ}, 0 < s → φ (s ^ 2) ≠ 0 →
      ∀ {f : Fin 3 → Fin 3 → Ed 3 → ℝ}, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : Ed 3) ρ) →
      XRayLineVanishes (contDiff_tilt ε) hR (ball (0 : Ed 3) ρ) (tensorDatum (tilt ε) φ f) →
      ∃ W : Fin 3 → Ed 3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : Ed 3) ρ), W k x = 0) ∧
        ∀ x ∈ ball (0 : Ed 3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x) ∧
    -- 2. conformal boundary rigidity
    (∀ {μ' : Ed 3 → ℝ} (hμ' : ContDiff ℝ (⊤ : ℕ∞) μ') {M' : ℝ},
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ' x‖) ≤ 1) →
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ' x| ≤ M') →
      (∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ' x x) →
      NoConjugatePointsOn hμ' hR (ball 0 (L'' / 2)) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (expConformalMetric μ') p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (tilt ε)) p p') →
      ∀ x ∈ closure (openCube 3 L), μ' x = tilt ε x) ∧
    -- 3. volume rigidity against any smooth metric
    (∀ {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {g' : AnisoMatR 3},
      (∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp) →
      IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2) →
      (∀ y ∈ frontier (openCube 3 L), G' y = conformalCometric (tilt ε) y) →
      MetricChordsMinimize hG' hR g' L → HasBoundaryFirstVariation hG' hR g' L →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g' p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (tilt ε)) p p') →
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
        ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * tilt ε x))) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL' : 0 < L' := hL.trans hLL
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  have hB : Real.sqrt 3 * (L'' / 2) ≤ R := hRL
  obtain ⟨hg₀, hM₀, hc₀⟩ := tilt_mukhometov_criteria hε hεR hB
  -- no conjugate points: the tilt is affine, so its curvature form is nonnegative (#1156)
  have hr2 : L'' / 2 ≤ R := le_trans (by nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le]) hRL
  have hH : ∀ x : Ed 3, fderiv ℝ (fderiv ℝ (tilt ε)) x = 0 := fun x => by
    have : fderiv ℝ (tilt ε) = fun _ => fderiv ℝ (tilt ε) 0 := by
      funext y; ext v; rw [fderiv_tilt, fderiv_tilt]
    rw [this]; simp
  have hconj : NoConjugatePointsOn (contDiff_tilt ε) hR (ball 0 (L'' / 2)) :=
    noConjugatePointsOn_of_curvForm_nonneg _ hR (ball_subset_ball hr2)
      fun x _ X Y => curvForm_nonneg_of_hessian_zero (hH x) X Y
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ a b ha hb hφE s hs hφs f hf hfs hfΩ hI
    exact exists_eq_symDeriv_of_xray_tensor_tilt_strictlyConvex hR hε hεR hρ hρR hφ ha hb hφE hs
      hφs hf hfs hfΩ hI
  · intro μ' hμ' M' hg' hM' hc' hconj' hdist
    have hc₀' : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ (tilt ε) x x := by
      intro x hx
      have hx' : ‖x‖ = L'' / 2 := by
        rwa [sq_eq_sq₀ (norm_nonneg _) (by positivity)] at hx
      exact hc₀ x (by rw [hx']; nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le])
    exact mukhometov_conformal_rigidity_3D_curved_ball hμ' (contDiff_tilt ε) hR hL hLL hL'L hRL
      hg' hg₀ hM' hM₀ hc' hc₀' hconj' hconj hdist
  · intro G' hG' g' hg' hNT' hbd hmin' hfv' hdist
    -- non-trapping of the tilt on the unit shell over `closure Q_L`
    have hLL'' : Real.sqrt 3 * L / 2 ≤ R := by
      have : Real.sqrt 3 * L ≤ Real.sqrt 3 * L' :=
        mul_le_mul_of_nonneg_left hLL.le (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le]
    obtain ⟨T, hNT⟩ := isNonTrapping_of_small_gradient (by norm_num) (contDiff_tilt ε) hR (L := L)
      (by exact_mod_cast (show Real.sqrt 3 * (L / 2) ≤ R by linarith))
      (fun x hx => hg₀ x (by
        have : Real.sqrt 3 * (L / 2) ≤ Real.sqrt 3 * (L'' / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
        exact_mod_cast hx.trans (by exact_mod_cast this)))
      (fun x hx => hM₀ x (by
        have : Real.sqrt 3 * (L / 2) ≤ Real.sqrt 3 * (L'' / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
        exact_mod_cast hx.trans (by exact_mod_cast this)))
    exact volume_eq_of_boundaryDist_eq_conformal (contDiff_tilt ε) hG' hR hL hLL'' hNT hg' hNT'
      hbd hmin₀ hfv₀ hmin' hfv' hdist

/-! ### The bowl `μ = ε |x|²` (`K < 0`, every cube face strictly convex) -/

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (curvForm dμ d2μ dotμ nsq)

lemma dμ_bowl (ε : ℝ) (i : Fin 3) (x : Ed 3) : dμ (bowlFactor ε) i x = 2 * ε * x i := by
  simp only [dμ, fderiv_bowlFactor, EuclideanSpace.inner_single_right]
  simp

lemma d2μ_bowl (ε : ℝ) (i j : Fin 3) (x : Ed 3) :
    d2μ (bowlFactor ε) i j x = if i = j then 2 * ε else 0 := by
  have : dμ (bowlFactor ε) j = ⇑((2 * ε) • (EuclideanSpace.proj j : Ed 3 →L[ℝ] ℝ)) := by
    funext y; rw [dμ_bowl]; simp
  simp only [d2μ, this, ContinuousLinearMap.fderiv]
  by_cases h : i = j
  · subst h; simp
  · simp [h, EuclideanSpace.single, Ne.symm h]

/-- **The bowl `e^{2ε|x|²} δ` has non-positive sectional curvature** (`ε ≥ 0`): for orthogonal
`ξ, Y`, `−e^{2μ} curvForm = 4ε|ξ|²|Y|² + ⟨∇μ, ξ × Y⟩² ≥ 0`. -/
theorem curvForm_bowl_nonpos {ε : ℝ} (hε : 0 ≤ ε) (x ξ : Ed 3) (Y : Fin 3 → ℝ)
    (hξY : ∑ i, ξ i * Y i = 0) : curvForm (bowlFactor ε) x ξ Y ≤ 0 := by
  simp only [curvForm, dotμ, nsq, dμ_bowl, d2μ_bowl, Fin.sum_univ_three] at hξY ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ?_
  have hq : (-(2 * ε * x 0)^2*ξ 0*Y 0 + (2 * ε * x 0)^2*ξ 1*Y 1 + (2 * ε * x 0)^2*ξ 2*Y 2
      - 2*(2 * ε * x 0)*(2 * ε * x 1)*ξ 0*Y 1 - 2*(2 * ε * x 0)*(2 * ε * x 1)*ξ 1*Y 0
      - 2*(2 * ε * x 0)*(2 * ε * x 2)*ξ 0*Y 2 - 2*(2 * ε * x 0)*(2 * ε * x 2)*ξ 2*Y 0
      + (2 * ε * x 1)^2*ξ 0*Y 0 - (2 * ε * x 1)^2*ξ 1*Y 1 + (2 * ε * x 1)^2*ξ 2*Y 2
      - 2*(2 * ε * x 1)*(2 * ε * x 2)*ξ 1*Y 2 - 2*(2 * ε * x 1)*(2 * ε * x 2)*ξ 2*Y 1
      + (2 * ε * x 2)^2*ξ 0*Y 0 + (2 * ε * x 2)^2*ξ 1*Y 1
      - (2 * ε * x 2)^2*ξ 2*Y 2) * (ξ 0 * Y 0 + ξ 1 * Y 1 + ξ 2 * Y 2) = 0 := by rw [hξY]; ring
  have h1 : 0 ≤ ε * ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2)) := by
    positivity
  nlinarith [sq_nonneg ((2 * ε * x 0) * (ξ 1 * Y 2 - ξ 2 * Y 1)
      + (2 * ε * x 1) * (ξ 2 * Y 0 - ξ 0 * Y 2) + (2 * ε * x 2) * (ξ 0 * Y 1 - ξ 1 * Y 0))]

lemma bowl_band_pos {ε : ℝ} {q : Phase 3}
    (hE : conformalEnergy (bowlFactor ε) q ∈ CurvedPestovFlowSolution3D.band) : 0 < ‖q.2‖ ^ 2 := by
  have h := hE.1
  simp only [conformalEnergy] at h
  by_contra hc
  have : ‖q.2‖ ^ 2 = 0 := le_antisymm (not_lt.mp hc) (sq_nonneg _)
  rw [this, mul_zero] at h; norm_num at h

/-- **Strict convexity over the ball for the bowl** (`0 ≤ ε`, `4 ε ρ² ≤ 1`, `ρ ≤ R`):
`(h ∘ γ)'' ≥ 2|v|²(1 − 2ε|x|²) > 0` for `h = |x|² − ρ²`. -/
theorem strictlyConvexOver_bowl {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ}
    (hερ : 4 * ε * ρ ^ 2 ≤ 1) (hρR : ρ ≤ R) :
    CurvedPestovStrictConvex3D.StrictlyConvexOver (bowlFactor ε) hR
      (CurvedPestovNoReturn3D.ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [CurvedPestovStrictConvex3D.accel_ball (contDiff_bowlFactor ε) hR hρR q hq hE]
  simp only [fderiv_bowlFactor, real_inner_self_eq_norm_sq]
  have hx : ‖q.1‖ ≤ ρ := by simpa using hq
  have hv := bowl_band_pos hE
  have hcs : ⟪q.1, q.2⟫ ^ 2 ≤ ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by
    have := abs_real_inner_le_norm q.1 q.2
    rw [← mul_pow]; exact sq_le_sq' (by linarith [neg_abs_le ⟪q.1, q.2⟫]) (le_of_abs_le this)
  have hx2 : ‖q.1‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h1 : 4 * ε * ‖q.1‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ 4 * ε),
    mul_le_mul_of_nonneg_left h1 hv.le]

/-- **Tensor tomography on the bowl**: `0 ≤ ε`, `4 ε ρ² ≤ 1`, `ρ ≤ R`, `Ω = ball 0 ρ`; only the
data hypotheses on `f` remain. -/
theorem exists_eq_symDeriv_of_xray_tensor_bowl {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    {ρ : ℝ} (hρ : 0 < ρ) (hερ : 4 * ε * ρ ^ 2 ≤ 1) (hρR : ρ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → Ed 3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : Ed 3) ρ)
    (hI : XRayLineVanishes (contDiff_bowlFactor ε) hR (ball (0 : Ed 3) ρ)
      (tensorDatum (bowlFactor ε) φ f)) :
    ∃ W : Fin 3 → Ed 3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : Ed 3) ρ), W k x = 0) ∧
      ∀ x ∈ ball (0 : Ed 3) ρ, ∀ i j, f i j x = symDeriv (bowlFactor ε) W i j x :=
  CurvedPestovStrictConvex3D.exists_eq_symDeriv_of_xray_tensor_strictlyConvex
    (contDiff_bowlFactor ε) hR (curvForm_bowl_nonpos hε)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_ball (contDiff_bowlFactor ε) hR ρ fun x _ => by
      rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]; positivity)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_bowl hR hε hερ hρR)
    hφ ha hb hφE hs hφs hf hfs hfΩ hI

/-- **AH99 capstone on the negatively curved bowl metric** `g₀ = e^{2ε|x|²} δ` (`K < 0` for
`ε > 0`; every face of the cube is strictly convex), with `0 ≤ ε`, `12 ε R² ≤ 1`. This is the
witness for volume rigidity: the tilt `e^{2εx₀} δ` has no known route to
`HasBoundaryFirstVariation` (geodesics between bottom-face points leave the cube).

1. **Tensor tomography** on `Ω = ball 0 ρ`, `ρ ≤ R`, with no further hypothesis.
2. **Conformal rigidity** on the cube `Q_L` (`L < L'`, `√3 L' < L''`, `√3 L''/2 ≤ R`).
3. **Volume rigidity**: `∫_{Q_L} √det g' = ∫_{Q_L} e^{3ε|x|²}`.

Item 3 uses the simple-metric form of Croke's corollary (#1147/#1149/#1150): no boundary
agreement `g' = g₀` on `∂Q_L` and no chord-minimization hypothesis; each metric is simple on an
open set containing `closure Q_{L'}` and non-trapping over `Q_{L'}`.

No hypothesis on `g₀` is left: curvature, convexity, non-trapping, no conjugate points (#1156),
simplicity (#1150 via `bowl_isMetricSimpleOn_ball`) and first variation (#1166) are all proved.
The competing metrics carry their own hypotheses (for `G'`: simplicity on a neighbourhood of
`closure Q_{L'}`, non-trapping over `Q_L`, `Q_{L'}`, cube convexity). -/
theorem bowl_tomography_and_rigidity {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hεR : 12 * ε * R ^ 2 ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R) :
    -- 1. tensor tomography
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ 3 φ → ∀ {a b : ℝ}, 3 / 4 ≤ a → b ≤ 5 / 4 →
      (∀ t, φ t ≠ 0 → t ∈ Icc a b) → ∀ {s : ℝ}, 0 < s → φ (s ^ 2) ≠ 0 →
      ∀ {f : Fin 3 → Fin 3 → Ed 3 → ℝ}, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : Ed 3) ρ) →
      XRayLineVanishes (contDiff_bowlFactor (d := 3) ε) hR (ball (0 : Ed 3) ρ)
        (tensorDatum (bowlFactor (d := 3) ε) φ f) →
      ∃ W : Fin 3 → Ed 3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : Ed 3) ρ), W k x = 0) ∧
        ∀ x ∈ ball (0 : Ed 3) ρ, ∀ i j, f i j x = symDeriv (bowlFactor (d := 3) ε) W i j x) ∧
    -- 2. conformal boundary rigidity
    (∀ {μ' : Ed 3 → ℝ} (hμ' : ContDiff ℝ (⊤ : ℕ∞) μ') {M' : ℝ},
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ' x‖) ≤ 1) →
      (∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ' x| ≤ M') →
      (∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ' x x) →
      NoConjugatePointsOn hμ' hR (ball 0 (L'' / 2)) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (expConformalMetric μ') p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor (d := 3) ε)) p p') →
      ∀ x ∈ closure (openCube 3 L), μ' x = bowlFactor (d := 3) ε x) ∧
    -- 3. volume rigidity against any smooth metric
    (∀ {G' : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG' : IsCometric G') {g' : AnisoMatR 3},
      (∀ x v, (g' x).mulVec (G' x v).ofLp = v.ofLp) →
      IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2) →
      IsNonTrappingBandMetric hG' hR L' (1 / 2) (1 / 2) →
      ∀ {U' : Set (Ed 3)}, IsMetricSimpleOn hG' hR U' → closure (openCube 3 L') ⊆ U' →
      IsMetricCubeConvex hG' hR L →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g' p p' =
          riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor (d := 3) ε)) p p') →
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.sqrt (G' x).det)⁻¹ =
        ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (3 * bowlFactor (d := 3) ε x))) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL' : 0 < L' := hL.trans hLL
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  have hR2 : ∀ r : ℝ, 0 ≤ r → r ≤ R → 12 * ε * r ^ 2 ≤ 1 := fun r hr hrR => by
    have := pow_le_pow_left₀ hr hrR 2; nlinarith
  have hB0 : 0 ≤ Real.sqrt 3 * (L'' / 2) := by positivity
  have hεB := hR2 _ hB0 hRL
  have hr2 : L'' / 2 ≤ R := le_trans (by nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le]) hRL
  -- no conjugate points for every `ε ≥ 0` (#1156)
  have hconj : NoConjugatePointsOn (contDiff_bowlFactor (d := 3) ε) hR (ball 0 (L'' / 2)) :=
    bowl_noConjugatePointsOn_of_subset hR hε (ball_subset_ball hr2)
  -- simple on `ball 0 (L'' / 2) ⊇ closure Q_{L'}`
  have hU₀ := bowl_isMetricSimpleOn_ball hR hε (r := L'' / 2) (by positivity) hRL hεB
  have hK₀ : closure (openCube 3 L') ⊆ ball 0 (L'' / 2) :=
    (closure_minimal (openCube_three_subset_closedBall (L := L') le_rfl)
      isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
  have hg₀ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) →
      6 * (‖x‖ * ‖gradient (bowlFactor ε) x‖) ≤ 1 := fun x hx => by
    rw [gradient_bowlFactor, norm_smul, Real.norm_of_nonneg (by linarith)]
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    nlinarith
  have hM₀ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) →
      |bowlFactor ε x| ≤ ε * (Real.sqrt 3 * (L'' / 2)) ^ 2 := fun x hx => by
    rw [bowlFactor, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hε
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ a b ha hb hφE s hs hφs f hf hfs hfΩ hI
    exact exists_eq_symDeriv_of_xray_tensor_bowl hR hε hρ (by nlinarith [hR2 ρ hρ.le hρR]) hρR
      hφ ha hb hφE hs hφs hf hfs hfΩ hI
  · intro μ' hμ' M' hg' hM' hc' hconj' hdist
    have hc₀' : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ (bowlFactor ε) x x := by
      intro x _
      rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]
      have := sq_nonneg ‖x‖; nlinarith
    exact mukhometov_conformal_rigidity_3D_curved_ball hμ' (contDiff_bowlFactor ε) hR hL hLL
      hL'L hRL hg' hg₀ hM' hM₀ hc' hc₀' hconj' hconj hdist
  · intro G' hG' g' hg' hNT' hNT'' U' hU' hK' hconv' hdist
    have hL'B : Real.sqrt 3 * (L' / 2) ≤ Real.sqrt 3 * (L'' / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hs3 hL''.le])
        (Real.sqrt_nonneg _)
    have hL'R : Real.sqrt 3 * (L' / 2) ≤ R := hL'B.trans hRL
    have hLR : Real.sqrt 3 * (L / 2) ≤ R :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) hL'R
    obtain ⟨T, hNT⟩ := bowl_isNonTrapping (d := 3) (by norm_num) hR hε (L := L)
      (by exact_mod_cast hLR) (by exact_mod_cast hR2 _ (by positivity) hLR)
    obtain ⟨T', hNTL'⟩ := bowl_isNonTrapping (d := 3) (by norm_num) hR hε (L := L')
      (by exact_mod_cast hL'R) (by exact_mod_cast hR2 _ (by positivity) hL'R)
    have hLR' : Real.sqrt 3 * L / 2 ≤ R := by linarith
    have hQL : ∀ {U : Set (Ed 3)}, closure (openCube 3 L') ⊆ U → closure (openCube 3 L) ⊆ U :=
      fun h => (closure_mono (openCube_mono hLL.le)).trans h
    -- first variation of boundary distances (#1166): simple + non-trapping + cube convexity
    have hfv₀ := hasBoundaryFirstVariation_of_simple (isCometric_conformal
      (contDiff_bowlFactor (d := 3) ε)) hR hL (by exact_mod_cast hLR')
      (isNonTrappingBandMetric_conformal _ hR hNT) hU₀ (hQL hK₀)
      (isMetricCubeConvex_bowl (contDiff_bowlFactor (d := 3) ε) hR hε rfl)
      (expConformalMetric_mulVec_conformalCometric _)
    have hfv' := hasBoundaryFirstVariation_of_simple hG' hR hL (by exact_mod_cast hLR') hNT' hU'
      (hQL hK') hconv' hg'
    exact volume_eq_of_boundaryDist_eq_conformal_simple (contDiff_bowlFactor ε) hG' hR hL hLL
      hLR' hNT hNTL' hU₀ hK₀ hfv₀ hg' hNT' hNT'' hU' hK' hfv' hdist

end

end MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D
