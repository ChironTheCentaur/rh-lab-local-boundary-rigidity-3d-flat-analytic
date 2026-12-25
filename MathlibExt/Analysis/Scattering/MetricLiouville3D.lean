/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
public import MathlibExt.Analysis.Scattering.ConformalLiouville3D

/-!
# Liouville's Theorem for the Geodesic Flow of a General Metric (AH66H, rung G2)

For the Hamiltonian flow `hamFlow` of any `C^∞` Hamiltonian `H` on `(x, ξ) ∈ ℝ^d × ℝ^d`
(AH66H, `MetricGeodesicFlow3D`), and in particular for the geodesic flow `metricFlow` of a
general smooth metric `g = G⁻¹`, the plain Lebesgue measure `dx dξ` is preserved along
trajectories that stay in the ball where the spatial cut-off is `1`. No weight is needed: in
momentum coordinates the Liouville measure is `dx dξ` (the conformal weight `e^{2dμ}` of
`ConformalLiouville3D` is exactly the Jacobian of `ξ = e^{2μ} v`).

## Main results
* `trace_fderiv_hamField`: `tr D X_H = 0` for every `C²` Hamiltonian (symmetry of the second
  derivative, `ContDiffAt.isSymmSndFDerivAt`).
* `trace_fderiv_hamCutoffField`: the same for the cut-off field in `closedBall 0 R`, where the
  spatial cut-off has a maximum and `ψ(H)` is constant along `X_H`.
* `det_fderiv_hamFlow`: if `|x(s)| ≤ R` on `[0, T]`, then `det Dφ_T(q) = 1`.
* `volume_image_hamFlow` and `volume_image_metricFlow`: for a measurable set `A` of initial
  data whose trajectories stay in `closedBall 0 R` on `[0, T]`, `vol (φ_T '' A) = vol A`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-! ## `tr D X_H = 0` -/

lemma differentiableAt_hamField {H : Phase d → ℝ} (hH : ContDiff ℝ 2 H) (q : Phase d) :
    DifferentiableAt ℝ (hamField H) q :=
  ((contDiff_hamField (n := 1) (hH.of_le (by norm_num))).differentiable (by simp)) q

/-- The `x`-component of `D X_H(q) h`, tested against `e`, is `D²H(q)(h, (0, e))`. -/
lemma inner_fderiv_hamField_fst {H : Phase d → ℝ} (hH : ContDiff ℝ 2 H) (q h : Phase d)
    (e : Ed d) :
    ⟪e, (fderiv ℝ (hamField H) q h).1⟫ = fderiv ℝ (fderiv ℝ H) q h ((0 : Ed d), e) := by
  have hX := (differentiableAt_hamField hH q).hasFDerivAt
  have h1 := ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))).hasFDerivAt.comp q hX
  have hD : DifferentiableAt ℝ (fderiv ℝ H) q :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) q
  have h2 := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : Ed d), e) q)
  have hfun : (⇑((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))) ∘ hamField H) =
      fun y => fderiv ℝ H y ((0 : Ed d), e) := by
    funext y
    change ⟪e, (hamField H y).1⟫ = _
    rw [hamField, real_inner_comm, inner_momGrad]
  rw [hfun] at h1
  have := congrArg (fun L : Phase d →L[ℝ] ℝ => L h) (h1.unique h2)
  simpa using this

/-- The `ξ`-component of `D X_H(q) h`, tested against `e`, is `-D²H(q)(h, (e, 0))`. -/
lemma inner_fderiv_hamField_snd {H : Phase d → ℝ} (hH : ContDiff ℝ 2 H) (q h : Phase d)
    (e : Ed d) :
    ⟪e, (fderiv ℝ (hamField H) q h).2⟫ = -fderiv ℝ (fderiv ℝ H) q h (e, (0 : Ed d)) := by
  have hX := (differentiableAt_hamField hH q).hasFDerivAt
  have h1 := ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ (Ed d) (Ed d))).hasFDerivAt.comp q hX
  have hD : DifferentiableAt ℝ (fderiv ℝ H) q :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) q
  have h2 := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (e, (0 : Ed d)) q)).neg
  have hfun : (⇑((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ (Ed d) (Ed d))) ∘ hamField H) =
      fun y => -fderiv ℝ H y (e, (0 : Ed d)) := by
    funext y
    change ⟪e, (hamField H y).2⟫ = _
    rw [hamField, inner_neg_right, real_inner_comm, inner_posGrad]
  rw [hfun] at h1
  have := congrArg (fun L : Phase d →L[ℝ] ℝ => L h) (h1.unique h2)
  simpa using this

/-- **Hamiltonian fields are divergence free:** `tr D X_H(q) = 0` for every `C²` Hamiltonian. -/
theorem trace_fderiv_hamField {H : Phase d → ℝ} (hH : ContDiff ℝ 2 H) (q : Phase d) :
    LinearMap.trace ℝ (Phase d) (fderiv ℝ (hamField H) q : Phase d →ₗ[ℝ] Phase d) = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ H q := hH.contDiffAt.isSymmSndFDerivAt (by simp)
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [trace_prod_eq, LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe]
  rw [inner_fderiv_hamField_fst hH, inner_fderiv_hamField_snd hH, hsymm]
  ring

/-! ## The cut-off field -/

section Flow

variable {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
  (hc : IsCoerciveOn H R)

include hH in
/-- Where the spatial cut-off is `1`, `D c · X_H = 0` for the scalar cut-off `c = χ(x) ψ(H)`:
`χ` has a maximum there and `H` is conserved by `X_H`. -/
lemma fderiv_hamCutoffScalar {q : Phase d} (hq : ‖q.1‖ ≤ R) :
    fderiv ℝ (fun p : Phase d => spaceBump hR p.1 * hamBump (H p)) q (hamField H q) = 0 := by
  have hχd : DifferentiableAt ℝ (fun x : Ed d => spaceBump hR x) q.1 :=
    ((spaceBump hR).contDiff (n := 1)).differentiable (by simp) _
  have hχ1 : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  have hmax : IsLocalMax (fun x : Ed d => spaceBump hR x) q.1 :=
    Filter.Eventually.of_forall fun x => by
      change spaceBump hR x ≤ spaceBump hR q.1
      rw [hχ1]; exact (spaceBump hR).le_one
  have hχ0 : fderiv ℝ (fun x : Ed d => spaceBump hR x) q.1 = 0 := hmax.fderiv_eq_zero
  have hHd : DifferentiableAt ℝ H q := (hH.differentiable (by simp)) q
  have hψd : DifferentiableAt ℝ (fun e : ℝ => hamBump e) (H q) :=
    (hamBump.contDiff (n := 1)).differentiable (by simp) _
  have hfst : HasFDerivAt (fun p : Phase d => spaceBump hR p.1)
      ((fderiv ℝ (fun x : Ed d => spaceBump hR x) q.1).comp
        (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))) q :=
    hχd.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt
  have hψH : HasFDerivAt (fun p : Phase d => hamBump (H p))
      ((fderiv ℝ (fun e : ℝ => hamBump e) (H q)).comp (fderiv ℝ H q)) q :=
    hψd.hasFDerivAt.comp q hHd.hasFDerivAt
  have hprod : HasFDerivAt (fun p : Phase d => spaceBump hR p.1 * hamBump (H p)) _ q :=
    hfst.mul hψH
  rw [hprod.fderiv]
  have hHX : fderiv ℝ H q (hamField H q) = 0 := by
    simpa using fderiv_hamField_smul_eq_zero H q 1
  simp [hχ0, hHX]

include hH in
/-- **The cut-off field is divergence free** in `closedBall 0 R`. -/
theorem trace_fderiv_hamCutoffField {q : Phase d} (hq : ‖q.1‖ ≤ R) :
    LinearMap.trace ℝ (Phase d) (fderiv ℝ (hamCutoffField H hR) q : Phase d →ₗ[ℝ] Phase d) = 0 := by
  have hH2 : ContDiff ℝ 2 H := hH.of_le (by simp)
  set c : Phase d → ℝ := fun p => spaceBump hR p.1 * hamBump (H p)
  have hcd : DifferentiableAt ℝ c q := by
    have h1 : ContDiff ℝ 1 c :=
      (((spaceBump hR).contDiff).comp contDiff_fst).mul (hamBump.contDiff.comp (hH.of_le (by simp)))
    exact h1.differentiable (by simp) q
  have hXd := differentiableAt_hamField hH2 q
  have hWfd : HasFDerivAt (hamCutoffField H hR)
      (c q • fderiv ℝ (hamField H) q + (fderiv ℝ c q).smulRight (hamField H q)) q :=
    hcd.hasFDerivAt.smul hXd.hasFDerivAt
  have hsr : ((fderiv ℝ c q).smulRight (hamField H q) : Phase d →ₗ[ℝ] Phase d) =
      (fderiv ℝ c q : Phase d →ₗ[ℝ] ℝ).smulRight (hamField H q) :=
    LinearMap.ext fun _ => rfl
  rw [hWfd.fderiv, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, hsr,
    map_add, map_smul, LinearMap.trace_smulRight, trace_fderiv_hamField hH2]
  have hcX : fderiv ℝ c q (hamField H q) = 0 := fderiv_hamCutoffScalar hH hR hq
  simp only [ContinuousLinearMap.coe_coe, hcX, smul_zero, zero_add]

/-! ## `det Dφ_T = 1` along trajectories in the ball -/

lemma differentiable_hamFlow (t : ℝ) : Differentiable ℝ (hamFlow hH hR hc t) := by
  have h := (hamFlow_contDiff hH hR hc 1).differentiable (by simp)
  intro q
  have hi : DifferentiableAt ℝ (fun q : Phase d => (q, t)) q :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have h2 := (h (q, t)).comp q hi
  exact h2

/-- The variational equation at time `0`: `∂ₛ Dφₛ(p)|_{s=0} = DW(p)`. -/
lemma hasDerivAt_fderiv_hamFlow_zero (p : Phase d) :
    HasDerivAt (fun s => fderiv ℝ (hamFlow hH hR hc s) p) (fderiv ℝ (hamCutoffField H hR) p) 0 := by
  have hb := hamCutoffField_bounds hH hR hc
  set K : ℝ≥0 := hb.choose_spec.choose with hKdef
  have hW : ContDiff ℝ 1 (hamCutoffField H hR) := (contDiff_hamCutoffField hH hR).of_le (by simp)
  set δ : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hδdef
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hδ : 0 < δ := by positivity
  have hδK : (K : ℝ) * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A, hA0, hAd, hAf, -⟩ := odeGlobalFlow_hasFDerivAt_and_variational hW
    hb.choose_spec.choose_spec.1 hb.choose_spec.choose_spec.2 hδ hδK
  have hmem : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hδ
  have h1 := (hAd p 0 ⟨by linarith, hδ.le⟩).hasDerivAt hmem
  rw [odeGlobalFlow_zero, hA0 p, ContinuousLinearMap.comp_id] at h1
  have heq : (fun s => fderiv ℝ (hamFlow hH hR hc s) p) =ᶠ[𝓝 0] A p := by
    filter_upwards [hmem] with s hs
    exact (hAf p s hs).fderiv
  exact h1.congr_of_eventuallyEq heq

lemma fderiv_hamFlow_zero (p : Phase d) :
    fderiv ℝ (hamFlow hH hR hc 0) p = ContinuousLinearMap.id ℝ (Phase d) := by
  have : hamFlow hH hR hc 0 = id := funext (hamFlow_zero hH hR hc)
  rw [this, fderiv_id]

/-- Chain rule for the group law: `Dφ_{s+t}(q) = Dφ_s(φ_t q) ∘ Dφ_t(q)`. -/
lemma fderiv_hamFlow_add (s t : ℝ) (q : Phase d) :
    fderiv ℝ (hamFlow hH hR hc (s + t)) q =
      (fderiv ℝ (hamFlow hH hR hc s) (hamFlow hH hR hc t q)).comp
        (fderiv ℝ (hamFlow hH hR hc t) q) := by
  have : hamFlow hH hR hc (s + t) = hamFlow hH hR hc s ∘ hamFlow hH hR hc t :=
    funext (hamFlow_add hH hR hc s t)
  rw [this, fderiv_comp q (differentiable_hamFlow hH hR hc s _)
    (differentiable_hamFlow hH hR hc t q)]

/-- At time `0`, `s ↦ det Dφₛ(p)` is stationary when the spatial cut-off is `1` at `p`. -/
lemma hasDerivAt_det_hamFlow_zero {p : Phase d} (hp : ‖p.1‖ ≤ R) :
    HasDerivAt (fun s => (fderiv ℝ (hamFlow hH hR hc s) p).det) 0 0 := by
  have hdet := hasDerivAt_det_clm_zero (hasDerivAt_fderiv_hamFlow_zero hH hR hc p)
    (fderiv_hamFlow_zero hH hR hc p)
  rwa [trace_fderiv_hamCutoffField hH hR hp] at hdet

/-- `t ↦ det Dφ_t(q)` is stationary at every time where `|x(t)| ≤ R`. -/
lemma hasDerivAt_det_hamFlow {q : Phase d} {t : ℝ} (ht : ‖(hamFlow hH hR hc t q).1‖ ≤ R) :
    HasDerivAt (fun s => (fderiv ℝ (hamFlow hH hR hc s) q).det) 0 t := by
  set p := hamFlow hH hR hc t q
  set J := (fderiv ℝ (hamFlow hH hR hc t) q).det
  have hG : (fun s => (fderiv ℝ (hamFlow hH hR hc s) q).det) =
      fun s => (fderiv ℝ (hamFlow hH hR hc (s - t)) p).det * J := by
    funext s
    have hs : s = (s - t) + t := by ring
    conv_lhs => rw [hs]
    rw [fderiv_hamFlow_add]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      p, J]
  rw [hG]
  have h0 := hasDerivAt_det_hamFlow_zero hH hR hc ht
  rw [← sub_self t] at h0
  simpa using (h0.comp_sub_const t t).mul_const J

/-- **Liouville's theorem along a trajectory:** if `|x(s)| ≤ R` for `s ∈ [0, T]`, then
`det Dφ_T(q) = 1`. -/
theorem det_fderiv_hamFlow {q : Phase d} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ s ∈ Icc 0 T, ‖(hamFlow hH hR hc s q).1‖ ≤ R) :
    (fderiv ℝ (hamFlow hH hR hc T) q).det = 1 := by
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (fderiv ℝ (hamFlow hH hR hc s) q).det) 0 s :=
    fun s hs => hasDerivAt_det_hamFlow hH hR hc (hq s hs)
  have hc' := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  rw [hc', fderiv_hamFlow_zero]
  simp [ContinuousLinearMap.det]

lemma injective_hamFlow (T : ℝ) : Function.Injective (hamFlow hH hR hc T) := by
  intro a b hab
  have ha := hamFlow_add hH hR hc (-T) T a
  have hb := hamFlow_add hH hR hc (-T) T b
  rw [neg_add_cancel, hamFlow_zero] at ha hb
  rw [ha, hb, hab]

/-- **Invariance of `dx dξ`:** for a measurable set `A` of initial data whose trajectories stay
in `closedBall 0 R` on `[0, T]`, `vol (φ_T '' A) = vol A`. -/
theorem volume_image_hamFlow {A : Set (Phase d)} (hA : MeasurableSet A) {T : ℝ} (hT : 0 ≤ T)
    (hAR : ∀ q ∈ A, ∀ s ∈ Icc 0 T, ‖(hamFlow hH hR hc s q).1‖ ≤ R) :
    (volume : Measure (Phase d)) (hamFlow hH hR hc T '' A) = volume A := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
      (fun q _ => (differentiable_hamFlow hH hR hc T q).hasFDerivAt.hasFDerivWithinAt)
      (injective_hamFlow hH hR hc T).injOn, ← setLIntegral_one]
  refine setLIntegral_congr_fun hA fun q hq => ?_
  rw [det_fderiv_hamFlow hH hR hc hT (hAR q hq)]
  simp

end Flow

/-- **Liouville for a general metric:** the geodesic flow `metricFlow` of `g = G⁻¹` preserves
`dx dξ` on sets of initial data whose trajectories stay in `closedBall 0 R` on `[0, T]`. -/
theorem volume_image_metricFlow {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) {A : Set (Phase d)} (hA : MeasurableSet A) {T : ℝ} (hT : 0 ≤ T)
    (hAR : ∀ q ∈ A, ∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q).1‖ ≤ R) :
    (volume : Measure (Phase d)) (metricFlow hG hR T '' A) = volume A :=
  volume_image_hamFlow _ hR _ hA hT hAR

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
