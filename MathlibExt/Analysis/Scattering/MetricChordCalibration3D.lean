/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDistance3D
public import MathlibExt.Analysis.Scattering.MetricGaussLemma3D
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Simple General Metrics Have Minimizing Chords (G5b, piece P2c)

`MetricBoundaryDistance3D` takes `MetricChordsMinimize` (every unit inflow chord is no longer
than the distance between its endpoints) as a named hypothesis. This module proves it from
simplicity, for a general smooth metric `g = G⁻¹` (no conformal structure), by calibration.

A **calibration** of `g` on `Ω` is a `C¹` function `u` with `Du(x) w ≤ |w|_g` for `x ∈ Ω`. By the
fundamental theorem of calculus every admissible curve from `p` to `p'` in `Ω` has `g`-length at
least `u(p') - u(p)` (`sub_le_riemCurveLen_metric`).

The calibration is the geodesic polar radius `r_p = N ∘ exp_p⁻¹` (`metricPolarCalib`). By the
polar Gauss lemma `⟨ξ_end, D exp_p(ξ) b⟩ = D N(ξ) b` (`inner_fderiv_metricExp`) its differential
at `x = exp_p(ξ)` is the unit endpoint covector, `D r_p(x) w = ⟨ξ_end, w⟩`
(`fderiv_metricPolarCalib`), and Cauchy–Schwarz in the cometric gives `⟨η, w⟩ ≤ |w|_g` for
`H(x, η) = 1/2` (`inner_le_riemSpeed`).

## Main results
* `sub_le_riemCurveLen_metric`: the calibration inequality (`g` continuous).
* `inner_le_riemSpeed`: `⟨η, w⟩ ≤ √(wᵀ g(x) w)` on the unit shell, when `g(x) G(x) = id`.
* `metricPolarCalib_contDiffAt`, `fderiv_metricPolarCalib`: `r_p` is `C¹` on `U \ {p}` with
  differential the endpoint covector.
* `exists_metricCalibration_of_simple`: a cut-off of `r_p` calibrates `g` on a compact
  `K ⊆ U \ {p}`.
* `metricPolarCalib_sub_le_riemCurveLen`: every admissible curve in such a `K` has `g`-length at
  least the rise of `r_p`.
* `metricChordsMinimize_of_isMetricSimpleOn`: if `g` is simple on an open `U ⊇ closure Q_{L'}`,
  `L < L'`, and non-trapping on `Q_{L'}`, then `MetricChordsMinimize` holds on `Q_L`.

Simplicity itself (`IsMetricSimpleOn`) is the named input; `MetricExpDiffeo3D` derives it from no
conjugate points, geodesic convexity and non-trapping on `U`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## C1: the calibration inequality -/

/-- A **calibration** for the matrix metric `g` on `Ω`: a `C¹` function with `Du(x) w ≤ |w|_g`
for `x ∈ Ω`. -/
def IsMetricCalibration (g : AnisoMatR d) (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ x ∈ Ω, ∀ w, fderiv ℝ u x w ≤ riemSpeed g x w

/-- **Calibration inequality.** If `u` calibrates a continuous `g` on `Ω`, every admissible curve
from `p` to `p'` has `g`-length at least `u(p') - u(p)`. -/
theorem sub_le_riemCurveLen_metric {g : AnisoMatR d} (hgc : Continuous g) {Ω : Set (Ed d)}
    {u : Ed d → ℝ} (hu : IsMetricCalibration g Ω u) {p p' : Ed d} {γ : ℝ → Ed d}
    (hγ : AdmissibleCurve Ω p p' γ) :
    u p' - u p ≤ riemCurveLen g γ 0 1 := by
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
  have hv : Continuous fun s => (deriv γ s).ofLp := (PiLp.continuous_ofLp 2 _).comp hγ'
  have hspeed : Continuous fun s => riemSpeed g (γ s) (deriv γ s) :=
    Real.continuous_sqrt.comp (hv.dotProduct ((hgc.comp hγd.continuous).matrix_mulVec hv))
  exact intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    (hspeed.intervalIntegrable 0 1) fun s hs => hu.2 _ (hγΩ s hs) _

lemma continuous_riemSpeed_comp {g : AnisoMatR d} (hgc : Continuous g) {γ : ℝ → Ed d}
    (hγc : ContDiff ℝ 1 γ) : Continuous fun s => riemSpeed g (γ s) (deriv γ s) := by
  have hv : Continuous fun s => (deriv γ s).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp (hγc.continuous_deriv le_rfl)
  exact Real.continuous_sqrt.comp (hv.dotProduct ((hgc.comp hγc.continuous).matrix_mulVec hv))

/-- The `g`-speed is even. -/
lemma riemSpeed_neg (g : AnisoMatR d) (x v : Ed d) : riemSpeed g x (-v) = riemSpeed g x v := by
  simp [riemSpeed, Matrix.mulVec_neg]

/-- **Calibration inequality on a subinterval, both directions:** if `γ([a, b]) ⊆ Ω`, then
`|u(γ b) - u(γ a)| ≤ ∫_a^b |γ'|_g`. -/
theorem abs_sub_le_integral_riemSpeed {g : AnisoMatR d} (hgc : Continuous g) {Ω : Set (Ed d)}
    {u : Ed d → ℝ} (hu : IsMetricCalibration g Ω u) {γ : ℝ → Ed d} (hγc : ContDiff ℝ 1 γ)
    {a b : ℝ} (hab : a ≤ b) (hγΩ : ∀ t ∈ Icc a b, γ t ∈ Ω) :
    |u (γ b) - u (γ a)| ≤ ∫ t in a..b, riemSpeed g (γ t) (deriv γ t) := by
  have hud : Differentiable ℝ u := hu.1.differentiable one_ne_zero
  have hγd : Differentiable ℝ γ := hγc.differentiable one_ne_zero
  have hγ' : Continuous (deriv γ) := hγc.continuous_deriv le_rfl
  have hDu : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv one_ne_zero
  have hder : ∀ s, HasDerivAt (fun s => u (γ s)) (fderiv ℝ u (γ s) (deriv γ s)) s := fun s =>
    (hud (γ s)).hasFDerivAt.comp_hasDerivAt s (hγd s).hasDerivAt
  have hcont : Continuous fun s => fderiv ℝ u (γ s) (deriv γ s) :=
    (hDu.comp hγd.continuous).clm_apply hγ'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable a b)
  have hspeed := continuous_riemSpeed_comp hgc hγc
  rw [← hftc]
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [neg_le, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hab (hcont.neg.intervalIntegrable a b)
      (hspeed.intervalIntegrable a b) fun s hs => ?_
    have := hu.2 _ (hγΩ s hs) (-deriv γ s)
    rwa [map_neg, riemSpeed_neg] at this
  · exact intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
      (hspeed.intervalIntegrable a b) fun s hs => hu.2 _ (hγΩ s hs) _

/-! ## C2: Cauchy–Schwarz in the cometric -/

section CauchySchwarz

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)

include hG in
/-- Cauchy–Schwarz for the inner product `⟨·, G(x) ·⟩`. -/
lemma inner_cometric_le_sqrt_mul_sqrt (x η z : Ed d) :
    ⟪η, G x z⟫ ≤ √⟪η, G x η⟫ * √⟪z, G x z⟫ := by
  have hzη : ⟪z, G x η⟫ = ⟪η, G x z⟫ := by rw [← hG.symm, real_inner_comm]
  have hpos : ∀ t : ℝ,
      0 ≤ ⟪z, G x z⟫ * (t * t) + (-2 * ⟪η, G x z⟫) * t + ⟪η, G x η⟫ := by
    intro t
    have h := inner_cometric_nonneg hG x (η - t • z)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hzη] at h
    nlinarith [h]
  have hd := discrim_le_zero hpos
  unfold discrim at hd
  have hb2 : ⟪η, G x z⟫ ^ 2 ≤ ⟪η, G x η⟫ * ⟪z, G x z⟫ := by nlinarith [hd]
  calc ⟪η, G x z⟫ ≤ |⟪η, G x z⟫| := le_abs_self _
    _ = √(⟪η, G x z⟫ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(⟪η, G x η⟫ * ⟪z, G x z⟫) := Real.sqrt_le_sqrt hb2
    _ = √⟪η, G x η⟫ * √⟪z, G x z⟫ := Real.sqrt_mul (inner_cometric_nonneg hG x η) _

/-- With `g(x) G(x) = id`, the `g`-speed of `G(x) z` is `√⟨z, G(x) z⟩`. -/
lemma riemSpeed_cometric {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (x z : Ed d) : riemSpeed g x (G x z) = √⟪z, G x z⟫ := by
  rw [riemSpeed, hg, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1

include hG in
/-- **A unit covector pairs with a vector by at most its `g`-length:** for `H(x, η) = 1/2` and
`g(x) G(x) = id`, `⟨η, w⟩ ≤ √(wᵀ g(x) w)`. -/
lemma inner_le_riemSpeed {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    {x η : Ed d} (hη : metricHam G (x, η) = 1 / 2) (w : Ed d) :
    ⟪η, w⟫ ≤ riemSpeed g x w := by
  obtain ⟨z, rfl⟩ : ∃ z, G x z = w :=
    ⟨(cometricEquiv hG x).symm w, (cometricEquiv hG x).apply_symm_apply w⟩
  have h1 : ⟪η, G x η⟫ = 1 := by unfold metricHam at hη; simp only at hη; linarith
  rw [riemSpeed_cometric hg]
  have := inner_cometric_le_sqrt_mul_sqrt hG x η z
  rwa [h1, Real.sqrt_one, one_mul] at this

end CauchySchwarz

/-! ## C3: the geodesic polar radius -/

section Polar

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The geodesic polar radius from `p`: `r_p(y) = N(exp_p⁻¹ y)`, the inverse taken on the
punctured domain of `exp_p` in `U`. -/
noncomputable def metricPolarCalib (U : Set (Ed d)) (p y : Ed d) : ℝ :=
  metricNorm G p (invFunOn (metricExp hG hR p) (metricPolarDomain hG hR p U) y)

/-- The geodesic of a point of the punctured domain stays in the ball. -/
lemma metricPolarDomain_ball {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p : Ed d}
    (hp : p ∈ U) {ξ : Ed d} (hξ : ξ ∈ metricPolarDomain hG hR p U) :
    ∀ t ∈ Icc 0 (metricNorm G p ξ), ‖(metricFlow hG hR t (p, metricDir G p ξ)).1‖ ≤ R := by
  intro t ht
  have hN := metricNorm_pos hG (p := p) hξ.1
  rcases ht.1.lt_or_eq with h | h
  · have hs : t / metricNorm G p ξ ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
    have := hξ.2 _ hs
    rw [metricExp_smul hG hR p ξ hs.1, div_mul_cancel₀ _ hN.ne'] at this
    simpa using hU.subset_ball this
  · rw [← h, metricFlow_zero]; simpa using hU.subset_ball hp

/-- The endpoint covector of the geodesic `exp_p(ξ)`: `ξ_end`, with `H(exp_p ξ, ξ_end) = 1/2`. -/
noncomputable def metricEndCovector (p ξ : Ed d) : Ed d :=
  (metricFlow hG hR (metricNorm G p ξ) (p, metricDir G p ξ)).2

lemma metricHam_endCovector {p ξ : Ed d} (hξ : ξ ≠ 0) :
    metricHam G (metricExp hG hR p ξ, metricEndCovector hG hR p ξ) = 1 / 2 := by
  have := metricFlow_ham hG hR (p, metricDir G p ξ) (metricNorm G p ξ)
  rw [metricHam_metricDir hG hξ] at this
  exact this

/-- **`r_p` is `C¹` on `U \ {p}`, with differential the endpoint covector:** at
`x = exp_p(ξ)`, `D r_p(x) w = ⟨ξ_end, w⟩` (inverse function theorem + polar Gauss lemma). -/
theorem metricPolarCalib_hasFDeriv {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {p : Ed d}
    (hp : p ∈ U) {ξ : Ed d} (hξ : ξ ∈ metricPolarDomain hG hR p U) :
    ContDiffAt ℝ 1 (metricPolarCalib hG hR U p) (metricExp hG hR p ξ) ∧
      ∀ w, fderiv ℝ (metricPolarCalib hG hR U p) (metricExp hG hR p ξ) w =
        ⟪metricEndCovector hG hR p ξ, w⟫ := by
  set D := metricPolarDomain hG hR p U
  have hbij := hU.bijOn p hp
  have hv : ξ ≠ 0 := hξ.1
  have hf := contDiffAt_metricExp hG hR p hv 1
  set f' := fderiv ℝ (metricExp hG hR p) ξ
  have hsurj : Surjective f' := hU.surj p hp ξ hξ
  have hinj : Injective f' :=
    (LinearMap.injective_iff_surjective (f := (f' : Ed d →ₗ[ℝ] Ed d))).2 hsurj
  set e : Ed d ≃L[ℝ] Ed d :=
    (LinearEquiv.ofBijective (f' : Ed d →ₗ[ℝ] Ed d) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : Ed d →L[ℝ] Ed d) = f' := by ext; rfl
  have hf' : HasFDerivAt (metricExp hG hR p) (e : Ed d →L[ℝ] Ed d) ξ := by
    rw [he]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hf' one_ne_zero
  set ginv := invFunOn (metricExp hG hR p) D
  have hinv : ∀ᶠ w in 𝓝 ξ, ginv (metricExp hG hR p w) = w := by
    filter_upwards [(isOpen_metricPolarDomain hG hR hU.isOpen hp).mem_nhds hξ] with w hw
    exact hbij.injOn.leftInvOn_invFunOn hw
  have hloc := hs.localInverse_unique hinv
  have hLc : ContDiffAt ℝ 1 (hs.localInverse (metricExp hG hR p) e ξ)
      (metricExp hG hR p ξ) := hf.to_localInverse hf' one_ne_zero
  have hLv : hs.localInverse (metricExp hG hR p) e ξ (metricExp hG hR p ξ) = ξ :=
    hs.localInverse_apply_image
  have hNL : ContDiffAt ℝ 1
      (metricNorm G p ∘ hs.localInverse (metricExp hG hR p) e ξ) (metricExp hG hR p ξ) := by
    refine ContDiffAt.comp _ ?_ hLc
    rw [hLv]; exact contDiffAt_metricNorm hG p hv 1
  have hcd : ContDiffAt ℝ 1 (metricPolarCalib hG hR U p) (metricExp hG hR p ξ) :=
    hNL.congr_of_eventuallyEq (hloc.mono fun y hy => by simp [metricPolarCalib, ginv, D, hy])
  refine ⟨hcd, fun w => ?_⟩
  have hev : (metricPolarCalib hG hR U p ∘ metricExp hG hR p) =ᶠ[𝓝 ξ] metricNorm G p :=
    hinv.mono fun w hw => by simp [metricPolarCalib, ginv, D, comp_apply, hw]
  have hchain : fderiv ℝ (metricNorm G p) ξ =
      (fderiv ℝ (metricPolarCalib hG hR U p) (metricExp hG hR p ξ)).comp f' := by
    rw [← hev.fderiv_eq, fderiv_comp ξ (hcd.differentiableAt one_ne_zero)
      (hf.differentiableAt one_ne_zero)]
  obtain ⟨b, rfl⟩ := hsurj w
  have hgauss := inner_fderiv_metricExp hG hR hv (metricPolarDomain_ball hG hR hU hp hξ) b
  have hval : fderiv ℝ (metricPolarCalib hG hR U p) (metricExp hG hR p ξ) (f' b) =
      fderiv ℝ (metricNorm G p) ξ b := by rw [hchain]; rfl
  rw [hval, ← hgauss]
  rfl

/-- **`r_p` is `C¹` on `U \ {p}`, with `D r_p(x) w ≤ |w|_g`.** -/
theorem metricPolarCalib_contDiffAt_le {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {p : Ed d} (hp : p ∈ U) {x : Ed d} (hx : x ∈ U \ {p}) :
    ContDiffAt ℝ 1 (metricPolarCalib hG hR U p) x ∧
      ∀ w, fderiv ℝ (metricPolarCalib hG hR U p) x w ≤ riemSpeed g x w := by
  obtain ⟨ξ, hξ, rfl⟩ := (hU.bijOn p hp).surjOn hx
  obtain ⟨hcd, hD⟩ := metricPolarCalib_hasFDeriv hG hR hU hp hξ
  refine ⟨hcd, fun w => ?_⟩
  rw [hD]
  exact inner_le_riemSpeed hG hg (metricHam_endCovector hG hR hξ.1) w

/-! ## C4: the cut-off calibration -/

/-- **A calibration from `p`.** If `g` is simple on `U` and a compact `K` lies in `U \ {p}`, a
smooth cut-off of `r_p` calibrates `g` on `K` and equals `r_p` on `K`. -/
theorem exists_metricCalibration_of_simple {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {p : Ed d} (hp : p ∈ U) {K : Set (Ed d)} (hK : IsCompact K)
    (hKU : K ⊆ U \ {p}) :
    ∃ u : Ed d → ℝ, IsMetricCalibration g K u ∧ ∀ x ∈ K, u x = metricPolarCalib hG hR U p x := by
  have hO : IsOpen (U \ {p}) := hU.isOpen.sdiff isClosed_singleton
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKU
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl
    (isClosed_cthickening (δ := δ / 2) (E := K))
    (disjoint_compl_left_iff_subset.2
      (cthickening_subset_thickening' (δ₁ := δ / 2) hδ (by linarith) K))
  have htsupp : tsupport χ ⊆ U \ {p} := by
    refine (closure_mono fun y hy => ?_).trans
      ((closure_thickening_subset_cthickening δ K).trans hδO)
    by_contra h
    exact hy ((hχ0 y).1 h)
  have hone : ∀ y ∈ thickening (δ / 2) K, χ y = 1 := fun y hy =>
    (hχ1 y).1 (thickening_subset_cthickening _ _ hy)
  set u : Ed d → ℝ := fun y => χ y * metricPolarCalib hG hR U p y
  have hloc : ∀ x ∈ K, u =ᶠ[𝓝 x] metricPolarCalib hG hR U p := fun x hx => by
    filter_upwards [(isOpen_thickening (δ := δ / 2) (E := K)).mem_nhds
      (self_subset_thickening (half_pos hδ) K hx)]
      with y hy
    simp [u, hone y hy]
  refine ⟨u, ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun x hx w => ?_⟩, fun x hx => ?_⟩
  · by_cases hy : y ∈ U \ {p}
    · exact hχ.contDiffAt.mul (metricPolarCalib_contDiffAt_le hG hR hg hU hp hy).1
    · have h0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (htsupp h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      simp [u, hz]
  · rw [(hloc x hx).fderiv_eq]
    exact (metricPolarCalib_contDiffAt_le hG hR hg hU hp (hKU hx)).2 w
  · exact (hloc x hx).eq_of_nhds

/-- **Pointwise calibration bound.** Every admissible curve lying in a compact `K ⊆ U \ {p}` has
`g`-length at least the rise of the polar radius `r_p` between its endpoints. -/
theorem metricPolarCalib_sub_le_riemCurveLen {g : AnisoMatR d} (hgc : Continuous g)
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {p : Ed d} (hp : p ∈ U) {K : Set (Ed d)} (hK : IsCompact K)
    (hKU : K ⊆ U \ {p}) {x x' : Ed d} {γ : ℝ → Ed d} (hγ : AdmissibleCurve K x x' γ) :
    metricPolarCalib hG hR U p x' - metricPolarCalib hG hR U p x ≤ riemCurveLen g γ 0 1 := by
  obtain ⟨u, hu, hueq⟩ := exists_metricCalibration_of_simple hG hR hg hU hp hK hKU
  have h := sub_le_riemCurveLen_metric hgc hu hγ
  rwa [hueq _ (hγ.2.1 ▸ hγ.2.2.1 1 ⟨zero_le_one, le_rfl⟩),
    hueq _ (hγ.1 ▸ hγ.2.2.1 0 ⟨le_rfl, zero_le_one⟩)] at h

/-- **`r_p` vanishes at the pole:** `r_p(z) → 0` as `z → p`, `z ≠ p` (local inverse of `exp_p`
at `0`). -/
theorem tendsto_metricPolarCalib_pole {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p : Ed d} (hp : p ∈ U) : Tendsto (metricPolarCalib hG hR U p) (𝓝[≠] p) (𝓝 0) := by
  have hpR := norm_lt_of_mem_open_subset hR hU.isOpen hU.subset_ball hp
  have hs : HasStrictFDerivAt (metricExp hG hR p)
      ((cometricEquiv hG p : Ed d ≃L[ℝ] Ed d) : Ed d →L[ℝ] Ed d) 0 := by
    rw [coe_cometricEquiv]; exact hasStrictFDerivAt_metricExp_zero hG hR hpR
  set φ := hs.localInverse (metricExp hG hR p) (cometricEquiv hG p) 0
  have h0 : metricExp hG hR p 0 = p := metricExp_zero hG hR p
  have hφc : ContinuousAt φ p := by
    have := hs.localInverse_continuousAt; rwa [h0] at this
  have hφp : φ p = 0 := by have := hs.localInverse_apply_image; rwa [h0] at this
  have hright : ∀ᶠ z in 𝓝 p, metricExp hG hR p (φ z) = z := by
    have := hs.eventually_right_inverse; rwa [h0] at this
  obtain ⟨r, hr, hball⟩ := ball_subset_metricExpDomain hG hR hU.isOpen hp hpR
  have hφball : ∀ᶠ z in 𝓝 p, φ z ∈ ball (0 : Ed d) r := by
    have := hφc.preimage_mem_nhds (ball_mem_nhds (φ p) hr)
    rw [hφp] at this
    exact this
  have heq : ∀ᶠ z in 𝓝[≠] p, metricPolarCalib hG hR U p z = metricNorm G p (φ z) := by
    filter_upwards [nhdsWithin_le_nhds hright, nhdsWithin_le_nhds hφball,
      nhdsWithin_le_nhds (hU.isOpen.mem_nhds hp), self_mem_nhdsWithin] with z hz1 hz2 hzU hzp
    have hzne : φ z ≠ 0 := fun h => hzp (by rw [← hz1, h, h0]; rfl)
    have hφD : φ z ∈ metricPolarDomain hG hR p U := by
      rcases hball hz2 with h | h
      · exact absurd h hzne
      · exact h
    have hinv := invFunOn_pos (f := metricExp hG hR p) (s := metricPolarDomain hG hR p U)
      (b := z) ⟨φ z, hφD, hz1⟩
    rw [metricPolarCalib, (hU.bijOn p hp).injOn hinv.1 hφD (hinv.2.trans hz1.symm)]
  have hlim : Tendsto (fun z => metricNorm G p (φ z)) (𝓝 p) (𝓝 (metricNorm G p (φ p))) :=
    (continuous_metricNorm p).continuousAt.comp hφc
  rw [hφp, metricNorm_zero] at hlim
  exact (hlim.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun z hz => hz.symm)

/-- **Calibration bound for curves ending at the pole.** If `g` is simple on `U ⊇ Ω` and `y ∈ U`,
every admissible curve in `Ω` from `x' ≠ y` to `y` has `g`-length at least `r_y(x')`. -/
theorem metricPolarCalib_le_riemCurveLen {g : AnisoMatR d} (hgc : Continuous g)
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {Ω : Set (Ed d)} (hΩU : Ω ⊆ U) {y x' : Ed d} (hy : y ∈ U)
    (hx' : x' ≠ y) {γ : ℝ → Ed d} (hγ : AdmissibleCurve Ω x' y γ) :
    metricPolarCalib hG hR U y x' ≤ riemCurveLen g γ 0 1 := by
  obtain ⟨hγ0, hγ1, hγΩ, hγc⟩ := hγ
  have hγcont := hγc.continuous
  set S := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t = y}
  have hS1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, hγ1⟩
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_eq hγcont continuous_const)
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf S
  have ht₀S : t₀ ∈ S := hSc.csInf_mem ⟨1, hS1⟩ hSb
  have ht₀pos : 0 < t₀ := by
    rcases ht₀S.1.1.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← hγ0, h]; exact ht₀S.2) hx'
  have hne : ∀ t, 0 ≤ t → t < t₀ → γ t ≠ y := fun t ht0 htt h =>
    absurd (csInf_le hSb ⟨⟨ht0, htt.le.trans ht₀S.1.2⟩, h⟩) (not_le.2 htt)
  have hspeed := continuous_riemSpeed_comp hgc hγc
  have hbound : ∀ t ∈ Ico 0 t₀, metricPolarCalib hG hR U y x' ≤
      riemCurveLen g γ 0 1 + metricPolarCalib hG hR U y (γ t) := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.le.trans ht₀S.1.2
    set K := γ '' Icc 0 t
    have hK : IsCompact K := isCompact_Icc.image hγcont
    have hKU : K ⊆ U \ {y} := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hΩU (hγΩ s ⟨hs.1, hs.2.trans ht1⟩), hne s hs.1 (hs.2.trans_lt ht.2)⟩
    obtain ⟨v, hv, hveq⟩ := exists_metricCalibration_of_simple hG hR hg hU hy hK hKU
    have h := abs_sub_le_integral_riemSpeed hgc hv hγc ht.1 fun s hs => mem_image_of_mem γ hs
    rw [hveq _ (mem_image_of_mem γ ⟨ht.1, le_rfl⟩), hveq _ (mem_image_of_mem γ ⟨le_rfl, ht.1⟩),
      hγ0] at h
    have hmono : ∫ s in (0 : ℝ)..t, riemSpeed g (γ s) (deriv γ s) ≤ riemCurveLen g γ 0 1 :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht1
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) (hspeed.intervalIntegrable 0 1)
    have := (abs_sub_comm _ _).trans_le h
    linarith [le_abs_self (metricPolarCalib hG hR U y x' - metricPolarCalib hG hR U y (γ t))]
  have hγlim : Tendsto γ (𝓝[<] t₀) (𝓝[≠] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hγcont.continuousAt (x := t₀)
      rw [ContinuousAt, ht₀S.2] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
      exact hne t ht.1.le ht.2
  have hlim := (tendsto_metricPolarCalib_pole hG hR hU hy).comp hγlim
  have hlim' := (tendsto_const_nhds (x := riemCurveLen g γ 0 1)).add hlim
  rw [add_zero] at hlim'
  refine ge_of_tendsto hlim' ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
  exact hbound t ⟨ht.1.le, ht.2⟩

end Polar

/-! ## C5: simple metrics have minimizing chords -/

section Chords

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma closure_openCube_subset_openCube_of_lt {L L' : ℝ} (h : L < L') :
    closure (openCube d L) ⊆ openCube d L' := fun _ hx i =>
  (closure_openCube_subset L hx i).trans_lt (by linarith)

/-- **Simple general metrics have minimizing chords (P2c).** If `g = G⁻¹` (continuous, with
`g(x) G(x) = id`) is simple on an open `U ⊇ closure Q_{L'}` with `L < L'`, and non-trapping on the
unit shell over `Q_L` and `Q_{L'}`, then every unit inflow chord of `Q_L` is no longer than the
distance in the closed cube between its endpoints. The calibration is the polar radius from the
point where the chord, run backwards, leaves `Q_{L'}`. -/
theorem metricChordsMinimize_of_isMetricSimpleOn (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) {g : AnisoMatR d} (hgc : Continuous g)
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) {L' : ℝ} (hLL : L < L')
    (hKU : closure (openCube d L') ⊆ U)
    (hNT' : IsNonTrappingBandMetric hG hR L' (1 / 2) (1 / 2)) :
    MetricChordsMinimize hG hR g L := by
  intro q hq
  obtain ⟨hfr0, hE, hτ0, hinside, hend⟩ :=
    inflowChordH_of_mem (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) hL hNT hq
  set τ := metricTravelTime hG hR L q
  have hE' : metricHam G q = 1 / 2 := le_antisymm hE.2 hE.1
  have hLsub := closure_openCube_subset_openCube_of_lt (d := d) hLL
  have hqL' : q.1 ∈ openCube d L' := hLsub (frontier_subset_closure hfr0)
  obtain ⟨σ, hσ, hfr, hin⟩ := exists_backward_entry_ham (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) (metricHam_velFlip G) hNT' hqL' hE
  set P := metricFlow hG hR (-σ) q with hP
  set p := P.1
  set θ := P.2
  have hshift : ∀ s, metricFlow hG hR s (p, θ) = metricFlow hG hR (s - σ) q := fun s => by
    rw [show ((p, θ) : Phase d) = P from rfl, hP, ← metricFlow_add, sub_eq_add_neg]
  have hθE : metricHam G (p, θ) = 1 / 2 := by
    rw [show ((p, θ) : Phase d) = P from rfl, hP, metricFlow_ham, hE']
  have hθ1 : ⟪θ, G p θ⟫ = 1 := by unfold metricHam at hθE; simp only at hθE; linarith
  have hθ0 : θ ≠ 0 := by rintro h; rw [h] at hθ1; simp at hθ1
  have hN1 : metricNorm G p θ = 1 := by rw [metricNorm, hθ1, Real.sqrt_one]
  have hdir : metricDir G p θ = θ := by rw [metricDir, hN1, inv_one, one_smul]
  have hexp : ∀ s, 0 < s → metricExp hG hR p (s • θ) = (metricFlow hG hR s (p, θ)).1 :=
    fun s hs => by rw [metricExp_smul hG hR p θ hs, hN1, mul_one, hdir]
  have hpU : p ∈ U := hKU (frontier_subset_closure hfr)
  have hpK : p ∉ closure (openCube d L) := fun h => by
    have hfr' := hfr
    rw [(isOpen_openCube L').frontier_eq] at hfr'
    exact hfr'.2 (hLsub h)
  have hchordQ : ∀ t ∈ Icc 0 τ, (metricFlow hG hR t q).1 ∈ closure (openCube d L) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact frontier_subset_closure hfr0
    rcases ht.2.lt_or_eq with h' | h'
    · exact subset_closure (hinside t ⟨h, h'⟩)
    · rw [h']; exact frontier_subset_closure hend
  have hinU : ∀ s ∈ Icc 0 (σ + τ), (metricFlow hG hR s (p, θ)).1 ∈ U := by
    intro s hs
    rcases le_or_gt s σ with h | h
    · rcases hs.1.lt_or_eq with h0 | h0
      · exact hKU (subset_closure (hin s ⟨h0, h⟩))
      · rw [← h0, metricFlow_zero]; exact hpU
    · rw [hshift]
      exact hKU (subset_closure (hLsub (hchordQ _ ⟨by linarith, by linarith [hs.2]⟩)))
  have hdom : ∀ s ∈ Ioc 0 (σ + τ), s • θ ∈ metricPolarDomain hG hR p U := by
    intro s hs
    refine ⟨smul_ne_zero hs.1.ne' hθ0, fun r hr => ?_⟩
    have hrs : r * s ∈ Ioc 0 (σ + τ) :=
      ⟨mul_pos hr.1 hs.1, by nlinarith [hr.2, hs.2, hs.1]⟩
    rw [smul_smul, hexp _ hrs.1]
    exact hinU _ ⟨hrs.1.le, hrs.2⟩
  have hval : ∀ s ∈ Ioc 0 (σ + τ), metricPolarCalib hG hR U p (metricFlow hG hR s (p, θ)).1 = s :=
    fun s hs => by
      rw [metricPolarCalib, ← hexp s hs.1,
        (hU.bijOn p hpU).injOn.leftInvOn_invFunOn (hdom s hs), metricNorm_smul p θ hs.1.le, hN1,
        mul_one]
  obtain ⟨u, hu, hueq⟩ := exists_metricCalibration_of_simple hG hR hg hU hpU
    (isCompact_closure_openCube d L) fun x hx => ⟨hKU (subset_closure (hLsub hx)),
      fun h => hpK (h ▸ hx)⟩
  have hstart : q.1 = (metricFlow hG hR σ (p, θ)).1 := by
    rw [hshift, sub_self, metricFlow_zero]
  have hendp : metricExitPoint hG hR L q = (metricFlow hG hR (σ + τ) (p, θ)).1 := by
    rw [hshift, add_sub_cancel_left]; rfl
  have hσmem : σ ∈ Ioc 0 (σ + τ) := ⟨hσ, by linarith⟩
  have hστ : σ + τ ∈ Ioc 0 (σ + τ) := ⟨by linarith, le_rfl⟩
  have hu1 : u (metricExitPoint hG hR L q) = σ + τ := by
    rw [hueq _ (frontier_subset_closure (metricExitPoint_mem_frontier hG hR hL hNT hq)), hendp,
      hval _ hστ]
  have hu0 : u q.1 = σ := by
    rw [hueq _ (frontier_subset_closure hfr0), hstart, hval _ hσmem]
  rw [riemCurveLen_metricChord hG hR hd hL hRL hg hNT hq, riemDist]
  refine le_csInf ⟨_, ⟨_, metricChord_admissible hG hR hL hNT hq, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have := sub_le_riemCurveLen_metric hgc hu hγ
  rw [hu1, hu0] at this
  linarith

end Chords

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
