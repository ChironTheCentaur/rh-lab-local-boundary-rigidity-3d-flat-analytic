/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/-!
# Liouville Measure of a Conformal Geodesic Flow (AH66S, rung R4a)

For a smooth conformal factor `μ : ℝ^d → ℝ`, the geodesic flow of `g = e^{2μ} I`
(`conformalGeodesicFlow`, AH66G) preserves the Liouville measure `e^{2dμ(x)} dx dv` on the
phase space `ℝ^d × ℝ^d`. This is `dx dp` in the momentum coordinate `p = e^{2μ} v`.

## Shared conventions (also used by AH84, curved 3D tensor tomography)
* `liouvilleWeight d μ x = e^{2dμ(x)}`, `liouvillePhase d μ = e^{2dμ(x)} dx dv` on `Phase d`.
* `S2 d = sphere 0 1 ⊆ ℝ^d`, `sphereLift μ (x, θ) = (x, e^{-μ(x)} θ)`, which lands on the unit
  shell `conformalEnergy μ = 1` (`conformalEnergy_sphereLift`).
* `sphereBundleMeasure d μ = e^{dμ(x)} dx × dσ(θ)` on `ℝ^d × S2 d`, with Mathlib's
  `Measure.toSphere` as `dσ` (for `d = 3` this is `e^{3μ} dx dσ(θ)`).

## Main results
* `liouvilleWeight_deriv_add_trace`: the Liouville identity
  `D w · S + w · tr DS = 0` for the spray `S`, i.e. `div(w S) = 0` with `w = e^{2dμ}`; this
  rests on `trace_fderiv_conformalSpray`: `tr DS(x, v) = -2d ⟨∇μ(x), v⟩`.
* `liouvilleWeight_mul_det_flow`: along a trajectory that stays in `closedBall 0 R` (where the
  spatial cut-off is `1`) on `[0, T]`, `e^{2dμ(x(T))} det Dφ_T = e^{2dμ(x(0))}`.
* `liouvillePhase_image_flow`: for a measurable set `A` of initial data whose trajectories stay
  in `closedBall 0 R` on `[0, T]`, `liouvillePhase (φ_T '' A) = liouvillePhase A`.

## Scope
The energy cut-off needs no hypothesis (energy is conserved), but the spatial cut-off does:
invariance is proved only for trajectories inside `closedBall 0 R`. The reduction of
`liouvillePhase` to `sphereBundleMeasure` on the unit shell is NOT in this file.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

variable {d : ℕ}

/-! ## Shared definitions -/

/-- Liouville weight `e^{2dμ(x)}` of the phase-space measure. -/
noncomputable def liouvilleWeight (d : ℕ) (μ : Ed d → ℝ) (x : Ed d) : ℝ :=
  Real.exp (2 * d * μ x)

/-- Liouville measure `e^{2dμ(x)} dx dv` on the phase space `ℝ^d × ℝ^d`. -/
noncomputable def liouvillePhase (d : ℕ) (μ : Ed d → ℝ) : Measure (Phase d) :=
  volume.withDensity (fun q => ENNReal.ofReal (liouvilleWeight d μ q.1))

/-- The Euclidean unit sphere `S^{d-1} ⊆ ℝ^d` of directions. -/
noncomputable abbrev S2 (d : ℕ) : Set (Ed d) := Metric.sphere (0 : Ed d) 1

/-- Unit-shell chart: `(x, θ) ↦ (x, e^{-μ(x)} θ)`. -/
noncomputable def sphereLift (μ : Ed d → ℝ) (p : Ed d × S2 d) : Phase d :=
  (p.1, Real.exp (-μ p.1) • (p.2 : Ed d))

/-- Measure `e^{dμ(x)} dx dσ(θ)` on `ℝ^d × S^{d-1}` (the unit sphere bundle in the chart
`sphereLift`). -/
noncomputable def sphereBundleMeasure (d : ℕ) (μ : Ed d → ℝ) : Measure (Ed d × S2 d) :=
  (volume.withDensity (fun x : Ed d => ENNReal.ofReal (Real.exp (d * μ x)))).prod
    (volume : Measure (Ed d)).toSphere

lemma liouvilleWeight_pos (μ : Ed d → ℝ) (x : Ed d) : 0 < liouvilleWeight d μ x :=
  Real.exp_pos _

/-- `sphereLift` lands on the unit shell. -/
theorem conformalEnergy_sphereLift (μ : Ed d → ℝ) (p : Ed d × S2 d) :
    conformalEnergy μ (sphereLift μ p) = 1 := by
  have hθ : ‖(p.2 : Ed d)‖ = 1 := by simp
  simp only [conformalEnergy, sphereLift, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hθ, mul_one, ← Real.exp_nat_mul]
  rw [← Real.exp_add]
  push_cast
  ring_nf
  exact Real.exp_zero

/-! ## Trace of the derivative of the spray -/

/-- Block formula for the trace on a product: `tr L = tr (L₁₁) + tr (L₂₂)`. -/
lemma trace_prod_eq {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [Module.Free ℝ E] [Module.Finite ℝ E] [Module.Free ℝ F] [Module.Finite ℝ F]
    (L : (E × F) →ₗ[ℝ] (E × F)) :
    LinearMap.trace ℝ (E × F) L =
      LinearMap.trace ℝ E (LinearMap.fst ℝ E F ∘ₗ L ∘ₗ LinearMap.inl ℝ E F) +
        LinearMap.trace ℝ F (LinearMap.snd ℝ E F ∘ₗ L ∘ₗ LinearMap.inr ℝ E F) := by
  have hid : L = (L ∘ₗ LinearMap.inl ℝ E F) ∘ₗ LinearMap.fst ℝ E F +
      (L ∘ₗ LinearMap.inr ℝ E F) ∘ₗ LinearMap.snd ℝ E F := by
    ext x <;> simp [← map_add]
  conv_lhs => rw [hid]
  rw [map_add, LinearMap.trace_comp_comm' (LinearMap.fst ℝ E F),
    LinearMap.trace_comp_comm' (LinearMap.snd ℝ E F)]

/-- Partial derivative of the spray's acceleration in the velocity. -/
noncomputable def sprayVelDeriv (μ : Ed d → ℝ) (q : Phase d) : Ed d →L[ℝ] Ed d :=
  (-2 * fderiv ℝ μ q.1 q.2) • ContinuousLinearMap.id ℝ (Ed d) +
    ((-2 : ℝ) • fderiv ℝ μ q.1).smulRight q.2 +
      ((2 : ℝ) • (innerSL ℝ q.2)).smulRight (gradient μ q.1)

lemma hasFDerivAt_spray_vel (μ : Ed d → ℝ) (q : Phase d) :
    HasFDerivAt (fun k : Ed d => (conformalSpray μ (q.1, k)).2) (sprayVelDeriv μ q) q.2 := by
  have hℓ : HasFDerivAt (fun k : Ed d => -2 * fderiv ℝ μ q.1 k)
      ((-2 : ℝ) • fderiv ℝ μ q.1) q.2 :=
    ((fderiv ℝ μ q.1).hasFDerivAt (x := q.2)).const_mul (-2 : ℝ)
  have h1 := hℓ.smul (hasFDerivAt_id (𝕜 := ℝ) q.2)
  have hn : HasFDerivAt (fun k : Ed d => ‖k‖ ^ 2) ((2 : ℕ) • (innerSL ℝ q.2)) q.2 :=
    (hasStrictFDerivAt_norm_sq q.2).hasFDerivAt
  have h2 := hn.smul_const (gradient μ q.1)
  have h := h1.add h2
  have hfun : (fun k : Ed d => (conformalSpray μ (q.1, k)).2) =
      fun k => (-2 * fderiv ℝ μ q.1 k) • id k + ‖k‖ ^ 2 • gradient μ q.1 := rfl
  rw [hfun]
  refine h.congr_fderiv ?_
  rw [sprayVelDeriv, two_smul ℕ, two_smul ℝ]
  rfl

/-- `tr ∂_v a = -2d ⟨∇μ, v⟩` for the spray acceleration `a`. -/
lemma trace_sprayVelDeriv (μ : Ed d → ℝ) (q : Phase d) :
    LinearMap.trace ℝ (Ed d) (sprayVelDeriv μ q : Ed d →ₗ[ℝ] Ed d) =
      -2 * d * fderiv ℝ μ q.1 q.2 := by
  have hsr : ∀ (f : Ed d →L[ℝ] ℝ) (y : Ed d),
      ((f.smulRight y : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d) =
        (f : Ed d →ₗ[ℝ] ℝ).smulRight y := fun f y => by ext; simp
  simp only [sprayVelDeriv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, hsr, map_add, map_smul,
    LinearMap.trace_id, LinearMap.trace_smulRight, finrank_euclideanSpace_fin]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    smul_eq_mul]
  rw [real_inner_comm, inner_gradient]
  ring

/-- **Trace of the derivative of the spray:** `tr DS(x, v) = -2d ⟨∇μ(x), v⟩`. -/
theorem trace_fderiv_conformalSpray {μ : Ed d → ℝ} {q : Phase d}
    (hS : DifferentiableAt ℝ (conformalSpray μ) q) :
    LinearMap.trace ℝ (Phase d) (fderiv ℝ (conformalSpray μ) q : Phase d →ₗ[ℝ] Phase d) =
      -2 * d * fderiv ℝ μ q.1 q.2 := by
  set L := fderiv ℝ (conformalSpray μ) q
  have hS' : HasFDerivAt (conformalSpray μ) L q := hS.hasFDerivAt
  -- `x`-block: `x ↦ (S (x, v)).1 = v` is constant.
  have hx0' := hS'.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  have hx : HasFDerivAt (fun x : Ed d => (conformalSpray μ (x, q.2)).1)
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).comp
        (L.comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))) q.1 :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp q.1 hx0'
  have hx0 : HasFDerivAt (fun x : Ed d => (conformalSpray μ (x, q.2)).1) (0 : Ed d →L[ℝ] Ed d)
      q.1 := by
    simpa [conformalSpray] using hasFDerivAt_const q.2 q.1
  have h11 := hx.unique hx0
  -- `v`-block.
  have hv0' := hS'.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hv : HasFDerivAt (fun k : Ed d => (conformalSpray μ (q.1, k)).2)
      ((ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).comp
        (L.comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))) q.2 :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp q.2 hv0'
  have h22 := hv.unique (hasFDerivAt_spray_vel μ q)
  rw [trace_prod_eq]
  have e11 : LinearMap.fst ℝ (Ed d) (Ed d) ∘ₗ (L : Phase d →ₗ[ℝ] Phase d) ∘ₗ
      LinearMap.inl ℝ (Ed d) (Ed d) = 0 := by
    have := congrArg (fun T : Ed d →L[ℝ] Ed d => (T : Ed d →ₗ[ℝ] Ed d)) h11
    simpa using this
  have e22 : LinearMap.snd ℝ (Ed d) (Ed d) ∘ₗ (L : Phase d →ₗ[ℝ] Phase d) ∘ₗ
      LinearMap.inr ℝ (Ed d) (Ed d) = (sprayVelDeriv μ q : Ed d →ₗ[ℝ] Ed d) := by
    have := congrArg (fun T : Ed d →L[ℝ] Ed d => (T : Ed d →ₗ[ℝ] Ed d)) h22
    simpa using this
  rw [e11, e22, map_zero, zero_add, trace_sprayVelDeriv]

/-! ## The Liouville identity `div (w S) = 0` -/

lemma hasFDerivAt_liouvilleWeight {μ : Ed d → ℝ} {q : Phase d}
    (hμ : DifferentiableAt ℝ μ q.1) :
    HasFDerivAt (fun p : Phase d => liouvilleWeight d μ p.1)
      ((liouvilleWeight d μ q.1 * (2 * d)) •
        (fderiv ℝ μ q.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))) q := by
  have h1 : HasFDerivAt (fun p : Phase d => μ p.1)
      ((fderiv ℝ μ q.1).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))) q :=
    hμ.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt
  have h2 := (h1.const_mul (2 * d : ℝ)).exp
  unfold liouvilleWeight
  refine h2.congr_fderiv ?_
  ext p <;> simp [smul_smul, mul_comm]

/-- **Liouville identity for the spray:** `D w · S + w · tr DS = 0` with `w = e^{2dμ}`. -/
theorem liouvilleWeight_deriv_add_trace {μ : Ed d → ℝ} {q : Phase d}
    (hμ : DifferentiableAt ℝ μ q.1) (hS : DifferentiableAt ℝ (conformalSpray μ) q) :
    fderiv ℝ (fun p : Phase d => liouvilleWeight d μ p.1) q (conformalSpray μ q) +
      liouvilleWeight d μ q.1 *
        LinearMap.trace ℝ (Phase d) (fderiv ℝ (conformalSpray μ) q : Phase d →ₗ[ℝ] Phase d)
      = 0 := by
  rw [(hasFDerivAt_liouvilleWeight hμ).fderiv, trace_fderiv_conformalSpray hS]
  simp [conformalSpray]
  ring


/-! ## Jacobi's formula at the identity, for operators -/

open scoped Matrix.Norms.Elementwise in
/-- If `Φ(0) = id` and `Φ'(0) = L`, then `(det Φ)'(0) = tr L`. -/
lemma hasDerivAt_det_clm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : ℝ → E →L[ℝ] E} {L : E →L[ℝ] E} (hΦ : HasDerivAt Φ L 0)
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ E) :
    HasDerivAt (fun s => (Φ s).det) (LinearMap.trace ℝ E (L : E →ₗ[ℝ] E)) 0 := by
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  let T' := LinearMap.toContinuousLinearMap T
  have hT0' := (T'.hasFDerivAt (x := Φ 0)).comp_hasDerivAt (x := (0 : ℝ)) hΦ
  have hT : HasDerivAt (fun s => T' (Φ s)) (T' L) 0 := hT0'
  have hT0 : T' (Φ 0) = 1 := by
    simp [T', T, h0]
  have hd := HasDerivAt.det_of_mul (Φ := fun s => T' (Φ s)) (A := T' L) (t := 0)
    (by rw [hT0, mul_one]; exact hT)
  rw [hT0, Matrix.det_one, mul_one] at hd
  have e1 : (fun s => (T' (Φ s)).det) = fun s => (Φ s).det := by
    funext s
    exact LinearMap.det_toMatrix b _
  have e2 : (T' L).trace = LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) :=
    (LinearMap.trace_eq_matrix_trace ℝ b _).symm
  rw [e1, e2] at hd
  exact hd

/-! ## Invariance of the Liouville measure under the flow -/

section Flow

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

lemma differentiable_conformalGeodesicFlow (t : ℝ) :
    Differentiable ℝ (conformalGeodesicFlow hμ hR t) := by
  have h := (conformalGeodesicFlow_contDiff hμ hR 1).differentiable (by simp)
  intro q
  have hi : DifferentiableAt ℝ (fun q : Phase d => (q, t)) q :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have h2 := (h (q, t)).comp q hi
  exact h2

/-- The variational equation at time `0`: `∂ₛ Dφₛ(p)|_{s=0} = DW(p)`. -/
lemma hasDerivAt_fderiv_flow_zero (p : Phase d) :
    HasDerivAt (fun s => fderiv ℝ (conformalGeodesicFlow hμ hR s) p)
      (fderiv ℝ (cutoffField μ hR) p) 0 := by
  have hb := cutoffField_bounds hμ hR
  set K : ℝ≥0 := hb.choose_spec.choose with hKdef
  have hW : ContDiff ℝ 1 (cutoffField μ hR) := (contDiff_cutoffField hμ hR).of_le (by simp)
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
  have heq : (fun s => fderiv ℝ (conformalGeodesicFlow hμ hR s) p) =ᶠ[𝓝 0] A p := by
    filter_upwards [hmem] with s hs
    exact (hAf p s hs).fderiv
  exact h1.congr_of_eventuallyEq heq

lemma fderiv_conformalGeodesicFlow_zero (p : Phase d) :
    fderiv ℝ (conformalGeodesicFlow hμ hR 0) p = ContinuousLinearMap.id ℝ (Phase d) := by
  have : conformalGeodesicFlow hμ hR 0 = id := funext (conformalGeodesicFlow_zero hμ hR)
  rw [this, fderiv_id]

/-- Chain rule for the group law: `Dφ_{s+t}(q) = Dφ_s(φ_t q) ∘ Dφ_t(q)`. -/
lemma fderiv_conformalGeodesicFlow_add (s t : ℝ) (q : Phase d) :
    fderiv ℝ (conformalGeodesicFlow hμ hR (s + t)) q =
      (fderiv ℝ (conformalGeodesicFlow hμ hR s) (conformalGeodesicFlow hμ hR t q)).comp
        (fderiv ℝ (conformalGeodesicFlow hμ hR t) q) := by
  have : conformalGeodesicFlow hμ hR (s + t) =
      conformalGeodesicFlow hμ hR s ∘ conformalGeodesicFlow hμ hR t :=
    funext (conformalGeodesicFlow_add hμ hR s t)
  rw [this, fderiv_comp q (differentiable_conformalGeodesicFlow hμ hR s _)
    (differentiable_conformalGeodesicFlow hμ hR t q)]

include hμ in
/-- Where the spatial cut-off is `1`, `D c · S = 0` for the scalar cut-off
`c = χ(x) ψ(E)`: `χ` has a maximum there and `E` is conserved by `S`. -/
lemma fderiv_cutoffScalar_spray {q : Phase d} (hq : ‖q.1‖ ≤ R) :
    fderiv ℝ (fun p : Phase d => spaceBump hR p.1 * energyBump (conformalEnergy μ p)) q
      (conformalSpray μ q) = 0 := by
  have hχd : DifferentiableAt ℝ (fun x : Ed d => spaceBump hR x) q.1 :=
    ((spaceBump hR).contDiff (n := 1)).differentiable (by simp) _
  have hχ1 : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  have hmax : IsLocalMax (fun x : Ed d => spaceBump hR x) q.1 :=
    Filter.Eventually.of_forall fun x => by
      change spaceBump hR x ≤ spaceBump hR q.1
      rw [hχ1]; exact (spaceBump hR).le_one
  have hχ0 : fderiv ℝ (fun x : Ed d => spaceBump hR x) q.1 = 0 := hmax.fderiv_eq_zero
  have hEd : DifferentiableAt ℝ (conformalEnergy μ) q :=
    ((contDiff_conformalEnergy hμ).differentiable (by simp)) q
  have hψd : DifferentiableAt ℝ (fun e : ℝ => energyBump e) (conformalEnergy μ q) :=
    ((energyBump).contDiff (n := 1)).differentiable (by simp) _
  have hfst : HasFDerivAt (fun p : Phase d => spaceBump hR p.1)
      ((fderiv ℝ (fun x : Ed d => spaceBump hR x) q.1).comp
        (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))) q :=
    hχd.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt
  have hψE : HasFDerivAt (fun p : Phase d => energyBump (conformalEnergy μ p))
      ((fderiv ℝ (fun e : ℝ => energyBump e) (conformalEnergy μ q)).comp
        (fderiv ℝ (conformalEnergy μ) q)) q :=
    hψd.hasFDerivAt.comp q hEd.hasFDerivAt
  have hprod : HasFDerivAt
      (fun p : Phase d => spaceBump hR p.1 * energyBump (conformalEnergy μ p)) _ q :=
    hfst.mul hψE
  rw [hprod.fderiv]
  -- `dE · S = 0`, read off along the curve `s ↦ q + s • S q`.
  have hES : fderiv ℝ (conformalEnergy μ) q (conformalSpray μ q) = 0 := by
    have hγ : HasDerivAt (fun s : ℝ => q + s • conformalSpray μ q) (conformalSpray μ q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (conformalSpray μ q)).const_add q
    have h1 := hEd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hγ (by simp)
    have h2 := hasDerivAt_conformalEnergy_comp (hμ.differentiable (by simp)) hγ
    have h0 := conformalEnergy_deriv_spray_eq_zero μ q 1
    rw [one_smul] at h0
    simp only [zero_smul, add_zero] at h2
    rw [h0] at h2
    simpa using h1.unique h2
  simp [hχ0, hES]

include hμ in
/-- **Liouville identity for the cut-off field** where the spatial cut-off is `1`:
`D w · W + w · tr DW = 0`. -/
theorem liouvilleWeight_deriv_add_trace_cutoff {q : Phase d} (hq : ‖q.1‖ ≤ R) :
    fderiv ℝ (fun p : Phase d => liouvilleWeight d μ p.1) q (cutoffField μ hR q) +
      liouvilleWeight d μ q.1 *
        LinearMap.trace ℝ (Phase d) (fderiv ℝ (cutoffField μ hR) q : Phase d →ₗ[ℝ] Phase d)
      = 0 := by
  set c : Phase d → ℝ := fun p => spaceBump hR p.1 * energyBump (conformalEnergy μ p)
  have hcd : DifferentiableAt ℝ c q := by
    have h1 : ContDiff ℝ 1 c :=
      (((spaceBump hR).contDiff).comp contDiff_fst).mul
        ((energyBump).contDiff.comp (contDiff_conformalEnergy (hμ.of_le (by simp))))
    exact h1.differentiable (by simp) q
  have hSd : DifferentiableAt ℝ (conformalSpray μ) q :=
    ((contDiff_conformalSpray (n := 1) (hμ.of_le (by simp))).differentiable (by simp)) q
  have hμd : DifferentiableAt ℝ μ q.1 := (hμ.differentiable (by simp)) _
  have hWfd : HasFDerivAt (cutoffField μ hR)
      (c q • fderiv ℝ (conformalSpray μ) q + (fderiv ℝ c q).smulRight (conformalSpray μ q)) q :=
    hcd.hasFDerivAt.smul hSd.hasFDerivAt
  have hsr : ((fderiv ℝ c q).smulRight (conformalSpray μ q) : Phase d →ₗ[ℝ] Phase d) =
      (fderiv ℝ c q : Phase d →ₗ[ℝ] ℝ).smulRight (conformalSpray μ q) :=
    LinearMap.ext fun _ => rfl
  rw [hWfd.fderiv, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, hsr,
    map_add,
    map_smul, LinearMap.trace_smulRight]
  have hcS : fderiv ℝ c q (conformalSpray μ q) = 0 := fderiv_cutoffScalar_spray hμ hR hq
  have hL := liouvilleWeight_deriv_add_trace hμd hSd
  have hW : cutoffField μ hR q = c q • conformalSpray μ q := rfl
  rw [hW, map_smul]
  simp only [ContinuousLinearMap.coe_coe, hcS, add_zero, smul_eq_mul]
  linear_combination c q * hL

/-- At time `0`, `s ↦ w(x(s)) det Dφₛ(p)` is stationary when the spatial cut-off is `1` at `p`. -/
lemma hasDerivAt_weight_det_zero {p : Phase d} (hp : ‖p.1‖ ≤ R) :
    HasDerivAt (fun s => liouvilleWeight d μ (conformalGeodesicFlow hμ hR s p).1 *
      (fderiv ℝ (conformalGeodesicFlow hμ hR s) p).det) 0 0 := by
  have hμd : DifferentiableAt ℝ μ p.1 := (hμ.differentiable (by simp)) _
  have hf := conformalGeodesicFlow_hasDerivAt hμ hR p 0
  rw [conformalGeodesicFlow_zero] at hf
  have hw := (hasFDerivAt_liouvilleWeight (d := d) hμd).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hf
    (conformalGeodesicFlow_zero hμ hR p).symm
  have hdet := hasDerivAt_det_clm_zero (hasDerivAt_fderiv_flow_zero hμ hR p)
    (fderiv_conformalGeodesicFlow_zero hμ hR p)
  have h := hw.mul hdet
  have hid : (ContinuousLinearMap.id ℝ (Phase d)).det = 1 := by
    simp [ContinuousLinearMap.det]
  refine h.congr_deriv ?_
  have hL := liouvilleWeight_deriv_add_trace_cutoff hμ hR hp
  rw [(hasFDerivAt_liouvilleWeight (d := d) hμd).fderiv] at hL
  simp only [Function.comp_apply, conformalGeodesicFlow_zero, fderiv_conformalGeodesicFlow_zero,
    hid, mul_one]
  exact hL

/-- `t ↦ w(x(t)) det Dφ_t(q)` is stationary at every time where `|x(t)| ≤ R`. -/
lemma hasDerivAt_weight_det {q : Phase d} {t : ℝ}
    (ht : ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => liouvilleWeight d μ (conformalGeodesicFlow hμ hR s q).1 *
      (fderiv ℝ (conformalGeodesicFlow hμ hR s) q).det) 0 t := by
  set p := conformalGeodesicFlow hμ hR t q
  set J := (fderiv ℝ (conformalGeodesicFlow hμ hR t) q).det
  have hG : (fun s => liouvilleWeight d μ (conformalGeodesicFlow hμ hR s q).1 *
      (fderiv ℝ (conformalGeodesicFlow hμ hR s) q).det) =
      fun s => (liouvilleWeight d μ (conformalGeodesicFlow hμ hR (s - t) p).1 *
        (fderiv ℝ (conformalGeodesicFlow hμ hR (s - t)) p).det) * J := by
    funext s
    have hs : s = (s - t) + t := by ring
    conv_lhs => rw [hs]
    rw [conformalGeodesicFlow_add, fderiv_conformalGeodesicFlow_add]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      p, J]
    ring
  rw [hG]
  have h0 := hasDerivAt_weight_det_zero hμ hR ht
  rw [← sub_self t] at h0
  simpa using (h0.comp_sub_const t t).mul_const J

/-- **Liouville's theorem along a trajectory:** if `|x(s)| ≤ R` for `s ∈ [0, T]`, then
`e^{2dμ(x(T))} det Dφ_T(q) = e^{2dμ(x(0))}`. -/
theorem liouvilleWeight_mul_det_flow {q : Phase d} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ s ∈ Icc 0 T, ‖(conformalGeodesicFlow hμ hR s q).1‖ ≤ R) :
    liouvilleWeight d μ (conformalGeodesicFlow hμ hR T q).1 *
      (fderiv ℝ (conformalGeodesicFlow hμ hR T) q).det = liouvilleWeight d μ q.1 := by
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => liouvilleWeight d μ
      (conformalGeodesicFlow hμ hR s q).1 *
        (fderiv ℝ (conformalGeodesicFlow hμ hR s) q).det) 0 s :=
    fun s hs => hasDerivAt_weight_det hμ hR (hq s hs)
  have hc := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  rw [hc, conformalGeodesicFlow_zero, fderiv_conformalGeodesicFlow_zero]
  simp [ContinuousLinearMap.det]

lemma det_fderiv_flow_pos {q : Phase d} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ s ∈ Icc 0 T, ‖(conformalGeodesicFlow hμ hR s q).1‖ ≤ R) :
    0 < (fderiv ℝ (conformalGeodesicFlow hμ hR T) q).det := by
  have h := liouvilleWeight_mul_det_flow hμ hR hT hq
  have h1 := liouvilleWeight_pos (d := d) μ (conformalGeodesicFlow hμ hR T q).1
  have h2 := liouvilleWeight_pos (d := d) μ q.1
  by_contra hneg
  push Not at hneg
  nlinarith

lemma injective_conformalGeodesicFlow (T : ℝ) :
    Function.Injective (conformalGeodesicFlow hμ hR T) := by
  intro a b hab
  have ha := conformalGeodesicFlow_add hμ hR (-T) T a
  have hb := conformalGeodesicFlow_add hμ hR (-T) T b
  rw [neg_add_cancel, conformalGeodesicFlow_zero] at ha hb
  rw [ha, hb, hab]

/-- **Invariance of the Liouville measure:** for a measurable set `A` of initial data whose
trajectories stay in `closedBall 0 R` on `[0, T]`,
`liouvillePhase (φ_T '' A) = liouvillePhase A`. -/
theorem liouvillePhase_image_flow {A : Set (Phase d)} (hA : MeasurableSet A) {T : ℝ}
    (hT : 0 ≤ T) (hAR : ∀ q ∈ A, ∀ s ∈ Icc 0 T, ‖(conformalGeodesicFlow hμ hR s q).1‖ ≤ R) :
    liouvillePhase d μ (conformalGeodesicFlow hμ hR T '' A) = liouvillePhase d μ A := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [liouvillePhase, withDensity_apply', withDensity_apply',
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
      (fun q _ => (differentiable_conformalGeodesicFlow hμ hR T q).hasFDerivAt.hasFDerivWithinAt)
      (injective_conformalGeodesicFlow hμ hR T).injOn]
  refine setLIntegral_congr_fun hA fun q hq => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (det_fderiv_flow_pos hμ hR hT (hAR q hq)),
    mul_comm, liouvilleWeight_mul_det_flow hμ hR hT (hAR q hq)]

end Flow

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
