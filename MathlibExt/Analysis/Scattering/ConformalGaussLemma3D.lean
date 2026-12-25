/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Gauss Lemma for a Conformal Metric (AH66K, rung C1)

For the conformal metric `g = e^{2μ} I` on `ℝ^d` and its geodesic flow `φ_t` (AH66G), vary the
initial velocity of a geodesic from a fixed base point `p`: the variation field
`J(t) = Dφ_t(p, θ)(0, b)` (a Jacobi field vanishing at `t = 0`) satisfies

  `⟨J(t)_x, ẋ(t)⟩_g = t · ⟨θ, b⟩_{g(p)}`,   i.e.
  `e^{2μ(x(t))} ⟨J(t)_x, v(t)⟩ = t · e^{2μ(p)} ⟨θ, b⟩`,

as long as the trajectory stays in the ball where the cut-off flow is the geodesic flow and its
energy is in the band `[3/4, 5/4]`. In particular a variation with `⟨θ, b⟩ = 0` stays
`g`-orthogonal to the geodesic for all time: this is the Gauss lemma, the step that makes the
geodesic polar radius a calibration (rungs C3-C4 towards `ChordsCalibrated`).

## Proof
`f(t, s) = φ_t(p, θ + s b)` is `C²`. Its mixed partials commute
(`ContDiffAt.isSymmSndFDerivAt`), so `∂_t J_x = ∂_s (W(f))_x`. The first component of the
cut-off field is `c(q) v` with `c ≤ 1` and `c = 1` on the trajectory, so `c ∘ f(t, ·)` has a
maximum at `s = 0` and its derivative vanishes: `∂_t J_x = J_v`. Differentiating the conserved
energy `E(f(t, s)) = E(p, θ + s b)` in `s` and using the geodesic equation for `v̇` gives
`d/dt ⟨J_x, v⟩_g = e^{2μ(p)} ⟨θ, b⟩`. At `t = 0`, `J_x = 0`.

## Main results
* `hasDerivAt_fderiv_slice_fst`, `hasDerivAt_fderiv_slice_snd`: partial derivatives of a
  partial derivative of a `C²` map of two real variables.
* `cutoffFactor_le_one`, `cutoffFactor_eq_one`: the cut-off factor is at most `1`, with
  equality in the ball and band.
* `gauss_lemma`: the identity above.
* `gauss_lemma_orthogonal`: `⟨θ, b⟩ = 0` implies `⟨J(t)_x, v(t)⟩ = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace

/-! ## Mixed partial derivatives of a map of two real variables -/

section Mixed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}

/-- `t ↦ Df(t, s) v` has derivative `D²f(t, s) (1, 0) v`. -/
lemma hasDerivAt_fderiv_slice_fst (hf : ContDiff ℝ 2 f) (v : ℝ × ℝ) (t s : ℝ) :
    HasDerivAt (fun t' => fderiv ℝ f (t', s) v)
      (fderiv ℝ (fderiv ℝ f) (t, s) (1, 0) v) t := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun t' : ℝ => ((t', s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have h2 := (hd (t, s)).hasFDerivAt.comp_hasDerivAt t h1
  exact (h2.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)

/-- `s ↦ Df(t, s) v` has derivative `D²f(t, s) (0, 1) v`. -/
lemma hasDerivAt_fderiv_slice_snd (hf : ContDiff ℝ 2 f) (v : ℝ × ℝ) (t s : ℝ) :
    HasDerivAt (fun s' => fderiv ℝ f (t, s') v)
      (fderiv ℝ (fderiv ℝ f) (t, s) (0, 1) v) s := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s' : ℝ => ((t, s') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have h2 := (hd (t, s)).hasFDerivAt.comp_hasDerivAt s h1
  exact (h2.clm_apply (hasDerivAt_const s v)).congr_deriv (by simp)

/-- `t ↦ f(t, s)` has derivative `Df(t, s) (1, 0)`. -/
lemma hasDerivAt_slice_fst (hf : ContDiff ℝ 1 f) (t s : ℝ) :
    HasDerivAt (fun t' => f (t', s)) (fderiv ℝ f (t, s) (1, 0)) t := by
  have h1 : HasDerivAt (fun t' : ℝ => ((t', s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact ((hf.differentiable one_ne_zero) (t, s)).hasFDerivAt.comp_hasDerivAt t h1

/-- `s ↦ f(t, s)` has derivative `Df(t, s) (0, 1)`. -/
lemma hasDerivAt_slice_snd (hf : ContDiff ℝ 1 f) (t s : ℝ) :
    HasDerivAt (fun s' => f (t, s')) (fderiv ℝ f (t, s) (0, 1)) s := by
  have h1 : HasDerivAt (fun s' : ℝ => ((t, s') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact ((hf.differentiable one_ne_zero) (t, s)).hasFDerivAt.comp_hasDerivAt s h1

end Mixed

/-! ## The cut-off factor -/

section Cutoff

variable {d : ℕ} {μ : Ed d → ℝ} {R : ℝ} (hR : 0 < R)

/-- The scalar factor `c(q) = χ(x) ψ(E(q))` of the cut-off field. -/
noncomputable def cutoffFactor (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : ℝ :=
  spaceBump hR q.1 * energyBump (conformalEnergy μ q)

lemma cutoffField_eq_factor_smul (q : Phase d) :
    cutoffField μ hR q = cutoffFactor μ hR q • conformalSpray μ q := rfl

lemma cutoffFactor_le_one (q : Phase d) : cutoffFactor μ hR q ≤ 1 := by
  unfold cutoffFactor
  calc spaceBump hR q.1 * energyBump (conformalEnergy μ q)
      ≤ 1 * 1 := mul_le_mul (spaceBump hR).le_one energyBump.le_one energyBump.nonneg
        zero_le_one
    _ = 1 := one_mul 1

lemma energyBump_eq_one_of_band {E : ℝ} (hE : E ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    energyBump E = 1 := by
  refine energyBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, Real.dist_eq, abs_le]
  simp only [energyBump]
  constructor <;> linarith [hE.1, hE.2]

lemma cutoffFactor_eq_one {q : Phase d} (hq : ‖q.1‖ ≤ R)
    (hE : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4)) : cutoffFactor μ hR q = 1 := by
  have hχ : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  rw [cutoffFactor, hχ, energyBump_eq_one_of_band hE, one_mul]

lemma contDiff_cutoffFactor (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) :
    ContDiff ℝ 1 (cutoffFactor μ hR) :=
  ((spaceBump hR).contDiff.comp contDiff_fst).mul
    (energyBump.contDiff.comp (contDiff_conformalEnergy (hμ.of_le (by simp))))

end Cutoff

/-! ## The Gauss lemma -/

section Gauss

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- The two-parameter family `f(t, s) = φ_t(p, θ + s b)`. -/
noncomputable def gaussFamily (p θ b : Ed d) (z : ℝ × ℝ) : Phase d :=
  φ z.1 (p, θ + z.2 • b)

lemma contDiff_gaussFamily (p θ b : Ed d) : ContDiff ℝ 2 (gaussFamily hμ hR p θ b) := by
  have hin : ContDiff ℝ 2 fun z : ℝ × ℝ => (((p, θ + z.2 • b) : Phase d), z.1) :=
    (contDiff_const.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))).prodMk
      contDiff_fst
  exact (conformalGeodesicFlow_contDiff hμ hR 2).comp hin

lemma gaussFamily_zero (p θ b : Ed d) (t : ℝ) :
    gaussFamily hμ hR p θ b (t, 0) = φ t (p, θ) := by
  simp [gaussFamily]

/-- The variation field `J(t) = ∂_s f(t, 0)`. -/
noncomputable def gaussJacobi (p θ b : Ed d) (t : ℝ) : Phase d :=
  fderiv ℝ (gaussFamily hμ hR p θ b) (t, 0) (0, 1)

/-- `J(t)` is the derivative of the flow at `(p, θ)` in the direction `(0, b)`. -/
lemma gaussJacobi_eq_fderiv (p θ b : Ed d) (t : ℝ) :
    gaussJacobi hμ hR p θ b t = fderiv ℝ (φ t) (p, θ) (0, b) := by
  have h1 := hasDerivAt_slice_snd ((contDiff_gaussFamily hμ hR p θ b).of_le (by norm_num)) t 0
  have hdiff : DifferentiableAt ℝ (φ t) (p, θ) :=
    (((conformalGeodesicFlow_contDiff hμ hR 1).comp
      (contDiff_id.prodMk contDiff_const : ContDiff ℝ 1 fun q : Phase d => (q, t))).differentiable
        one_ne_zero) (p, θ)
  have hline : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
    (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
      |>.congr_deriv (by simp))
  have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact h1.unique h2

/-- `J(0) = (0, b)`: the base point is fixed. -/
lemma gaussJacobi_zero (p θ b : Ed d) : gaussJacobi hμ hR p θ b 0 = (0, b) := by
  have h1 := hasDerivAt_slice_snd ((contDiff_gaussFamily hμ hR p θ b).of_le (by norm_num)) 0 0
  have hline : HasDerivAt (fun s : ℝ => gaussFamily hμ hR p θ b (0, s)) ((0 : Ed d), b) 0 := by
    have h : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
      (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
        |>.congr_deriv (by simp))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [gaussFamily, conformalGeodesicFlow_zero]
  exact h1.unique hline

/-- `∂_t f = W(f)`. -/
lemma fderiv_gaussFamily_time (p θ b : Ed d) (t s : ℝ) :
    fderiv ℝ (gaussFamily hμ hR p θ b) (t, s) (1, 0) =
      cutoffField μ hR (gaussFamily hμ hR p θ b (t, s)) :=
  (hasDerivAt_slice_fst ((contDiff_gaussFamily hμ hR p θ b).of_le (by norm_num)) t s).unique
    (conformalGeodesicFlow_hasDerivAt hμ hR (p, θ + s • b) t)

/-- **`∂_t J_x = J_v`** on the trajectory, in the ball and band. -/
lemma hasDerivAt_gaussJacobi_fst {p θ b : Ed d}
    (hE : conformalEnergy μ (p, θ) ∈ Icc (3 / 4 : ℝ) (5 / 4)) {t : ℝ}
    (ht : ‖(φ t (p, θ)).1‖ ≤ R) :
    HasDerivAt (fun t' => (gaussJacobi hμ hR p θ b t').1) (gaussJacobi hμ hR p θ b t).2 t := by
  set f := gaussFamily hμ hR p θ b
  have hf : ContDiff ℝ 2 f := contDiff_gaussFamily hμ hR p θ b
  set D2 := fderiv ℝ (fderiv ℝ f) (t, 0)
  -- `t ↦ J(t)` has derivative `D2 (1,0) (0,1)`
  have hJ := hasDerivAt_fderiv_slice_fst hf (0, 1) t 0
  -- symmetry of the mixed partials
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    ((hf.contDiffAt).isSymmSndFDerivAt (by simp)).eq _ _
  -- `s ↦ W(f(t, s))` has derivative `D2 (0,1) (1,0)` at `0`
  have hW : HasDerivAt (fun s => cutoffField μ hR (f (t, s))) (D2 (0, 1) (1, 0)) 0 := by
    have h := hasDerivAt_fderiv_slice_snd hf (1, 0) t 0
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (fderiv_gaussFamily_time hμ hR p θ b t s).symm
  have hW1 : HasDerivAt (fun s => (cutoffField μ hR (f (t, s))).1) (D2 (0, 1) (1, 0)).1 0 :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hW
  -- the same derivative computed as `c • v`, with `c` maximal at `s = 0`
  have hf0 : f (t, 0) = φ t (p, θ) := gaussFamily_zero hμ hR p θ b t
  have hEt : conformalEnergy μ (f (t, 0)) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hf0, conformalGeodesicFlow_energy]; exact hE
  have hc1 : cutoffFactor μ hR (f (t, 0)) = 1 :=
    cutoffFactor_eq_one hR (by rw [hf0]; exact ht) hEt
  have hfs : HasDerivAt (fun s => f (t, s)) (gaussJacobi hμ hR p θ b t) 0 :=
    hasDerivAt_slice_snd (hf.of_le (by norm_num)) t 0
  have hcd : DifferentiableAt ℝ (fun s => cutoffFactor μ hR (f (t, s))) 0 :=
    ((contDiff_cutoffFactor hR hμ).differentiable one_ne_zero _).comp 0 hfs.differentiableAt
  have hmax : IsLocalMax (fun s => cutoffFactor μ hR (f (t, s))) 0 :=
    Eventually.of_forall fun s => by
      simp only; rw [hc1]; exact cutoffFactor_le_one hR _
  have hc' : HasDerivAt (fun s => cutoffFactor μ hR (f (t, s))) 0 0 := by
    have := hcd.hasDerivAt; rwa [hmax.deriv_eq_zero] at this
  have hv : HasDerivAt (fun s => (f (t, s)).2) (gaussJacobi hμ hR p θ b t).2 0 :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hfs
  have hprod := hc'.smul hv
  rw [hc1, one_smul, zero_smul, add_zero] at hprod
  have hfun : (fun s => (cutoffField μ hR (f (t, s))).1) =
      fun s => cutoffFactor μ hR (f (t, s)) • (f (t, s)).2 := by
    funext s; simp [cutoffField_eq_factor_smul, conformalSpray]
  rw [hfun] at hW1
  have heq : (D2 (0, 1) (1, 0)).1 = (gaussJacobi hμ hR p θ b t).2 := hW1.unique hprod
  have hJ1 := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hJ
  simp only [ContinuousLinearMap.coe_fst', Function.comp_def] at hJ1
  rw [hsymm, heq] at hJ1
  exact hJ1

/-- **Energy variation:** `∂_s E(f(t, s))` at `s = 0`, computed along the trajectory, equals
its value at `t = 0`. -/
lemma gauss_energy_variation {p θ b : Ed d} (t : ℝ) :
    Real.exp (2 * μ (φ t (p, θ)).1) *
        (2 * fderiv ℝ μ (φ t (p, θ)).1 (gaussJacobi hμ hR p θ b t).1) *
          ‖(φ t (p, θ)).2‖ ^ 2 +
      Real.exp (2 * μ (φ t (p, θ)).1) *
        (2 * ⟪(φ t (p, θ)).2, (gaussJacobi hμ hR p θ b t).2⟫) =
      Real.exp (2 * μ p) * (2 * ⟪θ, b⟫) := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  set f := gaussFamily hμ hR p θ b
  have hfs : HasDerivAt (fun s => f (t, s)) (gaussJacobi hμ hR p θ b t) 0 :=
    hasDerivAt_slice_snd ((contDiff_gaussFamily hμ hR p θ b).of_le (by norm_num)) t 0
  have h1 := hasDerivAt_conformalEnergy_comp hdiff hfs
  have hf0 : f (t, 0) = φ t (p, θ) := gaussFamily_zero hμ hR p θ b t
  rw [hf0] at h1
  have hline : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
    (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
      |>.congr_deriv (by simp))
  have h2 := hasDerivAt_conformalEnergy_comp hdiff hline
  simp only [zero_smul, add_zero, map_zero, mul_zero, zero_mul, zero_add] at h2
  have h1' : HasDerivAt (fun s : ℝ => conformalEnergy μ ((p, θ + s • b) : Phase d))
      (Real.exp (2 * μ (φ t (p, θ)).1) *
        (2 * fderiv ℝ μ (φ t (p, θ)).1 (gaussJacobi hμ hR p θ b t).1) *
          ‖(φ t (p, θ)).2‖ ^ 2 +
      Real.exp (2 * μ (φ t (p, θ)).1) *
        (2 * ⟪(φ t (p, θ)).2, (gaussJacobi hμ hR p θ b t).2⟫)) 0 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [f, gaussFamily]
      exact (conformalGeodesicFlow_energy hμ hR _ t).symm)
  exact h1'.unique h2

/-- The Gauss quantity `G(t) = e^{2μ(x(t))} ⟨J(t)_x, v(t)⟩`. -/
noncomputable def gaussQuantity (p θ b : Ed d) (t : ℝ) : ℝ :=
  Real.exp (2 * μ (φ t (p, θ)).1) * ⟪(gaussJacobi hμ hR p θ b t).1, (φ t (p, θ)).2⟫

/-- `G'(t) = e^{2μ(p)} ⟨θ, b⟩` in the ball and band. -/
lemma hasDerivAt_gaussQuantity {p θ b : Ed d}
    (hE : conformalEnergy μ (p, θ) ∈ Icc (3 / 4 : ℝ) (5 / 4)) {t : ℝ}
    (ht : ‖(φ t (p, θ)).1‖ ≤ R) :
    HasDerivAt (gaussQuantity hμ hR p θ b) (Real.exp (2 * μ p) * ⟪θ, b⟫) t := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  set q := φ t (p, θ) with hq
  have hEq : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [conformalGeodesicFlow_energy]; exact hE
  have hflow := conformalGeodesicFlow_hasDerivAt hμ hR (p, θ) t
  rw [cutoffField_eq_factor_smul, cutoffFactor_eq_one hR ht hEq, one_smul] at hflow
  have hx : HasDerivAt (fun s => (φ s (p, θ)).1) q.2 t :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hflow
  have hvel : HasDerivAt (fun s => (φ s (p, θ)).2) (conformalSpray μ q).2 t :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hflow
  have hμx : HasDerivAt (fun s => μ (φ s (p, θ)).1) (fderiv ℝ μ q.1 q.2) t :=
    (hdiff q.1).hasFDerivAt.comp_hasDerivAt t hx
  have hexp := (hμx.const_mul 2).exp
  have hJ := hasDerivAt_gaussJacobi_fst hμ hR (b := b) hE ht
  have hinner := hJ.inner ℝ hvel
  have hG := hexp.mul hinner
  have hEv := gauss_energy_variation hμ hR (p := p) (θ := θ) (b := b) t
  refine hG.congr_deriv ?_
  set J := gaussJacobi hμ hR p θ b t
  have hsp : (conformalSpray μ q).2 =
      (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1 := rfl
  rw [hsp]
  simp only [inner_add_right, inner_smul_right]
  have hg : ⟪J.1, gradient μ q.1⟫ = fderiv ℝ μ q.1 J.1 := by
    rw [real_inner_comm, inner_gradient]
  rw [hg]
  simp only [← hq] at hEv ⊢
  rw [real_inner_comm J.2 q.2] at hEv
  linear_combination (1 / 2 : ℝ) * hEv

/-- **The Gauss lemma for `e^{2μ} I`.** If the energy of `(p, θ)` is in the band `[3/4, 5/4]` and
the trajectory stays in `closedBall 0 R` on `[0, T]`, then for `t ∈ [0, T]`

  `e^{2μ(x(t))} ⟨Dφ_t(p, θ)(0, b)_x, v(t)⟩ = t · e^{2μ(p)} ⟨θ, b⟩`. -/
theorem gauss_lemma {p θ b : Ed d} (hE : conformalEnergy μ (p, θ) ∈ Icc (3 / 4 : ℝ) (5 / 4))
    {T : ℝ} (hball : ∀ t ∈ Icc 0 T, ‖(φ t (p, θ)).1‖ ≤ R) :
    ∀ t ∈ Icc 0 T, Real.exp (2 * μ (φ t (p, θ)).1) *
        ⟪(fderiv ℝ (φ t) (p, θ) (0, b)).1, (φ t (p, θ)).2⟫ =
      t * (Real.exp (2 * μ p) * ⟪θ, b⟫) := by
  set k := Real.exp (2 * μ p) * ⟪θ, b⟫
  set h : ℝ → ℝ := fun t => gaussQuantity hμ hR p θ b t - t * k
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt h 0 t := fun t ht => by
    have := (hasDerivAt_gaussQuantity hμ hR (b := b) hE (hball t ht)).sub
      ((hasDerivAt_id t).mul_const k)
    convert this using 1
    · funext x; simp [h]
    · simp [k]
  have hcont : ContinuousOn h (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  have h0 : h 0 = 0 := by
    simp [h, gaussQuantity, gaussJacobi_zero]
  have := hconst t ht
  rw [h0] at this
  have hq : gaussQuantity hμ hR p θ b t = t * k := by
    simp only [h] at this; linarith
  rw [← hq, gaussQuantity, gaussJacobi_eq_fderiv]

/-- **Orthogonality form:** a variation of the initial velocity that is `g`-orthogonal to it stays
`g`-orthogonal to the geodesic. -/
theorem gauss_lemma_orthogonal {p θ b : Ed d}
    (hE : conformalEnergy μ (p, θ) ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hθb : ⟪θ, b⟫ = 0)
    {T : ℝ}
    (hball : ∀ t ∈ Icc 0 T, ‖(φ t (p, θ)).1‖ ≤ R) :
    ∀ t ∈ Icc 0 T, ⟪(fderiv ℝ (φ t) (p, θ) (0, b)).1, (φ t (p, θ)).2⟫ = 0 := by
  intro t ht
  have h := gauss_lemma hμ hR (b := b) hE hball t ht
  rw [hθb, mul_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'

end Gauss

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
