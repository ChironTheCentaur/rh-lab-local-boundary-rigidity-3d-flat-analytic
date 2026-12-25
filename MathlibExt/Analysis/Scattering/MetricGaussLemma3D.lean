/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D
public import MathlibExt.Analysis.Scattering.ConformalGaussLemma3D

/-!
# The Gauss Lemma for a General Metric (G5b, piece P2, first half)

For a smooth cometric `G = g⁻¹` and its Hamiltonian geodesic flow `φ_t` on `(x, ξ)`, vary the
initial covector of a trajectory from a fixed base point `p`: the variation field
`J(t) = Dφ_t(p, θ)(0, b)` satisfies, in the ball and on the energy band,

  `⟨ξ(t), J(t)_x⟩ = t · ⟨G(p) θ, b⟩`   (`metric_gauss_lemma`),

the Hamiltonian form of the Gauss lemma (`⟨ξ, ·⟩` is `g(ẋ, ·)`). With the polar exponential map of
`MetricExpDiffeo3D` this gives the **polar Gauss lemma** (`inner_fderiv_metricExp`):

  `⟨ξ_end, D exp_p(ξ) b⟩ = D N(ξ) b`,

`ξ_end` the covector at the endpoint of the unit geodesic, `N(ξ) = √⟨ξ, G(p) ξ⟩`. So the
covector `ξ_end` is the differential of the polar radius `N ∘ exp_p⁻¹` at `exp_p(ξ)`: the input for
the calibration giving `MetricChordsMinimize`.

## Proof
`f(t, s) = φ_t(p, θ + s b)` is `C²` with commuting mixed partials, so `∂_t J = ∂_s W(f)`, `W` the
cut-off field `c · X_H`. The cut-off factor `c ≤ 1` equals `1` on the trajectory, so `∂_s c = 0` and
`∂_t J = ∂_s X_H(f)`. With `Q(t) = ⟨ξ(t), J_x(t)⟩`,
`Q' = -⟨∂_x H, J_x⟩ + ⟨ξ, ∂_s (G(x) ξ)⟩`; differentiating `⟨ξ, G(x) ξ⟩ = 2H` in `s` gives
`⟨ξ, ∂_s (G(x) ξ)⟩ = 2 ∂_s H - ⟨G(x) ξ, J_ξ⟩`, and `∂_s H = ⟨∂_x H, J_x⟩ + ⟨G(x) ξ, J_ξ⟩`, so
`Q' = ∂_s H`, which by energy conservation is its value `⟨G(p) θ, b⟩` at `t = 0`; `Q(0) = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-! ## The cut-off factor -/

/-- The cut-off factor `χ(x) ψ(H)` of the field `hamCutoffField H = χ ψ • X_H`. -/
noncomputable def hamCutoffFactor (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : ℝ :=
  spaceBump hR q.1 * hamBump (H q)

lemma hamCutoffField_eq_factor_smul (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) :
    hamCutoffField H hR q = hamCutoffFactor H hR q • hamField H q := rfl

lemma hamCutoffFactor_le_one (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) :
    hamCutoffFactor H hR q ≤ 1 :=
  (mul_le_mul (ContDiffBump.le_one _) (ContDiffBump.le_one _) (ContDiffBump.nonneg _)
    zero_le_one).trans_eq (one_mul 1)

lemma hamCutoffFactor_eq_one (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) {q : Phase d}
    (hq : ‖q.1‖ ≤ R) (hH : H q ∈ Icc (3 / 8 : ℝ) (5 / 8)) : hamCutoffFactor H hR q = 1 := by
  have hχ : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  simp [hamCutoffFactor, hχ, hamBump_eq_one hH]

lemma contDiff_hamCutoffFactor {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ}
    (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (hamCutoffFactor H hR) :=
  ((spaceBump hR).contDiff.comp contDiff_fst).mul (hamBump.contDiff.comp hH)

/-! ## The Gauss lemma -/

section Gauss

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The two-parameter family `f(t, s) = φ_t(p, θ + s b)`. -/
noncomputable def metricGaussFamily (p θ b : Ed d) (z : ℝ × ℝ) : Phase d :=
  metricFlow hG hR z.1 (p, θ + z.2 • b)

lemma contDiff_metricGaussFamily (p θ b : Ed d) :
    ContDiff ℝ 2 (metricGaussFamily hG hR p θ b) := by
  have hin : ContDiff ℝ 2 fun z : ℝ × ℝ => (((p, θ + z.2 • b) : Phase d), z.1) :=
    (contDiff_const.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))).prodMk
      contDiff_fst
  exact (metricFlow_contDiff hG hR 2).comp hin

lemma metricGaussFamily_zero (p θ b : Ed d) (t : ℝ) :
    metricGaussFamily hG hR p θ b (t, 0) = metricFlow hG hR t (p, θ) := by
  simp [metricGaussFamily]

/-- The variation field `J(t) = ∂_s f(t, 0)`. -/
noncomputable def metricJacobi (p θ b : Ed d) (t : ℝ) : Phase d :=
  fderiv ℝ (metricGaussFamily hG hR p θ b) (t, 0) (0, 1)

lemma differentiableAt_metricFlow (t : ℝ) (q : Phase d) :
    DifferentiableAt ℝ (metricFlow hG hR t) q :=
  (((metricFlow_contDiff hG hR 1).comp
    (contDiff_id.prodMk contDiff_const : ContDiff ℝ 1 fun q : Phase d => (q, t))).differentiable
      one_ne_zero) q

/-- `J(t)` is the derivative of the flow at `(p, θ)` in the direction `(0, b)`. -/
lemma metricJacobi_eq_fderiv (p θ b : Ed d) (t : ℝ) :
    metricJacobi hG hR p θ b t = fderiv ℝ (metricFlow hG hR t) (p, θ) (0, b) := by
  have h1 := hasDerivAt_slice_snd ((contDiff_metricGaussFamily hG hR p θ b).of_le (by norm_num)) t 0
  have hline : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
    (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
      |>.congr_deriv (by simp))
  have h2 := (differentiableAt_metricFlow hG hR t (p, θ)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)
  exact h1.unique h2

/-- `J(0) = (0, b)`. -/
lemma metricJacobi_zero (p θ b : Ed d) : metricJacobi hG hR p θ b 0 = (0, b) := by
  have h1 := hasDerivAt_slice_snd ((contDiff_metricGaussFamily hG hR p θ b).of_le (by norm_num)) 0 0
  have hline :
      HasDerivAt (fun s : ℝ => metricGaussFamily hG hR p θ b (0, s)) ((0 : Ed d), b) 0 := by
    have h : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
      (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
        |>.congr_deriv (by simp))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [metricGaussFamily, metricFlow_zero]
  exact h1.unique hline

/-- `∂_t f = W(f)`. -/
lemma fderiv_metricGaussFamily_time (p θ b : Ed d) (t s : ℝ) :
    fderiv ℝ (metricGaussFamily hG hR p θ b) (t, s) (1, 0) =
      hamCutoffField (metricHam G) hR (metricGaussFamily hG hR p θ b (t, s)) :=
  (hasDerivAt_slice_fst ((contDiff_metricGaussFamily hG hR p θ b).of_le (by norm_num)) t s).unique
    (hamFlow_hasDerivAt (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
      (p, θ + s • b) t)

include hG in
lemma differentiable_hamField_metricHam : Differentiable ℝ (hamField (metricHam G)) := by
  have hH' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (metricHam G) := by
    simpa using contDiff_metricHam hG.smooth
  exact (contDiff_hamField hH').differentiable (by simp)

/-- **`∂_t J = ∂_s X_H(f)`** on the trajectory, in the ball and band. -/
lemma hasDerivAt_metricJacobi {p θ b : Ed d}
    (hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R) :
    HasDerivAt (metricJacobi hG hR p θ b)
      (fderiv ℝ (hamField (metricHam G)) (metricFlow hG hR t (p, θ)) (metricJacobi hG hR p θ b t))
      t := by
  set f := metricGaussFamily hG hR p θ b
  set X := hamField (metricHam G)
  have hf : ContDiff ℝ 2 f := contDiff_metricGaussFamily hG hR p θ b
  set D2 := fderiv ℝ (fderiv ℝ f) (t, 0)
  have hJ := hasDerivAt_fderiv_slice_fst hf (0, 1) t 0
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    ((hf.contDiffAt).isSymmSndFDerivAt (by simp)).eq _ _
  have hW : HasDerivAt (fun s => hamCutoffField (metricHam G) hR (f (t, s)))
      (D2 (0, 1) (1, 0)) 0 := by
    have h := hasDerivAt_fderiv_slice_snd hf (1, 0) t 0
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (fderiv_metricGaussFamily_time hG hR p θ b t s).symm
  have hf0 : f (t, 0) = metricFlow hG hR t (p, θ) := metricGaussFamily_zero hG hR p θ b t
  have hEt : metricHam G (f (t, 0)) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hf0, metricFlow_ham]; exact hq
  have hc1 : hamCutoffFactor (metricHam G) hR (f (t, 0)) = 1 :=
    hamCutoffFactor_eq_one _ hR (by rw [hf0]; exact ht) hEt
  have hfs : HasDerivAt (fun s => f (t, s)) (metricJacobi hG hR p θ b t) 0 :=
    hasDerivAt_slice_snd (hf.of_le (by norm_num)) t 0
  have hcd : DifferentiableAt ℝ (fun s => hamCutoffFactor (metricHam G) hR (f (t, s))) 0 :=
    ((contDiff_hamCutoffFactor (contDiff_metricHam hG.smooth) hR).differentiable
      (by simp) _).comp 0 hfs.differentiableAt
  have hmax : IsLocalMax (fun s => hamCutoffFactor (metricHam G) hR (f (t, s))) 0 :=
    Eventually.of_forall fun s => by
      simp only; rw [hc1]; exact hamCutoffFactor_le_one _ hR _
  have hc' : HasDerivAt (fun s => hamCutoffFactor (metricHam G) hR (f (t, s))) 0 0 := by
    have := hcd.hasDerivAt; rwa [hmax.deriv_eq_zero] at this
  have hX : HasDerivAt (fun s => X (f (t, s)))
      (fderiv ℝ X (f (t, 0)) (metricJacobi hG hR p θ b t)) 0 :=
    (differentiable_hamField_metricHam hG _).hasFDerivAt.comp_hasDerivAt 0 hfs
  have hprod := hc'.smul hX
  rw [hc1, one_smul, zero_smul, add_zero] at hprod
  have heq : D2 (0, 1) (1, 0) = fderiv ℝ X (f (t, 0)) (metricJacobi hG hR p θ b t) :=
    hW.unique (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl))
  rw [hf0] at heq
  have hJ' : HasDerivAt (metricJacobi hG hR p θ b) (D2 (1, 0) (0, 1)) t := hJ
  rw [hsymm, heq] at hJ'
  exact hJ'

/-- `dH_q(v) = ⟨∂_x H, v_x⟩ + ⟨∂_ξ H, v_ξ⟩`. -/
lemma fderiv_eq_inner_grad (H : Phase d → ℝ) (q v : Phase d) :
    fderiv ℝ H q v = ⟪posGrad H q, v.1⟫ + ⟪momGrad H q, v.2⟫ := by
  rw [inner_posGrad, inner_momGrad, ← map_add]
  congr 1; ext <;> simp

include hG in
/-- `⟨ξ, ∂_ξ H⟩ = 2 H` for the metric Hamiltonian. -/
lemma inner_momGrad_metricHam (q : Phase d) :
    ⟪q.2, momGrad (metricHam G) q⟫ = 2 * metricHam G q := by
  rw [momGrad_metricHam hG, metricHam]; ring

/-- The Gauss quantity `Q(t) = ⟨ξ(t), J(t)_x⟩`. -/
noncomputable def metricGaussQuantity (p θ b : Ed d) (t : ℝ) : ℝ :=
  ⟪(metricFlow hG hR t (p, θ)).2, (metricJacobi hG hR p θ b t).1⟫

/-- `Q'(t) = ⟨G(p) θ, b⟩` in the ball and band. -/
lemma hasDerivAt_metricGaussQuantity {p θ b : Ed d}
    (hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R) :
    HasDerivAt (metricGaussQuantity hG hR p θ b) ⟪G p θ, b⟫ t := by
  set f := metricGaussFamily hG hR p θ b
  set H := metricHam G
  set X := hamField H
  set q := metricFlow hG hR t (p, θ) with hqdef
  set J := metricJacobi hG hR p θ b t
  set Y := fderiv ℝ X q J
  have hf : ContDiff ℝ 2 f := contDiff_metricGaussFamily hG hR p θ b
  have hf0 : f (t, 0) = q := metricGaussFamily_zero hG hR p θ b t
  have hfs : HasDerivAt (fun s => f (t, s)) J 0 := hasDerivAt_slice_snd (hf.of_le (by norm_num)) t 0
  have hdH : Differentiable ℝ H := (contDiff_metricHam hG.smooth).differentiable (by simp)
  -- derivative of `Q`
  have hη := metricFlow_momentum hG hR hq ht
  have hJ1 : HasDerivAt (fun t' => (metricJacobi hG hR p θ b t').1) Y.1 t :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_metricJacobi hG hR hq ht)
  have hQ := hη.inner ℝ hJ1
  -- `s ↦ ⟨ξ_s, (X f_s)_x⟩ = 2 H(f_s)`
  have hX : HasDerivAt (fun s => X (f (t, s))) Y 0 := by
    have := (differentiable_hamField_metricHam hG _).hasFDerivAt.comp_hasDerivAt 0 hfs
    rwa [hf0] at this
  have hX1 : HasDerivAt (fun s => (X (f (t, s))).1) Y.1 0 :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hX
  have hfs2 : HasDerivAt (fun s => (f (t, s)).2) J.2 0 :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hfs
  have hL := hfs2.inner ℝ hX1
  have hHs : HasDerivAt (fun s => H (f (t, s))) (fderiv ℝ H q J) 0 := by
    have := (hdH _).hasFDerivAt.comp_hasDerivAt 0 hfs
    rwa [hf0] at this
  have hR2 : HasDerivAt (fun s => ⟪(f (t, s)).2, (X (f (t, s))).1⟫) (2 * fderiv ℝ H q J) 0 :=
    (hHs.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [X, hamField]; exact inner_momGrad_metricHam hG _)
  have hC : ⟪(f (t, 0)).2, Y.1⟫ + ⟪J.2, (X (f (t, 0))).1⟫ = 2 * fderiv ℝ H q J := hL.unique hR2
  rw [hf0] at hC
  -- energy conservation in `s`
  have hline : HasDerivAt (fun s : ℝ => ((p, θ + s • b) : Phase d)) ((0 : Ed d), b) 0 :=
    (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b |>.const_add θ
      |>.congr_deriv (by simp))
  have hE0 := (hdH (p, θ)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hE : fderiv ℝ H q J = ⟪G p θ, b⟫ := by
    have h1 : HasDerivAt (fun s => H (f (t, s))) (fderiv ℝ H (p, θ) (0, b)) 0 :=
      hE0.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        simp only [f, metricGaussFamily, H, Function.comp_apply]
        exact metricFlow_ham hG hR _ t)
    rw [hHs.unique h1, ← inner_momGrad, momGrad_metricHam hG]
  have hD := fderiv_eq_inner_grad H q J
  refine hQ.congr_deriv ?_
  simp only [X, hamField] at hC
  rw [inner_neg_left, real_inner_comm J.2] at *
  linear_combination hC + hD + hE

/-- **The Gauss lemma for a general metric.** If `H(p, θ)` is in the band and the trajectory stays
in `closedBall 0 R` on `[0, T]`, then for `t ∈ [0, T]`

  `⟨ξ(t), (Dφ_t(p, θ)(0, b))_x⟩ = t · ⟨G(p) θ, b⟩`. -/
theorem metric_gauss_lemma {p θ b : Ed d} (hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R) :
    ∀ t ∈ Icc 0 T, ⟪(metricFlow hG hR t (p, θ)).2,
        (fderiv ℝ (metricFlow hG hR t) (p, θ) (0, b)).1⟫ = t * ⟪G p θ, b⟫ := by
  set k := ⟪G p θ, b⟫
  set h : ℝ → ℝ := fun t => metricGaussQuantity hG hR p θ b t - t * k
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt h 0 t := fun t ht => by
    have := (hasDerivAt_metricGaussQuantity hG hR (b := b) hq (hball t ht)).sub
      ((hasDerivAt_id t).mul_const k)
    exact this.congr_deriv (by simp [k])
  have hcont : ContinuousOn h (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  have h0 : h 0 = 0 := by
    simp [h, metricGaussQuantity, metricJacobi_zero]
  have := hconst t ht
  rw [h0] at this
  have hQ : metricGaussQuantity hG hR p θ b t = t * k := by
    simp only [h] at this; linarith
  rw [← hQ, metricGaussQuantity, metricJacobi_eq_fderiv]

end Gauss

/-! ## The polar Gauss lemma -/

section Polar

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- The direction stays on the unit shell, so its variation is `G(p)`-orthogonal to it:
`⟨G(p) θ, Dθ(ξ) b⟩ = 0`. -/
lemma inner_cometric_fderiv_metricDir {p ξ : Ed d} (hξ : ξ ≠ 0) (b : Ed d) :
    ⟪G p (metricDir G p ξ), fderiv ℝ (metricDir G p) ξ b⟫ = 0 := by
  have hdH : Differentiable ℝ (metricHam G) :=
    (contDiff_metricHam hG.smooth).differentiable (by simp)
  have hdir := ((contDiffAt_metricDir hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := (hdH (p, metricDir G p ξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_const p ξ).prodMk hdir)
  have hc : (fun ξ' => metricHam G (p, metricDir G p ξ')) =ᶠ[𝓝 ξ] fun _ => (1 / 2 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with ξ' hξ'
    exact metricHam_metricDir hG hξ'
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) ξ).congr_of_eventuallyEq hc
  have h := congrArg (fun A : Ed d →L[ℝ] ℝ => A b) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply] at h
  rw [show G p (metricDir G p ξ) = momGrad (metricHam G) (p, metricDir G p ξ) from
    (momGrad_metricHam hG (p, metricDir G p ξ)).symm, inner_momGrad]
  exact h

/-- **Polar Gauss lemma.** For `ξ ≠ 0` whose unit geodesic stays in `closedBall 0 R` up to time
`N(ξ)`, the endpoint covector `ξ_end` pairs with `D exp_p(ξ)` as the differential of `N`:

  `⟨ξ_end, D exp_p(ξ) b⟩ = D N(ξ) b`. -/
theorem inner_fderiv_metricExp {p ξ : Ed d} (hξ : ξ ≠ 0)
    (hball : ∀ t ∈ Icc 0 (metricNorm G p ξ),
      ‖(metricFlow hG hR t (p, metricDir G p ξ)).1‖ ≤ R) (b : Ed d) :
    ⟪(metricFlow hG hR (metricNorm G p ξ) (p, metricDir G p ξ)).2,
        fderiv ℝ (metricExp hG hR p) ξ b⟫ = fderiv ℝ (metricNorm G p) ξ b := by
  set N := metricNorm G p ξ
  set θ := metricDir G p ξ
  set q0 : Phase d := (p, θ)
  set F : Phase d × ℝ → Ed d := fun z => (metricFlow hG hR z.2 z.1).1
  set A := fderiv ℝ F (q0, N)
  set η := (metricFlow hG hR N q0).2
  set x := (metricFlow hG hR N q0).1
  have hF : Differentiable ℝ F := (contDiff_metricFlow_fst hG hR 1).differentiable one_ne_zero
  have hdir := ((contDiffAt_metricDir hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have hN := ((contDiffAt_metricNorm hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have hι := ((hasFDerivAt_const p ξ).prodMk hdir).prodMk hN
  have hexp : HasFDerivAt (metricExp hG hR p) (A.comp
      (((0 : Ed d →L[ℝ] Ed d).prod (fderiv ℝ (metricDir G p) ξ)).prod
        (fderiv ℝ (metricNorm G p) ξ))) ξ := by
    have h := (hF (q0, N)).hasFDerivAt.comp ξ hι
    exact h
  rw [hexp.fderiv]
  set θ' := fderiv ℝ (metricDir G p) ξ b
  set N' := fderiv ℝ (metricNorm G p) ξ b
  have hsplit : A ((0, θ'), N') = A ((0, θ'), 0) + A (0, N') := by
    rw [← map_add]; congr 1; ext <;> simp
  -- the momentum partial: the Jacobi field
  have hA1 : A ((0, θ'), 0) = (fderiv ℝ (metricFlow hG hR N) q0 (0, θ')).1 := by
    have hl : HasDerivAt (fun u : ℝ => ((q0 + u • ((0 : Ed d), θ'), N) : Phase d × ℝ))
        (((0 : Ed d), θ'), (0 : ℝ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), θ')).const_add q0 |>.congr_deriv
        (by simp)).prodMk (hasDerivAt_const 0 N)
    have h1 := (hF (q0, N)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hl2 : HasDerivAt (fun u : ℝ => q0 + u • ((0 : Ed d), θ')) ((0 : Ed d), θ') 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), θ')).const_add q0 |>.congr_deriv (by simp)
    have h2 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp q0
      (differentiableAt_metricFlow hG hR N q0).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl2 (by simp)
    exact h1.unique h2
  -- the time partial: the velocity `G(x) η`
  have hq : metricHam G q0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hξ]; norm_num
  have hNn : 0 ≤ N := (metricNorm_pos hG hξ).le
  have hA2 : A (0, N') = N' • G x η := by
    have hl : HasDerivAt (fun u : ℝ => ((q0, N + u * N') : Phase d × ℝ)) ((0 : Phase d), N') 0 :=
      (hasDerivAt_const 0 q0).prodMk (((hasDerivAt_id (0 : ℝ)).mul_const N').const_add N
        |>.congr_deriv (by simp))
    have h1 := (hF (q0, N)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hv := metricFlow_velocity hG hR hq (t := N) (hball N ⟨hNn, le_rfl⟩)
    have hg : HasDerivAt (fun u : ℝ => N + u * N') N' 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const N').const_add N |>.congr_deriv (by simp)
    have h2 := hv.scomp_of_eq 0 hg (by simp)
    exact h1.unique h2
  have hgauss := metric_gauss_lemma hG hR (b := θ') hq hball N ⟨hNn, le_rfl⟩
  have horth := inner_cometric_fderiv_metricDir hG (p := p) hξ b
  have hunit := metricFlow_unitSpeed hG hR (metricHam_metricDir hG (p := p) hξ) N
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply]
  rw [hsplit, hA1, hA2, inner_add_right, inner_smul_right, hgauss, horth, real_inner_comm,
    hunit]
  ring

end Polar

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
