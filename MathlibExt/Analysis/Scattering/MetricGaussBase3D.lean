/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGaussLemma3D

/-!
# The Gauss lemma for a variation of the whole initial datum (AH104, rung 2d-4, first piece)

`metric_gauss_lemma` varies only the initial covector. Here the initial datum `q = (p, θ)` is moved
in an arbitrary phase-space direction `v = (v_x, v_ξ)`. With `J(t) = Dφ_t(q) v`, in the ball and on
the energy band,

  `⟨ξ(t), J(t)_x⟩ = ⟨θ, v_x⟩ + t · dH_q(v)`   (`metric_gauss_lemma_base`).

So if the base point moves inside a hypersurface along which `H(·, θ)` is constant, and `θ`
annihilates that hypersurface, the geodesics stay `g`-orthogonal to the variation: this is the
semigeodesic (Fermi) Gauss lemma used for the gauge of rung 2d-4.

## Proof
The same as `metric_gauss_lemma`: `Q(t) = ⟨ξ(t), J(t)_x⟩` has `Q' = dH_{φ_t q}(J(t))`, which energy
conservation identifies with `dH_q(v)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section GaussBase

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The two-parameter family `f(t, s) = φ_t(q + s v)`. -/
noncomputable def metricBaseFamily (q v : Phase d) (z : ℝ × ℝ) : Phase d :=
  metricFlow hG hR z.1 (q + z.2 • v)

lemma contDiff_metricBaseFamily (q v : Phase d) :
    ContDiff ℝ 2 (metricBaseFamily hG hR q v) := by
  have hin : ContDiff ℝ 2 fun z : ℝ × ℝ => ((q + z.2 • v : Phase d), z.1) :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst
  exact (metricFlow_contDiff hG hR 2).comp hin

lemma metricBaseFamily_zero (q v : Phase d) (t : ℝ) :
    metricBaseFamily hG hR q v (t, 0) = metricFlow hG hR t q := by
  simp [metricBaseFamily]

/-- The variation field `J(t) = ∂_s f(t, 0)`. -/
noncomputable def metricBaseJacobi (q v : Phase d) (t : ℝ) : Phase d :=
  fderiv ℝ (metricBaseFamily hG hR q v) (t, 0) (0, 1)

lemma hasDerivAt_line (q v : Phase d) : HasDerivAt (fun s : ℝ => q + s • v) v 0 :=
  ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q |>.congr_deriv (by simp)

/-- `J(t) = Dφ_t(q) v`. -/
lemma metricBaseJacobi_eq_fderiv (q v : Phase d) (t : ℝ) :
    metricBaseJacobi hG hR q v t = fderiv ℝ (metricFlow hG hR t) q v := by
  have h1 := hasDerivAt_slice_snd ((contDiff_metricBaseFamily hG hR q v).of_le (by norm_num)) t 0
  have h2 := (differentiableAt_metricFlow hG hR t q).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_line q v) (by simp)
  exact h1.unique h2

/-- `J(0) = v`. -/
lemma metricBaseJacobi_zero (q v : Phase d) : metricBaseJacobi hG hR q v 0 = v := by
  rw [metricBaseJacobi_eq_fderiv]
  have h : metricFlow hG hR 0 = id := funext fun q => metricFlow_zero hG hR q
  rw [h, fderiv_id]; rfl

/-- `∂_t f = W(f)`. -/
lemma fderiv_metricBaseFamily_time (q v : Phase d) (t s : ℝ) :
    fderiv ℝ (metricBaseFamily hG hR q v) (t, s) (1, 0) =
      hamCutoffField (metricHam G) hR (metricBaseFamily hG hR q v (t, s)) :=
  (hasDerivAt_slice_fst ((contDiff_metricBaseFamily hG hR q v).of_le (by norm_num)) t s).unique
    (hamFlow_hasDerivAt (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
      (q + s • v) t)

/-- **`∂_t J = DX_H(φ_t q) J`** on the trajectory, in the ball and band. -/
lemma hasDerivAt_metricBaseJacobi {q v : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (metricBaseJacobi hG hR q v)
      (fderiv ℝ (hamField (metricHam G)) (metricFlow hG hR t q) (metricBaseJacobi hG hR q v t))
      t := by
  set f := metricBaseFamily hG hR q v
  set X := hamField (metricHam G)
  have hf : ContDiff ℝ 2 f := contDiff_metricBaseFamily hG hR q v
  set D2 := fderiv ℝ (fderiv ℝ f) (t, 0)
  have hJ := hasDerivAt_fderiv_slice_fst hf (0, 1) t 0
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    ((hf.contDiffAt).isSymmSndFDerivAt (by simp)).eq _ _
  have hW : HasDerivAt (fun s => hamCutoffField (metricHam G) hR (f (t, s)))
      (D2 (0, 1) (1, 0)) 0 := by
    have h := hasDerivAt_fderiv_slice_snd hf (1, 0) t 0
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (fderiv_metricBaseFamily_time hG hR q v t s).symm
  have hf0 : f (t, 0) = metricFlow hG hR t q := metricBaseFamily_zero hG hR q v t
  have hEt : metricHam G (f (t, 0)) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hf0, metricFlow_ham]; exact hq
  have hc1 : hamCutoffFactor (metricHam G) hR (f (t, 0)) = 1 :=
    hamCutoffFactor_eq_one _ hR (by rw [hf0]; exact ht) hEt
  have hfs : HasDerivAt (fun s => f (t, s)) (metricBaseJacobi hG hR q v t) 0 :=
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
      (fderiv ℝ X (f (t, 0)) (metricBaseJacobi hG hR q v t)) 0 :=
    (differentiable_hamField_metricHam hG _).hasFDerivAt.comp_hasDerivAt 0 hfs
  have hprod := hc'.smul hX
  rw [hc1, one_smul, zero_smul, add_zero] at hprod
  have heq : D2 (0, 1) (1, 0) = fderiv ℝ X (f (t, 0)) (metricBaseJacobi hG hR q v t) :=
    hW.unique (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl))
  rw [hf0] at heq
  have hJ' : HasDerivAt (metricBaseJacobi hG hR q v) (D2 (1, 0) (0, 1)) t := hJ
  rw [hsymm, heq] at hJ'
  exact hJ'

/-- The Gauss quantity `Q(t) = ⟨ξ(t), J(t)_x⟩`. -/
noncomputable def metricBaseQuantity (q v : Phase d) (t : ℝ) : ℝ :=
  ⟪(metricFlow hG hR t q).2, (metricBaseJacobi hG hR q v t).1⟫

/-- `Q'(t) = dH_q(v)` in the ball and band. -/
lemma hasDerivAt_metricBaseQuantity {q v : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (metricBaseQuantity hG hR q v) (fderiv ℝ (metricHam G) q v) t := by
  set f := metricBaseFamily hG hR q v
  set H := metricHam G
  set X := hamField H
  set q' := metricFlow hG hR t q with hqdef
  set J := metricBaseJacobi hG hR q v t
  set Y := fderiv ℝ X q' J
  have hf : ContDiff ℝ 2 f := contDiff_metricBaseFamily hG hR q v
  have hf0 : f (t, 0) = q' := metricBaseFamily_zero hG hR q v t
  have hfs : HasDerivAt (fun s => f (t, s)) J 0 := hasDerivAt_slice_snd (hf.of_le (by norm_num)) t 0
  have hdH : Differentiable ℝ H := (contDiff_metricHam hG.smooth).differentiable (by simp)
  have hη := metricFlow_momentum hG hR hq ht
  have hJ1 : HasDerivAt (fun t' => (metricBaseJacobi hG hR q v t').1) Y.1 t :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_metricBaseJacobi hG hR hq ht)
  have hQ := hη.inner ℝ hJ1
  have hX : HasDerivAt (fun s => X (f (t, s))) Y 0 := by
    have := (differentiable_hamField_metricHam hG _).hasFDerivAt.comp_hasDerivAt 0 hfs
    rwa [hf0] at this
  have hX1 : HasDerivAt (fun s => (X (f (t, s))).1) Y.1 0 :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hX
  have hfs2 : HasDerivAt (fun s => (f (t, s)).2) J.2 0 :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 hfs
  have hL := hfs2.inner ℝ hX1
  have hHs : HasDerivAt (fun s => H (f (t, s))) (fderiv ℝ H q' J) 0 := by
    have := (hdH _).hasFDerivAt.comp_hasDerivAt 0 hfs
    rwa [hf0] at this
  have hR2 : HasDerivAt (fun s => ⟪(f (t, s)).2, (X (f (t, s))).1⟫) (2 * fderiv ℝ H q' J) 0 :=
    (hHs.const_mul 2).congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [X, hamField]; exact inner_momGrad_metricHam hG _)
  have hC : ⟪(f (t, 0)).2, Y.1⟫ + ⟪J.2, (X (f (t, 0))).1⟫ = 2 * fderiv ℝ H q' J := hL.unique hR2
  rw [hf0] at hC
  have hE0 := (hdH q).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line q v) (by simp)
  have hE : fderiv ℝ H q' J = fderiv ℝ H q v := by
    have h1 : HasDerivAt (fun s => H (f (t, s))) (fderiv ℝ H q v) 0 :=
      hE0.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        simp only [f, metricBaseFamily, H, Function.comp_apply]
        exact metricFlow_ham hG hR _ t)
    exact hHs.unique h1
  have hD := fderiv_eq_inner_grad H q' J
  refine hQ.congr_deriv ?_
  simp only [X, hamField] at hC
  rw [inner_neg_left, real_inner_comm J.2] at *
  linear_combination hC + hD + hE

/-- **The Gauss lemma for a variation of the initial datum.** If `H(q)` is in the band and the
trajectory stays in `closedBall 0 R` on `[0, T]`, then for `t ∈ [0, T]`

  `⟨ξ(t), (Dφ_t(q) v)_x⟩ = ⟨θ, v_x⟩ + t · dH_q(v)`. -/
theorem metric_gauss_lemma_base {q v : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t q).1‖ ≤ R) :
    ∀ t ∈ Icc 0 T, ⟪(metricFlow hG hR t q).2, (fderiv ℝ (metricFlow hG hR t) q v).1⟫ =
      ⟪q.2, v.1⟫ + t * fderiv ℝ (metricHam G) q v := by
  set k := fderiv ℝ (metricHam G) q v
  set h : ℝ → ℝ := fun t => metricBaseQuantity hG hR q v t - t * k
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt h 0 t := fun t ht => by
    have := (hasDerivAt_metricBaseQuantity hG hR (v := v) hq (hball t ht)).sub
      ((hasDerivAt_id t).mul_const k)
    exact this.congr_deriv (by simp [k])
  have hcont : ContinuousOn h (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  intro t ht
  have h0 : h 0 = ⟪q.2, v.1⟫ := by
    simp [h, metricBaseQuantity, metricBaseJacobi_zero, metricFlow_zero]
  have := hconst t ht
  rw [h0] at this
  have hQ : metricBaseQuantity hG hR q v t = ⟪q.2, v.1⟫ + t * k := by
    simp only [h] at this; linarith
  rw [← metricBaseJacobi_eq_fderiv, ← metricBaseQuantity, hQ]

end GaussBase

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
