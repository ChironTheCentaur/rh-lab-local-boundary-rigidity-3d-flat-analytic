/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard division in the normal variable

For `F : V × ℝ → E` of class `C^∞` (points `(a, x)`, `x` the normal variable), Hadamard's lemma
writes `F(a, x) = F(a, 0) + x • (hdiv F)(a, x)` with the smooth quotient
`(hdiv F)(a, x) = ∫₀¹ ∂ₓF(a, s x) ds`. Iterating gives the normal jet coefficients
`jetCoeff F j a = (hdiv^[j] F)(a, 0)`, and if they vanish for `j < k` on a set `U` of boundary
points, then `F = x^k • hdiv^[k] F` over `U × ℝ` (`eq_pow_smul_of_jetCoeff`), with a `C^∞`
quotient.

Piece J3e-1 of the boundary jet determination (BR2 rung J): this is the Taylor step of the
induction over `k`, done without iterated derivatives.

## Main results

* `contDiff_hdiv`: the Hadamard quotient of a `C^∞` function is `C^∞`.
* `eq_add_smul_hdiv`: `F(a, x) = F(a, 0) + x • (hdiv F)(a, x)`.
* `hdiv_zero`: `(hdiv F)(a, 0) = ∂ₓF(a, 0)`.
* `eq_pow_smul_of_jetCoeff`: vanishing jet coefficients of order `< k` on `U` give
  `F(a, x) = x^k • (hdiv^[k] F)(a, x)` for `a ∈ U`.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.Calculus.HadamardDivision

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The normal derivative `∂ₓF(a, x)` of `F : V × ℝ → E`. -/
noncomputable def normalDeriv (F : V × ℝ → E) (p : V × ℝ) : E := fderiv ℝ F p (0, 1)

/-- The Hadamard quotient `(hdiv F)(a, x) = ∫₀¹ ∂ₓF(a, s x) ds`. -/
noncomputable def hdiv (F : V × ℝ → E) (p : V × ℝ) : E :=
  ∫ s in (0 : ℝ)..1, normalDeriv F (p.1, s * p.2)

/-- The normal jet coefficient of order `j` at the boundary point `a`: `(hdiv^[j] F)(a, 0)`. -/
noncomputable def jetCoeff (F : V × ℝ → E) (j : ℕ) (a : V) : E := (hdiv^[j] F) (a, 0)

theorem contDiff_normalDeriv {F : V × ℝ → E} {n : ℕ∞} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (normalDeriv F) := by
  unfold normalDeriv
  have h := hF.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  exact h.clm_apply contDiff_const

/-- The Hadamard quotient of a `C^∞` function is `C^∞`. -/
theorem contDiff_hdiv {F : V × ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (hdiv F) := by
  have hN : ContDiff ℝ (⊤ : ℕ∞) (normalDeriv F) :=
    contDiff_normalDeriv (n := ⊤) (by simpa using hF)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : (V × ℝ) × ℝ => normalDeriv F (q.1.1, q.2 * q.1.2)) :=
    hN.comp (by fun_prop)
  exact hg.parametric_intervalIntegral (a := 0) (b := 1)

theorem contDiff_iterate_hdiv {F : V × ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (hdiv^[k] F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_hdiv ih

/-- **Hadamard's lemma** in the normal variable. -/
theorem eq_add_smul_hdiv [CompleteSpace E] {F : V × ℝ → E} (hF : ContDiff ℝ 1 F) (a : V) (x : ℝ) :
    F (a, x) = F (a, 0) + x • hdiv F (a, x) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => F (a, s * x)) (x • normalDeriv F (a, s * x)) s := by
    intro s
    have hp : HasDerivAt (fun s : ℝ => ((a, s * x) : V × ℝ)) ((0 : V), x) s :=
      (hasDerivAt_const s a).prodMk ((hasDerivAt_id s).mul_const x |>.congr_deriv (by simp))
    have hF' := (hF.differentiable one_ne_zero (a, s * x)).hasFDerivAt
    have := hF'.comp_hasDerivAt s hp
    refine this.congr_deriv ?_
    unfold normalDeriv
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have hc : Continuous (fun s : ℝ => x • normalDeriv F (a, s * x)) := by
    have : Continuous (normalDeriv F) := by
      unfold normalDeriv
      exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hftc
  simp only [one_mul, zero_mul] at hftc
  rw [hdiv, hftc]
  abel

/-- At the boundary the Hadamard quotient is the normal derivative. -/
theorem hdiv_zero [CompleteSpace E] (F : V × ℝ → E) (a : V) :
    hdiv F (a, 0) = normalDeriv F (a, 0) := by
  simp [hdiv, intervalIntegral.integral_const]

theorem jetCoeff_zero (F : V × ℝ → E) (a : V) : jetCoeff F 0 a = F (a, 0) := rfl

theorem jetCoeff_one [CompleteSpace E] (F : V × ℝ → E) (a : V) :
    jetCoeff F 1 a = normalDeriv F (a, 0) := by
  simp [jetCoeff, hdiv_zero]

/-- **Taylor step.** If the normal jet coefficients of order `< k` vanish on `U`, then over
`U × ℝ` the function is `x^k` times its `k`-fold Hadamard quotient. -/
theorem eq_pow_smul_of_jetCoeff [CompleteSpace E] {F : V × ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {U : Set V} {k : ℕ}
    (h : ∀ j < k, ∀ a ∈ U, jetCoeff F j a = 0) :
    ∀ a ∈ U, ∀ x : ℝ, F (a, x) = x ^ k • (hdiv^[k] F) (a, x) := by
  induction k with
  | zero => intro a _ x; simp
  | succ k ih =>
    intro a ha x
    have h' : ∀ j < k, ∀ a ∈ U, jetCoeff F j a = 0 := fun j hj => h j (by omega)
    rw [ih h' a ha x]
    have hk := eq_add_smul_hdiv
      ((contDiff_iterate_hdiv hF k).of_le (by exact_mod_cast le_top)) a x
    have h0 : (hdiv^[k] F) (a, 0) = 0 := h k (by omega) a ha
    rw [hk, h0, zero_add, smul_smul, ← pow_succ, Function.iterate_succ_apply']

end MathlibExt.Analysis.Calculus.HadamardDivision
