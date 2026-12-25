/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/-!
# Tensors in semigeodesic gauge are controlled by their non-potential part (AH104, rung 2a)

Let `g₀ = e^{2μ}δ` with `μ` a function of `x₀` only, so that the `x₀`-lines are geodesics
orthogonal to the planes `x₀ = const`. A symmetric tensor `f` with `f₀ⱼ = 0` (semigeodesic gauge),
compactly supported in `Ω`, satisfies for every covector field `W` with `W = 0` on `∂Ω`

  `(∫_Ω e^{-μ}|f|²)² ≤ C M² ∫_Ω e^{-μ}|f − dˢW|²`,

where `M` bounds `f` and its derivatives of order at most two and `C` depends only on `μ` and `Ω`.

The proof tests `dˢW` against `f`, and removes the tangential components of `W` and then `W₀` by
solving two scalar equations along the `x₀`-lines.

## Main results
* `setIntegral_pd_eq_zero`: the divergence theorem used, without compact support.
* `exists_gauge_bound`: the estimate.
* `exists_gauge_stability`: with the ray transform estimate of rung 1, `I f` controls `f` itself.
* `exists_gauge_stability_flat`, `exists_gauge_stability_tilt`: balls, `μ = 0` and `μ = ε x₀`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D

open MeasureTheory Set Filter _root_.Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (continuous_symDeriv rayTensor
  exists_tensor_stability)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation tilt contDiff_tilt
  ballDefining contDiff_ballDefining ball_eq_ballDefining convexFoliation_flat
  convexFoliation_tilt curvForm_tilt_nonpos)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (StrictlyConvexOver
  strictlyConvexOver_flat strictlyConvexOver_tilt)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv conformalChristoffel)

noncomputable section

local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-- The coordinate derivative `∂ᵢF`. -/
def pd (i : Fin 3) (F : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ F x (EuclideanSpace.single i 1)

lemma pd_mul (i : Fin 3) {F G : E3 → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : E3) : pd i (fun y => F y * G y) x = pd i F x * G x + F x * pd i G x := by
  simp only [pd]
  rw [fderiv_fun_mul (hF x) (hG x)]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma pd_add (i : Fin 3) {F G : E3 → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : E3) : pd i (fun y => F y + G y) x = pd i F x + pd i G x := by
  simp only [pd]; rw [fderiv_fun_add (hF x) (hG x)]; rfl

lemma pd_sub (i : Fin 3) {F G : E3 → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : E3) : pd i (fun y => F y - G y) x = pd i F x - pd i G x := by
  simp only [pd]; rw [fderiv_fun_sub (hF x) (hG x)]; rfl

lemma pd_neg (i : Fin 3) (F : E3 → ℝ) (x : E3) : pd i (fun y => -F y) x = -pd i F x := by
  simp only [pd]; rw [fderiv_fun_neg]; rfl

lemma pd_exp_mul (i : Fin 3) {μ : E3 → ℝ} (hμ : Differentiable ℝ μ) (c : ℝ) (x : E3) :
    pd i (fun y => Real.exp (c * μ y)) x = c * pd i μ x * Real.exp (c * μ x) := by
  have h : HasFDerivAt (fun y => Real.exp (c * μ y)) _ x := ((hμ x).hasFDerivAt.const_mul c).exp
  simp only [pd, h.fderiv, smul_apply, smul_eq_mul]; ring

lemma contDiff_pd {n : ℕ} (i : Fin 3) {F : E3 → ℝ} (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (pd i F) := by
  have h : ContDiff ℝ n (fderiv ℝ F) := hF.fderiv_right (by exact_mod_cast le_rfl)
  exact h.clm_apply contDiff_const

lemma pd_congr (i : Fin 3) {F G : E3 → ℝ} {x : E3} (h : F =ᶠ[𝓝 x] G) : pd i F x = pd i G x := by
  simp only [pd, h.fderiv_eq]

/-- `∫_Ω ∂ₖ g = 0` for `g ∈ C¹` with `g = 0` on `∂Ω`, `Ω` bounded, open and convex. -/
theorem setIntegral_pd_eq_zero {Ω : Set E3} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {R : ℝ}
    (hR : 0 < R) (hΩR : Ω ⊆ closedBall 0 R) {g : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hb : ∀ x ∈ frontier Ω, g x = 0) (k : Fin 3) : ∫ x in Ω, pd k g x = 0 := by
  let χ : ContDiffBump (0 : E3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have h := setIntegral_fderiv_single_eq_zero hΩo hΩc (g := fun x => χ x * g x)
    (χ.contDiff.mul hg) (χ.hasCompactSupport.mul_right) (fun x hx => by simp [hb x hx]) k
  rw [← h]
  refine setIntegral_congr_fun hΩo.measurableSet fun x hx => pd_congr k ?_
  have : ball (0 : E3) (R + 1) ∈ 𝓝 x := isOpen_ball.mem_nhds (by
    have := hΩR hx; simp only [mem_closedBall, mem_ball] at this ⊢; linarith)
  filter_upwards [this] with y hy
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

/-! ### Integration along the `x₀`-lines -/

local notation "e₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)

/-- `∫₀ᴸ G(x + t e₀) dt`. -/
def lint (L : ℝ) (G : E3 → ℝ) (x : E3) : ℝ := ∫ t in (0 : ℝ)..L, G (x + t • e₀)

lemma contDiff_lint {n : ℕ} (L : ℝ) {G : E3 → ℝ} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (lint L G) := by
  have h : ContDiff ℝ n (fun z : E3 × ℝ => G (z.1 + z.2 • e₀)) :=
    hG.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  exact h.parametric_intervalIntegral (a := 0) (b := L)

lemma hasDerivAt_lint_line (L : ℝ) {G : E3 → ℝ} (hG : ContDiff ℝ 1 G) (x v : E3) :
    HasDerivAt (fun s : ℝ => lint L G (x + s • v)) (fderiv ℝ (lint L G) x v) 0 := by
  have hd : Differentiable ℝ (lint L G) :=
    (contDiff_lint (n := 1) L (by exact_mod_cast hG)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt (lint L G) (fderiv ℝ (lint L G) x) (x + (0 : ℝ) • v) := by
    simpa using (hd x).hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

lemma pd_zero_lint (L : ℝ) {G : E3 → ℝ} (hG : ContDiff ℝ 1 G) (x : E3) :
    pd 0 (lint L G) x = G (x + L • e₀) - G x := by
  set g : ℝ → ℝ := fun t => G (x + t • e₀) with hgd
  have hg : Continuous g := hG.continuous.comp (by fun_prop)
  have h2 : HasDerivAt (fun s : ℝ => lint L G (x + s • e₀)) (g L - g 0) 0 := by
    have e : (fun s : ℝ => lint L G (x + s • e₀)) =
        fun s => (∫ t in (0 : ℝ)..s + L, g t) - ∫ t in (0 : ℝ)..s, g t := by
      funext s
      rw [intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := L) g s
      rw [add_zero] at this
      rw [← this]
      simp only [lint, hgd, add_smul, add_assoc]
    rw [e]
    have hA : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s + L, g t) (g L) 0 := by
      have := (hg.integral_hasStrictDerivAt 0 (0 + L)).hasDerivAt.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const L)
      simpa [Function.comp_def] using this
    exact hA.sub (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
  have := (hasDerivAt_lint_line L hG x e₀).unique h2
  simpa [pd, hgd] using this

lemma pd_lint (L : ℝ) {G : E3 → ℝ} (hG : ContDiff ℝ 1 G) (k : Fin 3) (x : E3) :
    pd k (lint L G) x = lint L (pd k G) x := by
  have hF : ContDiff ℝ 1 (Function.uncurry fun (y : E3) (t : ℝ) => G (y + t • e₀)) :=
    hG.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := 0) (b := L)
    (f := fun (y : E3) (t : ℝ) => G (y + t • e₀)) (x₀ := x) (u := univ) univ_mem
    hF.contDiffOn
  have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ (fun y => G (y + t • e₀)) x) volume 0 L := by
    simp only [fderiv_comp_add_right]
    exact ((hG.continuous_fderiv one_ne_zero).comp (by fun_prop)).intervalIntegrable _ _
  have h' : fderiv ℝ (lint L G) x = _ := h.fderiv
  simp only [pd, lint]
  rw [h', ContinuousLinearMap.intervalIntegral_apply hi]
  simp only [fderiv_comp_add_right]

lemma lint_eq_zero {L R : ℝ} (hL : 0 ≤ L) {G : E3 → ℝ} (hG : ∀ y : E3, R < ‖y‖ → G y = 0)
    {x : E3} (hx : R < x 0) : lint L G x = 0 := by
  rw [lint, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_le hL] at ht
    refine hG _ (lt_of_lt_of_le ?_ (PiLp.norm_apply_le (x + t • e₀) 0))
    have : (x + t • e₀) 0 = x 0 + t := by simp
    rw [this, Real.norm_eq_abs]
    exact lt_of_lt_of_le (by linarith [ht.1]) (le_abs_self _)

lemma abs_lint_le {L N : ℝ} (hL : 0 ≤ L) {G : E3 → ℝ} {x : E3}
    (hG : ∀ t ∈ Icc 0 L, |G (x + t • e₀)| ≤ N) : |lint L G x| ≤ L * N := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L) (C := N)
    (f := fun t => G (x + t • e₀)) (fun t ht => by
      rw [uIoc_of_le hL] at ht
      exact hG t ⟨ht.1.le, ht.2⟩)
  rw [sub_zero, abs_of_nonneg hL, mul_comm] at this
  exact this

/-! ### The two test fields -/

/-- The divergence `∑ᵢ ∂ᵢ fᵢⱼ`. -/
def eta (f : Fin 3 → Fin 3 → E3 → ℝ) (j : Fin 3) (x : E3) : ℝ := ∑ i, pd i (f i j) x

/-- `Bⱼ`: the solution of `∂₀(e^{2μ}Bⱼ) = e^{μ}ηⱼ` that vanishes for large `x₀`. -/
def testB (μ : E3 → ℝ) (L : ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (j : Fin 3) (x : E3) : ℝ :=
  -(Real.exp (-2 * μ x) * lint L (fun y => Real.exp (1 * μ y) * eta f j y) x)

/-- The coefficient of `W₀` left after removing `W₁`, `W₂`. -/
def zeta (μ : E3 → ℝ) (L : ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  Real.exp (-1 * μ x) * (f 1 1 x + f 2 2 x) * pd 0 μ x +
    (pd 1 (testB μ L f 1) x + pd 2 (testB μ L f 2) x)

/-- `D`: the solution of `∂₀(e^{μ}D) = −e^{μ}ζ` that vanishes for large `x₀`. -/
def testD (μ : E3 → ℝ) (L : ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  Real.exp (-1 * μ x) * lint L (fun y => Real.exp (1 * μ y) * zeta μ L f y) x

section

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ 3 μ) {f : Fin 3 → Fin 3 → E3 → ℝ}
  (hf : ∀ i j, ContDiff ℝ 3 (f i j))

include hμ in
lemma contDiff_expc {n : ℕ} (hn : n ≤ 3) (c : ℝ) :
    ContDiff ℝ n (fun y => Real.exp (c * μ y)) :=
  (contDiff_const.mul (hμ.of_le (by exact_mod_cast hn))).exp

include hf in
lemma contDiff_eta (j : Fin 3) : ContDiff ℝ 2 (eta f j) := by
  have : ∀ i, ContDiff ℝ (2 : ℕ) (pd i (f i j)) := fun i =>
    contDiff_pd i (by exact_mod_cast hf i j)
  unfold eta
  exact ContDiff.sum fun i _ => by exact_mod_cast this i

include hμ hf in
lemma contDiff_testB (L : ℝ) (j : Fin 3) : ContDiff ℝ 2 (testB μ L f j) := by
  have h1 : ContDiff ℝ (2 : ℕ) (fun y => Real.exp (1 * μ y) * eta f j y) :=
    (contDiff_expc hμ (by norm_num) 1).mul (by exact_mod_cast contDiff_eta hf j)
  have h2 := ((contDiff_expc hμ (n := 2) (by norm_num) (-2)).mul (contDiff_lint L h1)).neg
  unfold testB; exact_mod_cast h2

include hμ hf in
lemma contDiff_zeta (L : ℝ) : ContDiff ℝ 1 (zeta μ L f) := by
  have hB : ∀ j k, ContDiff ℝ (1 : ℕ) (pd k (testB μ L f j)) := fun j k =>
    contDiff_pd k (by exact_mod_cast contDiff_testB hμ hf L j)
  have hμ0 : ContDiff ℝ (1 : ℕ) (pd 0 μ) := contDiff_pd 0 (hμ.of_le (by norm_num))
  have hf1 : ∀ i j, ContDiff ℝ (1 : ℕ) (f i j) := fun i j => (hf i j).of_le (by norm_num)
  have := (((contDiff_expc hμ (n := 1) (by norm_num) (-1)).mul ((hf1 1 1).add (hf1 2 2))).mul
    hμ0).add ((hB 1 1).add (hB 2 2))
  unfold zeta; exact_mod_cast this

include hμ hf in
lemma contDiff_testD (L : ℝ) : ContDiff ℝ 1 (testD μ L f) := by
  have h1 : ContDiff ℝ (1 : ℕ) (fun y => Real.exp (1 * μ y) * zeta μ L f y) :=
    (contDiff_expc hμ (by norm_num) 1).mul (by exact_mod_cast contDiff_zeta hμ hf L)
  have h2 := (contDiff_expc hμ (n := 1) (by norm_num) (-1)).mul (contDiff_lint L h1)
  unfold testD; exact_mod_cast h2

variable {R : ℝ} (hf0 : ∀ i j x, R < ‖x‖ → f i j x = 0)

include hf0 in
lemma pd_f_eq_zero (a i j : Fin 3) {x : E3} (hx : R < ‖x‖) : pd a (f i j) x = 0 := by
  have : f i j =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      using hf0 i j y hy
  rw [pd_congr a this]; simp [pd]

include hf0 in
lemma eta_eq_zero (j : Fin 3) {x : E3} (hx : R < ‖x‖) : eta f j x = 0 :=
  Finset.sum_eq_zero fun i _ => pd_f_eq_zero hf0 i i j hx

include hf0 in
lemma zeta_eq_zero {L : ℝ} (hL : 0 ≤ L) {x : E3} (hx : R < x 0) : zeta μ L f x = 0 := by
  have hn : ∀ y : E3, R < y 0 → R < ‖y‖ := fun y hy =>
    lt_of_lt_of_le hy ((le_abs_self _).trans (PiLp.norm_apply_le y 0))
  have hB : ∀ j k, pd k (testB μ L f j) x = 0 := fun j k => by
    have ho : IsOpen {y : E3 | R < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
    have : testB μ L f j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [testB, lint_eq_zero hL (fun z hz => by rw [eta_eq_zero hf0 j hz, mul_zero]) hy]
      simp
    rw [pd_congr k this]; simp [pd]
  simp [zeta, hB, hf0 _ _ x (hn x hx)]

lemma shift_gt {x : E3} (hx : ‖x‖ ≤ R) : R < (x + (2 * R + 1) • e₀) 0 := by
  have h1 : (x + (2 * R + 1) • e₀) 0 = x 0 + (2 * R + 1) := by simp
  have h2 := (abs_le.1 ((PiLp.norm_apply_le x 0).trans hx)).1
  rw [h1]; linarith

include hμ hf hf0 in
lemma pd_zero_testB (j : Fin 3) {x : E3} (hx : ‖x‖ ≤ R) :
    pd 0 (testB μ (2 * R + 1) f j) x =
      -2 * pd 0 μ x * testB μ (2 * R + 1) f j x + Real.exp (-1 * μ x) * eta f j x := by
  have h1 : ContDiff ℝ (1 : ℕ) (fun y => Real.exp (1 * μ y) * eta f j y) :=
    (contDiff_expc hμ (by norm_num) 1).mul ((contDiff_eta hf j).of_le (by norm_num))
  have hgt : R < ‖x + (2 * R + 1) • e₀‖ :=
    lt_of_lt_of_le (shift_gt hx) ((le_abs_self _).trans
      (PiLp.norm_apply_le (x + (2 * R + 1) • e₀) 0))
  have he : Real.exp (-1 * μ x) = Real.exp (-2 * μ x) * Real.exp (1 * μ x) := by
    rw [← Real.exp_add]; ring_nf
  unfold testB
  rw [pd_neg, pd_mul 0 ((contDiff_expc hμ (n := 1) (by norm_num) (-2)).differentiable (by norm_num))
    ((contDiff_lint _ h1).differentiable (by norm_num)), pd_exp_mul 0
    (hμ.differentiable (by norm_num)), pd_zero_lint _ (by exact_mod_cast h1),
    eta_eq_zero hf0 j hgt, he]
  ring

include hμ hf hf0 in
lemma pd_zero_testD (hR : 0 < R) {x : E3} (hx : ‖x‖ ≤ R) :
    pd 0 (testD μ (2 * R + 1) f) x =
      -pd 0 μ x * testD μ (2 * R + 1) f x - zeta μ (2 * R + 1) f x := by
  have h1 : ContDiff ℝ (1 : ℕ) (fun y => Real.exp (1 * μ y) * zeta μ (2 * R + 1) f y) :=
    (contDiff_expc hμ (by norm_num) 1).mul (by exact_mod_cast contDiff_zeta hμ hf _)
  have he : Real.exp (-1 * μ x) * Real.exp (1 * μ x) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  unfold testD
  rw [pd_mul 0 ((contDiff_expc hμ (n := 1) (by norm_num) (-1)).differentiable (by norm_num))
    ((contDiff_lint _ h1).differentiable (by norm_num)), pd_exp_mul 0
    (hμ.differentiable (by norm_num)), pd_zero_lint _ (by exact_mod_cast h1),
    zeta_eq_zero hf0 (by linarith) (shift_gt hx)]
  linear_combination -zeta μ (2 * R + 1) f x * he

/-- Components of `dˢW` when `μ` depends on `x₀` only. -/
lemma symDeriv_components (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0) (W : Fin 3 → E3 → ℝ) (x : E3) :
    symDeriv μ W 0 0 x = pd 0 (W 0) x - pd 0 μ x * W 0 x ∧
    symDeriv μ W 0 1 x = (pd 0 (W 1) x + pd 1 (W 0) x) / 2 - pd 0 μ x * W 1 x ∧
    symDeriv μ W 0 2 x = (pd 0 (W 2) x + pd 2 (W 0) x) / 2 - pd 0 μ x * W 2 x ∧
    symDeriv μ W 1 1 x = pd 1 (W 1) x + pd 0 μ x * W 0 x ∧
    symDeriv μ W 1 2 x = (pd 1 (W 2) x + pd 2 (W 1) x) / 2 ∧
    symDeriv μ W 2 1 x = (pd 1 (W 2) x + pd 2 (W 1) x) / 2 ∧
    symDeriv μ W 2 2 x = pd 2 (W 2) x + pd 0 μ x * W 0 x := by
  have e : ∀ i, dμ μ i x = pd i μ x := fun i => rfl
  have e' : ∀ i k, fderiv ℝ (W k) x (EuclideanSpace.single i 1) = pd i (W k) x := fun i k => rfl
  have h1 := hμ1 1 (by decide) x
  have h2 := hμ1 2 (by decide) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [symDeriv, conformalChristoffel, e, e', h1, h2, Fin.sum_univ_three, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]
    ring

/-- The pointwise identity behind the gauge estimate: up to a divergence, `e^{-μ}|f|²` equals
terms that contain only `f − dˢW` and the components `(dˢW)₀ⱼ = −(f − dˢW)₀ⱼ`. -/
lemma gauge_identity (hR : 0 < R) (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hμ : ContDiff ℝ 3 μ) (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hf0 : ∀ i j x, R < ‖x‖ → f i j x = 0) (hfs : ∀ i j x, f i j x = f j i x)
    (hfg : ∀ j x, f 0 j x = 0) {W : Fin 3 → E3 → ℝ} (hW : ∀ k, Differentiable ℝ (W k)) {x : E3}
    (hx : ‖x‖ ≤ R) :
    Real.exp (-1 * μ x) * ∑ i, ∑ j, f i j x ^ 2 =
      Real.exp (-1 * μ x) * ∑ i, ∑ j, f i j x * (f i j x - symDeriv μ W i j x) +
      (2 * symDeriv μ W 0 1 x * testB μ (2 * R + 1) f 1 x +
        2 * symDeriv μ W 0 2 x * testB μ (2 * R + 1) f 2 x +
        symDeriv μ W 0 0 x * testD μ (2 * R + 1) f x) +
      (pd 0 (fun y => -(W 1 y * testB μ (2 * R + 1) f 1 y + W 2 y * testB μ (2 * R + 1) f 2 y +
          W 0 y * testD μ (2 * R + 1) f y)) x +
        pd 1 (fun y => Real.exp (-1 * μ y) * (f 1 1 y * W 1 y + f 1 2 y * W 2 y) -
          W 0 y * testB μ (2 * R + 1) f 1 y) x +
        pd 2 (fun y => Real.exp (-1 * μ y) * (f 2 1 y * W 1 y + f 2 2 y * W 2 y) -
          W 0 y * testB μ (2 * R + 1) f 2 y) x) := by
  set L := 2 * R + 1 with hL
  have dB : ∀ j, Differentiable ℝ (testB μ L f j) := fun j =>
    (contDiff_testB hμ hf L j).differentiable (by norm_num)
  have dD : Differentiable ℝ (testD μ L f) := (contDiff_testD hμ hf L).differentiable (by norm_num)
  have dμ' : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have dE : Differentiable ℝ (fun y => Real.exp (-1 * μ y)) :=
    (contDiff_expc hμ (n := 1) (by norm_num) (-1)).differentiable (by norm_num)
  have df : ∀ i j, Differentiable ℝ (f i j) := fun i j => (hf i j).differentiable (by norm_num)
  have hz : ∀ j, pd 0 (f 0 j) x = 0 := fun j => by
    rw [show f 0 j = fun _ => 0 from funext (hfg j)]; simp [pd]
  have e1 : eta f 1 x = pd 1 (f 1 1) x + pd 2 (f 2 1) x := by
    simp [eta, Fin.sum_univ_three, hz]
  have e2 : eta f 2 x = pd 1 (f 1 2) x + pd 2 (f 2 2) x := by
    simp [eta, Fin.sum_univ_three, hz]
  have b1 := pd_zero_testB hμ hf hf0 1 hx
  have b2 := pd_zero_testB hμ hf hf0 2 hx
  have d0 := pd_zero_testD hμ hf hf0 hR hx
  rw [← hL] at b1 b2 d0
  obtain ⟨s00, s01, s02, s11, s12, s21, s22⟩ := symDeriv_components hμ1 W x
  have p0 : pd 0 (fun y => -(W 1 y * testB μ L f 1 y + W 2 y * testB μ L f 2 y +
      W 0 y * testD μ L f y)) x =
      -(pd 0 (W 1) x * testB μ L f 1 x + W 1 x * pd 0 (testB μ L f 1) x +
      (pd 0 (W 2) x * testB μ L f 2 x + W 2 x * pd 0 (testB μ L f 2) x) +
      (pd 0 (W 0) x * testD μ L f x + W 0 x * pd 0 (testD μ L f) x)) := by
    rw [pd_neg, pd_add 0 (((hW 1).fun_mul (dB 1)).fun_add ((hW 2).fun_mul (dB 2)))
        ((hW 0).fun_mul dD),
      pd_add 0 ((hW 1).fun_mul (dB 1)) ((hW 2).fun_mul (dB 2)), pd_mul 0 (hW 1) (dB 1),
      pd_mul 0 (hW 2) (dB 2), pd_mul 0 (hW 0) dD]
  have pk : ∀ k : Fin 3, k ≠ 0 → pd k (fun y => Real.exp (-1 * μ y) *
      (f k 1 y * W 1 y + f k 2 y * W 2 y) - W 0 y * testB μ L f k y) x =
      Real.exp (-1 * μ x) * (pd k (f k 1) x * W 1 x + f k 1 x * pd k (W 1) x +
        (pd k (f k 2) x * W 2 x + f k 2 x * pd k (W 2) x)) -
      (pd k (W 0) x * testB μ L f k x + W 0 x * pd k (testB μ L f k) x) := fun k hk => by
    rw [pd_sub k (dE.fun_mul (((df k 1).fun_mul (hW 1)).fun_add ((df k 2).fun_mul (hW 2))))
        ((hW 0).fun_mul (dB k)),
      pd_mul k dE (((df k 1).fun_mul (hW 1)).fun_add ((df k 2).fun_mul (hW 2))),
      pd_exp_mul k dμ', hμ1 k hk,
      pd_add k ((df k 1).fun_mul (hW 1)) ((df k 2).fun_mul (hW 2)), pd_mul k (df k 1) (hW 1),
      pd_mul k (df k 2) (hW 2), pd_mul k (hW 0) (dB k)]
    ring
  rw [p0, pk 1 (by decide), pk 2 (by decide), b1, b2, d0, e1, e2]
  simp only [Fin.sum_univ_three, hfg, fun i x => (hfs i 0 x).trans (hfg i x), s00, s01, s02, s11,
    s12, s21, s22, zeta, hfs 2 1 x]
  ring

/-- Uniform bounds for the two test fields. -/
lemma exists_test_bound (hμ : ContDiff ℝ 3 μ) (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, R < ‖x‖ → f i j x = 0) → ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) →
      (∀ a i j x, |pd a (f i j) x| ≤ M) → (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
      ∀ x : E3, ‖x‖ ≤ R → (∀ j, |testB μ (2 * R + 1) f j x| ≤ C * M) ∧
        |testD μ (2 * R + 1) f x| ≤ C * M := by
  set L := 2 * R + 1 with hL
  have hL0 : 0 ≤ L := by linarith
  have cμ : Continuous μ := hμ.continuous
  have cμ0 : Continuous (pd 0 μ) :=
    (contDiff_pd (n := 1) 0 (hμ.of_le (by norm_num))).continuous
  obtain ⟨Λ, hΛ⟩ := (isCompact_closedBall (0 : E3) (R + L)).exists_bound_of_continuousOn
    (f := fun x => Real.exp (1 * μ x) + Real.exp (-1 * μ x) + Real.exp (-2 * μ x) + |pd 0 μ x|)
    (by fun_prop)
  have hΛ0 : ∀ x : E3, ‖x‖ ≤ R + L → Real.exp (1 * μ x) ≤ Λ ∧ Real.exp (-1 * μ x) ≤ Λ ∧
      Real.exp (-2 * μ x) ≤ Λ ∧ |pd 0 μ x| ≤ Λ := fun x hx => by
    have h := (le_abs_self _).trans (hΛ x (by simpa using hx))
    have p1 := Real.exp_pos (1 * μ x); have p2 := Real.exp_pos (-1 * μ x)
    have p3 := Real.exp_pos (-2 * μ x); have p4 := abs_nonneg (pd 0 μ x)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hΛp : 0 ≤ Λ := (Real.exp_pos _).le.trans (hΛ0 0 (by simp; linarith)).1
  set b := Λ * (L * (Λ * 3)) with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨b + Λ * (L * (Λ * (Λ * 2 * Λ + 2 * b))), by positivity, ?_⟩
  intro f hf hf0 M hM h0 h1 h2 x hx
  -- the tangential source and its tangential derivatives
  have hG : ∀ j (y : E3), |Real.exp (1 * μ y) * eta f j y| ≤ Λ * (3 * M) := fun j y => by
    by_cases hy : R < ‖y‖
    · rw [eta_eq_zero hf0 j hy, mul_zero, abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (hΛ0 y (by linarith)).1 ?_ (abs_nonneg _) hΛp
      rw [eta, Fin.sum_univ_three]
      have a := abs_add_three (pd 0 (f 0 j) y) (pd 1 (f 1 j) y) (pd 2 (f 2 j) y)
      linarith [h1 0 0 j y, h1 1 1 j y, h1 2 2 j y]
  have hB : ∀ j (y : E3), ‖y‖ ≤ R + L → |testB μ L f j y| ≤ b * M := fun j y hy => by
    rw [testB, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Λ * (L * (Λ * (3 * M))) :=
          mul_le_mul (hΛ0 y hy).2.2.1 (abs_lint_le hL0 fun t _ => hG j _) (abs_nonneg _) hΛp
      _ = b * M := by rw [hb]; ring
  have dμ' : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have dη : ∀ j, Differentiable ℝ (eta f j) := fun j =>
    (contDiff_eta hf j).differentiable (by norm_num)
  have dE : ∀ c : ℝ, Differentiable ℝ (fun y => Real.exp (c * μ y)) := fun c =>
    (contDiff_expc hμ (n := 1) (by norm_num) c).differentiable (by norm_num)
  have hdη : ∀ k j (y : E3), |pd k (eta f j) y| ≤ 3 * M := fun k j y => by
    have dd : ∀ i, Differentiable ℝ (pd i (f i j)) := fun i =>
      (contDiff_pd (n := 1) i ((hf i j).of_le (by norm_num))).differentiable (by norm_num)
    have e : eta f j = fun y => pd 0 (f 0 j) y + pd 1 (f 1 j) y + pd 2 (f 2 j) y := by
      funext y; simp [eta, Fin.sum_univ_three]
    rw [e, pd_add k ((dd 0).fun_add (dd 1)) (dd 2), pd_add k (dd 0) (dd 1)]
    have a := abs_add_three (pd k (pd 0 (f 0 j)) y) (pd k (pd 1 (f 1 j)) y) (pd k (pd 2 (f 2 j)) y)
    linarith [h2 k 0 0 j y, h2 k 1 1 j y, h2 k 2 2 j y]
  have hdG : ∀ k, k ≠ 0 → ∀ j (y : E3),
      |pd k (fun y => Real.exp (1 * μ y) * eta f j y) y| ≤ Λ * (3 * M) := fun k hk j y => by
    by_cases hy : R < ‖y‖
    · have : (fun y => Real.exp (1 * μ y) * eta f j y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
        rw [eta_eq_zero hf0 j hz, mul_zero]
      have hz : pd k (fun _ : E3 => (0 : ℝ)) y = 0 := by simp [pd]
      rw [pd_congr k this, hz, abs_zero]; positivity
    · rw [pd_mul k (dE 1) (dη j), pd_exp_mul k dμ', hμ1 k hk]
      simp only [mul_zero, zero_mul, zero_add]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hΛ0 y (by linarith)).1 (hdη k j y) (abs_nonneg _) hΛp
  have hdB : ∀ k, k ≠ 0 → ∀ j (y : E3), ‖y‖ ≤ R + L → |pd k (testB μ L f j) y| ≤ b * M := by
    intro k hk j y hy
    have hc : ContDiff ℝ (1 : ℕ) (fun y => Real.exp (1 * μ y) * eta f j y) :=
      (contDiff_expc hμ (by norm_num) 1).mul ((contDiff_eta hf j).of_le (by norm_num))
    unfold testB
    rw [pd_neg, pd_mul k (dE (-2)) ((contDiff_lint _ hc).differentiable (by norm_num)),
      pd_exp_mul k dμ', hμ1 k hk, pd_lint _ (by exact_mod_cast hc)]
    simp only [mul_zero, zero_mul, zero_add]
    rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Λ * (L * (Λ * (3 * M))) :=
          mul_le_mul (hΛ0 y hy).2.2.1 (abs_lint_le hL0 fun t _ => hdG k hk j _) (abs_nonneg _) hΛp
      _ = b * M := by rw [hb]; ring
  have hZ : ∀ y : E3, ‖y‖ ≤ R + L → |zeta μ L f y| ≤ (Λ * 2 * Λ + 2 * b) * M := fun y hy => by
    have a1 : |Real.exp (-1 * μ y) * (f 1 1 y + f 2 2 y) * pd 0 μ y| ≤ Λ * (2 * M) * Λ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have : |f 1 1 y + f 2 2 y| ≤ 2 * M := by
        linarith [abs_add_le (f 1 1 y) (f 2 2 y), h0 1 1 y, h0 2 2 y]
      exact mul_le_mul (mul_le_mul (hΛ0 y hy).2.1 this (abs_nonneg _) hΛp) (hΛ0 y hy).2.2.2
        (abs_nonneg _) (by positivity)
    have a2 := abs_add_le (Real.exp (-1 * μ y) * (f 1 1 y + f 2 2 y) * pd 0 μ y)
      (pd 1 (testB μ L f 1) y + pd 2 (testB μ L f 2) y)
    have a3 := abs_add_le (pd 1 (testB μ L f 1) y) (pd 2 (testB μ L f 2) y)
    have a4 := hdB 1 (by decide) 1 y hy
    have a5 := hdB 2 (by decide) 2 y hy
    rw [zeta]; nlinarith
  have hq : 0 ≤ Λ * (L * (Λ * (Λ * 2 * Λ + 2 * b))) := by positivity
  refine ⟨fun j => (hB j x (by linarith)).trans ?_, ?_⟩
  · rw [add_mul]; linarith [mul_nonneg hq hM]
  · rw [testD, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Λ * (L * (Λ * ((Λ * 2 * Λ + 2 * b) * M))) := by
          refine mul_le_mul (hΛ0 x (by linarith)).2.1 (abs_lint_le hL0 fun t ht => ?_)
            (abs_nonneg _) hΛp
          have hy : ‖x + t • e₀‖ ≤ R + L := by
            refine (norm_add_le _ _).trans (add_le_add hx ?_)
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
            exact ht.2
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hΛ0 _ hy).1 (hZ _ hy) (abs_nonneg _) hΛp
      _ ≤ _ := by rw [add_mul]; nlinarith [mul_nonneg hb0 hM]

/-- `(∫_Ω g)² ≤ (|Ω| + 1) ∫_Ω g²`. -/
lemma sq_setIntegral_le {Ω : Set E3} (hv : volume Ω ≠ ⊤) {g : E3 → ℝ} (hg : IntegrableOn g Ω)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Ω) :
    (∫ x in Ω, g x) ^ 2 ≤ (volume.real Ω + 1) * ∫ x in Ω, g x ^ 2 := by
  set V := volume.real Ω
  have hV : 0 ≤ V := measureReal_nonneg
  set A := ∫ x in Ω, g x
  set c := A / (V + 1)
  have h : 0 ≤ ∫ x in Ω, (g x - c) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x in Ω, (g x - c) ^ 2 = (∫ x in Ω, g x ^ 2) - 2 * c * A + c ^ 2 * V := by
    have h1 : IntegrableOn (fun x => 2 * c * g x) Ω := hg.const_mul _
    have h2 : IntegrableOn (fun _ : E3 => c ^ 2) Ω := integrableOn_const hv
    have h3 : IntegrableOn (fun x => g x ^ 2 - 2 * c * g x) Ω := hg2.sub h1
    rw [show (fun x => (g x - c) ^ 2) = fun x => g x ^ 2 - 2 * c * g x + c ^ 2 from by
      funext x; ring, integral_add h3 h2, integral_sub hg2 h1, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    ring
  have hc : c * (V + 1) = A := div_mul_cancel₀ _ (by positivity)
  rw [e] at h
  have : c * A ≤ ∫ x in Ω, g x ^ 2 := by
    have h' : c ^ 2 * V + c ^ 2 = c * A := by rw [← hc]; ring
    linarith [sq_nonneg c]
  calc A ^ 2 = (V + 1) * (c * A) := by rw [← mul_assoc, mul_comm (V + 1), hc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- **Gauge estimate.** `μ` depends on `x₀` only; `f` is a symmetric `C³` tensor with `f₀ⱼ = 0`,
zero off `closedBall 0 R ⊇ Ω`, and `M` bounds `f` and its first and second derivatives. For every
`C³` covector field `W` with `W = 0` on `∂Ω`, `∫_Ω e^{-μ}|f|²` is controlled by `f − dˢW`. -/
theorem exists_gauge_bound (hμ : ContDiff ℝ 3 μ) (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    {R : ℝ} (hR : 0 < R) {Ω : Set E3} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩR : Ω ⊆ closedBall 0 R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, R < ‖x‖ → f i j x = 0) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) → (∀ a i j x, |pd a (f i j) x| ≤ M) →
      (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
      ∀ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) → (∀ k, ∀ x ∈ frontier Ω, W k x = 0) →
        (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
          C * M ^ 2 * ∫ x in Ω, Real.exp (-μ x) *
            ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 := by
  obtain ⟨C₁, hC₁, hBD⟩ := exists_test_bound hμ hμ1 hR
  obtain ⟨Λ, hΛ⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (f := fun x => Real.exp (μ x) + Real.exp (-μ x)) (by
      have := hμ.continuous; fun_prop)
  have hΛ0 : ∀ x : E3, ‖x‖ ≤ R → Real.exp (μ x) ≤ Λ ∧ Real.exp (-μ x) ≤ Λ := fun x hx => by
    have h := (le_abs_self _).trans (hΛ x (by simpa using hx))
    have p1 := Real.exp_pos (μ x); have p2 := Real.exp_pos (-μ x)
    constructor <;> linarith
  have hΛp : 0 ≤ Λ := (Real.exp_pos _).le.trans (hΛ0 0 (by simp; linarith)).1
  have hv : volume Ω ≠ ⊤ := ((measure_mono hΩR).trans_lt measure_closedBall_lt_top).ne
  set C₂ := √Λ * (9 * Λ + 5 * C₁) with hC₂
  refine ⟨C₂ ^ 2 * (volume.real Ω + 1), by positivity, ?_⟩
  intro f hf hfs hf0 hfg M hM h0 h1 h2 W hW hWb
  have hμC1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have cs : ∀ i j, Continuous (symDeriv μ W i j) := fun i j =>
    continuous_symDeriv hμC1 (fun l => (hW l).of_le (by norm_num)) i j
  have cE : Continuous fun x => Real.exp (-μ x) := Real.continuous_exp.comp hμ.continuous.neg
  set H : E3 → ℝ := fun x => Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2
    with hH
  have cH : Continuous H := cE.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
    fun j _ => ((hf i j).continuous.sub (cs i j)).pow 2)
  have hH0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hio : ∀ {F : E3 → ℝ}, Continuous F → IntegrableOn F Ω := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR
  set L := 2 * R + 1 with hL
  have cB : ∀ j, ContDiff ℝ 1 (testB μ L f j) := fun j =>
    (contDiff_testB hμ hf L j).of_le (by norm_num)
  have cD : ContDiff ℝ 1 (testD μ L f) := contDiff_testD hμ hf L
  have cW : ∀ k, ContDiff ℝ 1 (W k) := fun k => (hW k).of_le (by norm_num)
  have cf : ∀ i j, ContDiff ℝ 1 (f i j) := fun i j => (hf i j).of_le (by norm_num)
  have cE1 : ContDiff ℝ 1 (fun y => Real.exp (-1 * μ y)) := by
    exact_mod_cast contDiff_expc hμ (n := 1) (by norm_num) (-1)
  -- the fluxes
  set Φ₀ : E3 → ℝ := fun y => -(W 1 y * testB μ L f 1 y + W 2 y * testB μ L f 2 y +
    W 0 y * testD μ L f y) with hΦ₀
  set Φ : Fin 3 → E3 → ℝ := fun k y => Real.exp (-1 * μ y) * (f k 1 y * W 1 y + f k 2 y * W 2 y) -
    W 0 y * testB μ L f k y with hΦ
  have sΦ₀ : ContDiff ℝ 1 Φ₀ :=
    ((((cW 1).mul (cB 1)).add ((cW 2).mul (cB 2))).add ((cW 0).mul cD)).neg
  have sΦ : ∀ k, ContDiff ℝ 1 (Φ k) := fun k =>
    (cE1.mul (((cf k 1).mul (cW 1)).add ((cf k 2).mul (cW 2)))).sub ((cW 0).mul (cB k))
  have z0 := setIntegral_pd_eq_zero hΩo hΩc hR hΩR sΦ₀
    (fun x hx => by simp [hΦ₀, hWb _ x hx]) 0
  have z1 := setIntegral_pd_eq_zero hΩo hΩc hR hΩR (sΦ 1) (fun x hx => by simp [hΦ, hWb _ x hx]) 1
  have z2 := setIntegral_pd_eq_zero hΩo hΩc hR hΩR (sΦ 2) (fun x hx => by simp [hΦ, hWb _ x hx]) 2
  have cpd : ∀ k {F : E3 → ℝ}, ContDiff ℝ 1 F → Continuous (pd k F) := fun k F hF =>
    (contDiff_pd (n := 0) k (by exact_mod_cast hF)).continuous
  set P : E3 → ℝ := fun x => Real.exp (-1 * μ x) *
      ∑ i, ∑ j, f i j x * (f i j x - symDeriv μ W i j x) +
    (2 * symDeriv μ W 0 1 x * testB μ L f 1 x + 2 * symDeriv μ W 0 2 x * testB μ L f 2 x +
      symDeriv μ W 0 0 x * testD μ L f x) with hP
  have cP : Continuous P := by
    refine (cE1.continuous.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => (cf i j).continuous.mul ((cf i j).continuous.sub (cs i j)))).add
      (((((continuous_const.mul (cs 0 1)).mul (cB 1).continuous)).add
        ((continuous_const.mul (cs 0 2)).mul (cB 2).continuous)).add
        ((cs 0 0).mul cD.continuous))
  have hI : ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 = ∫ x in Ω, P x := by
    have e : ∀ x ∈ Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 =
        P x + (pd 0 Φ₀ x + pd 1 (Φ 1) x + pd 2 (Φ 2) x) := fun x hx => by
      have := gauge_identity hR hμ1 hμ hf hf0 hfs hfg
        (fun k => (hW k).differentiable (by norm_num)) (x := x) (by simpa using hΩR hx)
      rw [show Real.exp (-μ x) = Real.exp (-1 * μ x) by rw [neg_one_mul]]
      exact this
    have i0 := hio (cpd 0 sΦ₀)
    have i1 := hio (cpd 1 (sΦ 1))
    have i2 := hio (cpd 2 (sΦ 2))
    have i01 : IntegrableOn (fun x => pd 0 Φ₀ x + pd 1 (Φ 1) x) Ω := i0.add i1
    have i012 : IntegrableOn (fun x => pd 0 Φ₀ x + pd 1 (Φ 1) x + pd 2 (Φ 2) x) Ω := i01.add i2
    rw [setIntegral_congr_fun hΩo.measurableSet e, integral_add (hio cP) i012,
      integral_add i01 i2, integral_add i0 i1, z0, z1, z2]
    ring
  have hpt : ∀ x ∈ Ω, P x ≤ C₂ * M * √(H x) := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa using hΩR hx
    have hh : ∀ i j, |f i j x - symDeriv μ W i j x| ≤ √Λ * √(H x) := fun i j => by
      rw [← Real.sqrt_mul hΛp]
      refine Real.abs_le_sqrt ?_
      have a1 : (f i j x - symDeriv μ W i j x) ^ 2 ≤
          ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 :=
        (Finset.single_le_sum (f := fun j => (f i j x - symDeriv μ W i j x) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, (f i j x - symDeriv μ W i j x) ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
      have a2 : Real.exp (μ x) * H x = ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 := by
        rw [hH]; simp only; rw [← mul_assoc, ← Real.exp_add]; simp
      calc _ ≤ Real.exp (μ x) * H x := a1.trans a2.ge
        _ ≤ Λ * H x := mul_le_mul_of_nonneg_right (hΛ0 x hxR).1 (hH0 x)
    set q := √Λ * √(H x) with hq
    have hq0 : 0 ≤ q := by positivity
    have hs : ∀ j, |symDeriv μ W 0 j x| ≤ q := fun j => by
      have := hh 0 j; rwa [hfg j x, zero_sub, abs_neg] at this
    obtain ⟨bB, bD⟩ := hBD f hf hf0 M hM h0 h1 h2 x hxR
    have t1 : |∑ i, ∑ j, f i j x * (f i j x - symDeriv μ W i j x)| ≤ 9 * (M * q) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (abs_mul _ _).le.trans (mul_le_mul (h0 i j x) (hh i j) (abs_nonneg _) hM))).trans ?_)
      simp; linarith
    have t2 : Real.exp (-1 * μ x) * ∑ i, ∑ j, f i j x * (f i j x - symDeriv μ W i j x) ≤
        Λ * (9 * (M * q)) := by
      rw [neg_one_mul]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans t1) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (hΛ0 x hxR).2 (by positivity))
    have t3 : ∀ {u v : ℝ}, |u| ≤ q → |v| ≤ C₁ * M → u * v ≤ q * (C₁ * M) := fun hu hv =>
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul hu hv (abs_nonneg _) hq0))
    have u1 := t3 (hs 1) (bB 1)
    have u2 := t3 (hs 2) (bB 2)
    have u3 := t3 (hs 0) bD
    calc P x ≤ Λ * (9 * (M * q)) + 5 * (q * (C₁ * M)) := by simp only [hP]; linarith
      _ = C₂ * M * √(H x) := by rw [hq, hC₂]; ring
  have cS : Continuous fun x => √(H x) := Real.continuous_sqrt.comp cH
  have hS2 : ∀ x, √(H x) ^ 2 = H x := fun x => Real.sq_sqrt (hH0 x)
  have hA0 : 0 ≤ ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hle : ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 ≤
      C₂ * M * ∫ x in Ω, √(H x) := by
    rw [hI, ← integral_const_mul]
    exact setIntegral_mono_on (hio cP) (hio (continuous_const.mul cS)) hΩo.measurableSet hpt
  have hcs := sq_setIntegral_le hv (hio cS) (hio (cS.pow 2))
  simp only [hS2] at hcs
  calc _ ≤ (C₂ * M * ∫ x in Ω, √(H x)) ^ 2 := pow_le_pow_left₀ hA0 hle 2
    _ = (C₂ * M) ^ 2 * (∫ x in Ω, √(H x)) ^ 2 := by ring
    _ ≤ (C₂ * M) ^ 2 * ((volume.real Ω + 1) * ∫ x in Ω, H x) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by ring

/-- `tilt ε = ε x₀` does not depend on the tangential coordinates. -/
lemma pd_tilt (ε : ℝ) (i : Fin 3) (hi : i ≠ 0) (x : E3) : pd i (tilt ε) x = 0 := by
  have h : ∀ t : ℝ, tilt ε (x + t • EuclideanSpace.single i 1) = tilt ε x := fun t => by
    simp [tilt, hi.symm]
  have hd : DifferentiableAt ℝ (tilt ε) x := (contDiff_tilt ε).differentiable (by simp) x
  rw [pd, ← hd.lineDeriv_eq_fderiv, lineDeriv]; simp [h]

section Ray

variable (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **The ray transform controls a tensor in semigeodesic gauge, `K ≤ 0`.** Hypotheses on `μ`, `Ω`
and `h` as in `exists_tensor_stability`, and `μ` depends on `x₀` only. For each compact `K ⊆ Ω`
there is one constant `C` such that every symmetric `C³` tensor `f` supported in `K` with
`f₀ⱼ = 0`, bounded by `M` with its first and second derivatives, satisfies the bound below. No
potential part is subtracted from `f`. -/
theorem exists_gauge_stability (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) → (∀ a i j x, |pd a (f i j) x| ≤ M) →
      (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
        (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
          C * M ^ 2 * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas := by
  have hμ3 : ContDiff ℝ 3 μ := by
    exact_mod_cast hμ.of_le (m := ((3 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨C₁, hC₁, h1⟩ := exists_tensor_stability hμ hR hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  obtain ⟨C₂, hC₂, h2⟩ := exists_gauge_bound hμ3 hμ1 hR hΩo hΩc hΩR
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun f hf hfs hfK hfg M hM b0 b1 b2 => ?_⟩
  obtain ⟨W, hW, hWb, hWf⟩ := h1 f hf hfs hfK
  have hf0 : ∀ i j x, R < ‖x‖ → f i j x = 0 := fun i j x hx => by
    by_contra hne
    have : ‖x‖ ≤ R := by simpa using hΩR (hKΩ (hfK i j x hne))
    linarith
  refine (h2 f hf hfs hf0 hfg M hM b0 b1 b2 W hW hWb).trans ?_
  calc _ ≤ C₂ * M ^ 2 * _ := mul_le_mul_of_nonneg_left hWf (by positivity)
    _ = _ := by ring

/-- `exists_gauge_stability` on a ball in the metric `e^{2ε x₀}δ`, `0 ≤ ε`, `ε (R + 1) ≤ 1/6`,
`0 < ρ ≤ R`. -/
theorem exists_gauge_stability_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) → (∀ a i j x, |pd a (f i j) x| ≤ M) →
      (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
        (∫ x in ball (0 : E3) ρ, Real.exp (-tilt ε x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
          C * M ^ 2 * ∫ x in ball (0 : E3) ρ, ∫ s,
            (rayTensor (contDiff_tilt ε) hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_tilt ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  exists_gauge_stability (contDiff_tilt ε) hR (pd_tilt ε) (curvForm_tilt_nonpos ε)
    (contDiff_ballDefining ρ) (convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR hε hεR hρR) hKc hKρ

/-- `exists_gauge_stability` on a ball in the flat metric, `0 < ρ ≤ R`. -/
theorem exists_gauge_stability_flat {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3}
    (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M → (∀ i j x, |f i j x| ≤ M) → (∀ a i j x, |pd a (f i j) x| ≤ M) →
      (∀ a b i j x, |pd a (pd b (f i j)) x| ≤ M) →
        (∫ x in ball (0 : E3) ρ, ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
          C * M ^ 2 * ∫ x in ball (0 : E3) ρ, ∫ s,
            (rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x) (s : E3)‖ ^ 2)
              ∂sphMeas := by
  have h0 : (fun _ : E3 => (0 : ℝ)) = tilt 0 := by funext x; simp [tilt]
  have := exists_gauge_stability (μ := fun _ : E3 => (0 : ℝ))
    ConformalGeodesicFlow3D.contDiff_zero_fun hR (fun i _ x => by simp [pd])
    (by rw [h0]; exact curvForm_tilt_nonpos 0)
    (contDiff_ballDefining ρ) (convexFoliation_flat hR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_flat hR hρR) hKc hKρ
  simpa only [neg_zero, Real.exp_zero, one_mul] using this

end Ray

end

end

end MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D
