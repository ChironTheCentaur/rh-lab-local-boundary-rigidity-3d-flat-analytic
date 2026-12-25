/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonics3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Orthogonality of spherical harmonics of different degrees (AH84 rung 5, piece H1, part 1)

For `P ∈ harmonicPoly j`, `Q ∈ harmonicPoly k`, `j ≠ k`: `∫_{S²} P Q dσ = 0`
(`integral_harmonic_mul_eq_zero`), hence `harmL2 j ⟂ harmL2 k`.

Route (no Laplace–Beltrami operator): integrate divergences of compactly supported radial
fields over `ℝ³` (`integral_radial_mul_sum_pderiv`, from Mathlib's whole-space integration by
parts), using the polynomial identities `Σᵢ ∂ᵢ(P ∂ᵢQ − Q ∂ᵢP) = 0` and
`Σᵢ xᵢ(P ∂ᵢQ − Q ∂ᵢP) = (k − j) P Q` (Euler), and `Σᵢ ∂ᵢ(xᵢ F) = (d + 3) F`; this gives
`∫ a(|x|²) P Q dx = 0` for a bump `a ≥ 0`, and polar coordinates
(`integral_radial_mul_homogeneous`) turn that into `∫_{S²} P Q dσ = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module

/-! ### Line derivatives of polynomials -/

lemma evalE_X (i : Fin 3) (x : Ed 3) : evalE (X i) x = x i := by simp [evalE]

lemma evalE_mul (P Q : MvPolynomial (Fin 3) ℝ) (x : Ed 3) :
    evalE (P * Q) x = evalE P x * evalE Q x := by simp [evalE]

lemma evalE_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin 3) ℝ) (x : Ed 3) :
    evalE (∑ i ∈ s, P i) x = ∑ i ∈ s, evalE (P i) x := by simp [evalE, map_sum]

lemma evalE_natCast_smul (n : ℕ) (P : MvPolynomial (Fin 3) ℝ) (x : Ed 3) :
    evalE (n • P) x = n * evalE P x := by simp [evalE]

/-- The line derivative of a polynomial: `d/dt P(x + t v)|₀ = Σᵢ vᵢ ∂ᵢP(x)`. -/
lemma hasDerivAt_evalE_line (R : MvPolynomial (Fin 3) ℝ) (x v : Ed 3) :
    HasDerivAt (fun t : ℝ => evalE R (x + t • v)) (∑ i, v i * evalE (pderiv i R) x) 0 := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa [evalE] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    have := hp.add hq
    simp only [evalE_add, map_add, mul_add, Finset.sum_add_distrib]
    convert this using 1
  | mul_X p n hp =>
    have hl : HasDerivAt (fun t : ℝ => (x + t • v) n) (v n) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (v n)).const_add (x n)
      simpa using this
    have := hp.mul hl
    convert this using 1
    · funext t; simp [evalE]
    · simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, zero_smul, add_zero, evalE_add,
        evalE_mul, evalE_X]
      fin_cases n <;> simp [Fin.sum_univ_three, evalE, Pi.single_apply] <;> ring

/-! ### Radial weights -/

lemma hasCompactSupport_radial {c : ℝ → ℝ} (hcs : HasCompactSupport c) :
    HasCompactSupport (fun x : Ed 3 => c (‖x‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Ed 3) (|M| + 1)) fun x hx => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h1 := hM hmem
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  nlinarith [abs_nonneg M, le_abs_self M, norm_nonneg x]

lemma hasLineDerivAt_radial {c : ℝ → ℝ} (hc : Differentiable ℝ c) (x v : Ed 3) :
    HasLineDerivAt ℝ (fun y : Ed 3 => c (‖y‖ ^ 2))
      (deriv c (‖x‖ ^ 2) * (2 * inner ℝ x v)) x v := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 := h1.norm_sq
  have hc' : HasDerivAt c (deriv c (‖x‖ ^ 2)) (‖x + (0 : ℝ) • v‖ ^ 2) := by
    rw [zero_smul, add_zero]; exact (hc _).hasDerivAt
  have h3 := hc'.comp (0 : ℝ) h2
  simp only [zero_smul, add_zero] at h3
  simpa [HasLineDerivAt, Function.comp_def] using h3

/-- **Whole-space integration by parts against a radial weight.** For `c ∈ C¹_c(ℝ)` and a
polynomial `R`, `∫ c(|x|²) ∂ᵢR = −∫ 2 c'(|x|²) xᵢ R`. -/
lemma integral_radial_mul_pderiv {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c)
    (R : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : Ed 3, c (‖x‖ ^ 2) * evalE (pderiv i R) x =
      -∫ x : Ed 3, 2 * deriv c (‖x‖ ^ 2) * (x i * evalE R x) := by
  have hcd : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  set v : Ed 3 := EuclideanSpace.single i 1
  have hψ := hasCompactSupport_radial hcs
  have hψ' := hasCompactSupport_radial hcs.deriv
  have hcont : Continuous fun x : Ed 3 => c (‖x‖ ^ 2) := hc.continuous.comp (by fun_prop)
  have hcont' : Continuous fun x : Ed 3 => deriv c (‖x‖ ^ 2) := hdc.comp (by fun_prop)
  have hR : ∀ S : MvPolynomial (Fin 3) ℝ, Continuous (evalE S) := continuous_evalE
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Ed 3))) (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
    (f := fun x => c (‖x‖ ^ 2)) (f' := fun x => deriv c (‖x‖ ^ 2) * (2 * inner ℝ x v))
    (g := evalE R) (g' := fun x => ∑ j, v j * evalE (pderiv j R) x)
    ?_ ?_ ?_ (fun x _ => hasLineDerivAt_radial hcd x v)
    (fun x _ => hasDerivAt_evalE_line R x v)
  · have hv : ∀ x : Ed 3, (∑ j, v j * evalE (pderiv j R) x) = evalE (pderiv i R) x := by
      intro x; simp [v, PiLp.single_apply]
    have hi : ∀ x : Ed 3, inner ℝ x v = x i := by
      intro x; simp [v, EuclideanSpace.inner_single_right]
    simp only [ContinuousLinearMap.mul_apply', hv, hi] at key
    rw [key]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    simp only [ContinuousLinearMap.mul_apply']
    exact (hψ'.mul_right).mul_right
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    simp only [ContinuousLinearMap.mul_apply']
    exact hψ.mul_right
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    simp only [ContinuousLinearMap.mul_apply']
    exact hψ.mul_right

lemma integrable_radial_mul {c : ℝ → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c)
    {g : Ed 3 → ℝ} (hg : Continuous g) : Integrable fun x : Ed 3 => c (‖x‖ ^ 2) * g x :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_radial hcs).mul_right

/-- **Divergence identity.** For `c ∈ C¹_c(ℝ)` and polynomials `Rᵢ`,
`∫ c(|x|²) Σᵢ ∂ᵢRᵢ + 2 c'(|x|²) Σᵢ xᵢ Rᵢ = 0`, written as an equality. -/
lemma integral_radial_mul_sum_pderiv {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (hcs : HasCompactSupport c) (R : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    ∫ x : Ed 3, c (‖x‖ ^ 2) * evalE (∑ i, pderiv i (R i)) x =
      -(2 * ∫ x : Ed 3, deriv c (‖x‖ ^ 2) * evalE (∑ i, X i * R i) x) := by
  have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  simp only [evalE_sum, Finset.mul_sum, evalE_mul, evalE_X]
  have e1 : ∫ x : Ed 3, ∑ i, c (‖x‖ ^ 2) * evalE (pderiv i (R i)) x =
      ∑ i, ∫ x : Ed 3, c (‖x‖ ^ 2) * evalE (pderiv i (R i)) x :=
    integral_finsetSum _ fun i _ => integrable_radial_mul hc.continuous hcs (continuous_evalE _)
  have e2 : ∫ x : Ed 3, ∑ i, deriv c (‖x‖ ^ 2) * (x i * evalE (R i) x) =
      ∑ i, ∫ x : Ed 3, deriv c (‖x‖ ^ 2) * (x i * evalE (R i) x) :=
    integral_finsetSum _ fun i _ => integrable_radial_mul hdc hcs.deriv
      (g := fun x : Ed 3 => x i * evalE (R i) x)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (continuous_evalE _))
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_radial_mul_pderiv hc hcs, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

/-! ### Polar coordinates for homogeneous integrands -/

lemma finrank_Ed3 : finrank ℝ (Ed 3) = 3 := finrank_euclideanSpace_fin

/-- **Polar coordinates.** For `F` homogeneous of degree `d`,
`∫_{ℝ³} ρ(|x|) F(x) dx = (∫_{S²} F dσ) · ∫_0^∞ r² ρ(r) r^d dr`. -/
lemma integral_radial_mul_homogeneous {d : ℕ} {F : MvPolynomial (Fin 3) ℝ}
    (hF : F.IsHomogeneous d) (ρ : ℝ → ℝ) :
    ∫ x : Ed 3, ρ ‖x‖ * evalE F x =
      (∫ s, evalE F s ∂sphMeas) * ∫ r in Ioi (0 : ℝ), r ^ 2 * (ρ r * r ^ d) := by
  set μ : Measure (Ed 3) := volume
  set g : sphere (0 : Ed 3) 1 × Ioi (0 : ℝ) → ℝ := fun p => evalE F p.1 * (ρ p.2 * p.2.1 ^ d)
  calc ∫ x : Ed 3, ρ ‖x‖ * evalE F x
      = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), ρ ‖x.1‖ * evalE F x.1 ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => ρ ‖x‖ * evalE F x), restrict_compl_singleton]
    _ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), g (homeomorphUnitSphereProd (Ed 3) x)
          ∂(μ.comap (↑)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hx : (x : Ed 3) ≠ 0 := x.2
        have hn : 0 < ‖(x : Ed 3)‖ := norm_pos_iff.mpr hx
        simp only [g, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe,
          evalE_smul_arg hF]
        rw [inv_pow]
        field_simp
    _ = ∫ p, g p ∂(sphMeas.prod (Measure.volumeIoiPow (finrank ℝ (Ed 3) - 1))) :=
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) g
    _ = (∫ s, evalE F s ∂sphMeas) *
          ∫ r : Ioi (0 : ℝ), ρ r * r.1 ^ d ∂(Measure.volumeIoiPow 2) := by
        rw [finrank_Ed3]
        exact integral_prod_mul (fun s : sphere (0 : Ed 3) 1 => evalE F s)
          (fun r : Ioi (0 : ℝ) => ρ r * r.1 ^ d)
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi
            fun a => Real.toNNReal (a ^ 2) • (ρ a * a ^ d),
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-! ### Polynomial identities -/

lemma sum_pderiv_X_mul {d : ℕ} {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous d) :
    ∑ i : Fin 3, pderiv i (X i * F) = ((d + 3 : ℕ) : ℝ) • F := by
  have he := hF.sum_X_mul_pderiv
  simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, Finset.sum_add_distrib, he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, add_nsmul]

lemma sum_pderiv_wronskian {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : ∑ i : Fin 3, pderiv i (pderiv i P) = 0) (hQ : ∑ i : Fin 3, pderiv i (pderiv i Q) = 0) :
    ∑ i : Fin 3, pderiv i (P * pderiv i Q - Q * pderiv i P) = 0 := by
  have : ∀ i : Fin 3, pderiv i (P * pderiv i Q - Q * pderiv i P) =
      P * pderiv i (pderiv i Q) - Q * pderiv i (pderiv i P) := by
    intro i; simp only [map_sub, Derivation.leibniz, smul_eq_mul]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hP, hQ, mul_zero, sub_zero]

lemma sum_X_mul_wronskian {j k : ℕ} {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous j) (hQ : Q.IsHomogeneous k) :
    ∑ i : Fin 3, X i * (P * pderiv i Q - Q * pderiv i P) = ((k : ℝ) - j) • (P * Q) := by
  have hP' := hP.sum_X_mul_pderiv
  have hQ' := hQ.sum_X_mul_pderiv
  have : ∀ i : Fin 3, X i * (P * pderiv i Q - Q * pderiv i P) =
      P * (X i * pderiv i Q) - Q * (X i * pderiv i P) := by intro i; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hP', hQ', nsmul_eq_mul, sub_smul,
    smul_eq_C_mul, map_natCast]
  ring

lemma sum_X_mul_X_mul (F : MvPolynomial (Fin 3) ℝ) (x : Ed 3) :
    evalE (∑ i : Fin 3, X i * (X i * F)) x = ‖x‖ ^ 2 * evalE F x := by
  rw [evalE_sum, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalE_mul, evalE_mul, evalE_X, Real.norm_eq_abs, sq_abs]; ring

/-! ### Orthogonality -/

/-- A fixed bump `a ≥ 0` on `ℝ`, equal to `1` near `5/2` and supported in `(2, 3)`. -/
def radialBump : ContDiffBump (5 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma radialBump_pos {s : ℝ} (hs : s ∈ ball (5 / 2 : ℝ) (1 / 2)) : 0 < radialBump s := by
  have h0 := radialBump.nonneg (x := s)
  have hne : radialBump s ≠ 0 := by
    have : s ∈ Function.support radialBump := by rw [radialBump.support_eq]; exact hs
    exact this
  exact lt_of_le_of_ne h0 (Ne.symm hne)

/-- The radial factor `∫_0^∞ r² a(r²) r^d dr` is positive. -/
lemma radial_factor_pos (d : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ 2 * (radialBump (r ^ 2) * r ^ d) := by
  have hcont : Continuous fun r : ℝ => r ^ 2 * (radialBump (r ^ 2) * r ^ d) := by
    have := radialBump.continuous; fun_prop
  have hint : Integrable fun r : ℝ => r ^ 2 * (radialBump (r ^ 2) * r ^ d) := by
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun r hr => ?_
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hr
    have : radialBump (r ^ 2) = 0 := by
      apply Function.notMem_support.mp
      rw [radialBump.support_eq, mem_ball, Real.dist_eq, not_lt]
      have : (4 : ℝ) < r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
      change (1 / 2 : ℝ) ≤ |r ^ 2 - 5 / 2|
      rw [abs_of_pos (by linarith)]; linarith
    simp [this]
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint.integrableOn]
  · have hsub : Ioo (3 / 2 : ℝ) (8 / 5) ⊆
        Function.support (fun r : ℝ => r ^ 2 * (radialBump (r ^ 2) * r ^ d)) ∩ Ioi 0 := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      refine ⟨?_, hr0⟩
      have hb : 0 < radialBump (r ^ 2) := by
        apply radialBump_pos
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> nlinarith [hr.1, hr.2]
      exact (by positivity : 0 < r ^ 2 * (radialBump (r ^ 2) * r ^ d)).ne'
    exact lt_of_lt_of_le (by simp; norm_num) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have := radialBump.nonneg (x := r ^ 2)
    have hr0 : (0 : ℝ) < r := hr
    positivity

/-- **Orthogonality of spherical harmonics of different degrees.**
For `P ∈ harmonicPoly j`, `Q ∈ harmonicPoly k`, `j ≠ k`: `∫_{S²} P Q dσ = 0`. -/
theorem integral_harmonic_mul_eq_zero {j k : ℕ} (hjk : j ≠ k) {P Q : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicPoly j) (hQ : Q ∈ harmonicPoly k) :
    ∫ s, evalE P s * evalE Q s ∂sphMeas = 0 := by
  obtain ⟨hPh, hPl⟩ := mem_harmonicPoly.mp hP
  obtain ⟨hQh, hQl⟩ := mem_harmonicPoly.mp hQ
  set F := P * Q
  have hF : F.IsHomogeneous (j + k) := hPh.mul hQh
  set a : ℝ → ℝ := fun s => radialBump s
  have ha : ContDiff ℝ 1 a := radialBump.contDiff
  have has : HasCompactSupport a := radialBump.hasCompactSupport
  have hda : Continuous (deriv a) := ha.continuous_deriv le_rfl
  -- `b(s) = s a(s)`
  set b : ℝ → ℝ := fun s => s * a s
  have hb : ContDiff ℝ 1 b := contDiff_id.mul ha
  have hbs : HasCompactSupport b := has.mul_left
  have hdb : ∀ s, deriv b s = a s + s * deriv a s := by
    intro s
    have := (hasDerivAt_id' s).mul ((ha.differentiable one_ne_zero) s).hasDerivAt
    rw [show b = (fun x => x) * a from rfl, this.deriv]; ring
  set A := ∫ x : Ed 3, a (‖x‖ ^ 2) * evalE F x
  set B := ∫ x : Ed 3, deriv a (‖x‖ ^ 2) * (‖x‖ ^ 2 * evalE F x)
  have hFc := continuous_evalE F
  have hnc : Continuous fun x : Ed 3 => ‖x‖ ^ 2 := by fun_prop
  -- first identity: `(k - j) (A + B) = 0`
  have h1 := integral_radial_mul_sum_pderiv hb hbs (fun i => P * pderiv i Q - Q * pderiv i P)
  rw [sum_pderiv_wronskian hPl hQl, sum_X_mul_wronskian hPh hQh] at h1
  have hz : ∀ x : Ed 3, evalE 0 x = 0 := fun x => by simp [evalE]
  simp only [evalE_smul, hz, mul_zero, integral_zero] at h1
  have h1' : ((k : ℝ) - j) * (A + B) = 0 := by
    have hAB : ∫ x : Ed 3, deriv b (‖x‖ ^ 2) * (((k : ℝ) - j) * evalE F x) =
        ((k : ℝ) - j) * (A + B) := by
      have hsum : A + B = ∫ x : Ed 3, (a (‖x‖ ^ 2) * evalE F x +
          deriv a (‖x‖ ^ 2) * (‖x‖ ^ 2 * evalE F x)) :=
        (integral_add (integrable_radial_mul ha.continuous has hFc)
          (integrable_radial_mul hda has.deriv (g := fun x => ‖x‖ ^ 2 * evalE F x)
            (hnc.mul hFc))).symm
      rw [hsum, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hdb]; ring
    have : (0 : ℝ) = -(2 * (((k : ℝ) - j) * (A + B))) := by
      rw [← hAB]; exact h1
    linarith
  have hAB0 : A + B = 0 := by
    rcases mul_eq_zero.mp h1' with h | h
    · exact absurd (by exact_mod_cast (sub_eq_zero.mp h).symm) hjk
    · exact h
  -- second identity: `(d + 3) A = -2 B`
  have h2 := integral_radial_mul_sum_pderiv ha has (fun i => X i * F)
  rw [sum_pderiv_X_mul hF] at h2
  simp only [evalE_smul, sum_X_mul_X_mul] at h2
  have h2' : (((j + k + 3 : ℕ) : ℝ)) * A = -(2 * B) := by
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  have hA : A = 0 := by
    have : (((j + k + 1 : ℕ) : ℝ)) * A = 0 := by push_cast at h2' ⊢; linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  -- polar coordinates
  have hpolar : A = _ := integral_radial_mul_homogeneous hF (fun r => a (r ^ 2))
  rw [hA] at hpolar
  have hpos := radial_factor_pos (j + k)
  have : ∫ s, evalE F s ∂sphMeas = 0 :=
    (mul_eq_zero.mp hpolar.symm).resolve_right hpos.ne'
  simpa [F, evalE_mul] using this

/-- `harmL2 j ⟂ harmL2 k` for `j ≠ k`. -/
theorem harmL2_orthogonal {j k : ℕ} (hjk : j ≠ k) : harmL2 j ⟂ harmL2 k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro f hf g hg
  obtain ⟨⟨P, hP⟩, rfl⟩ := hf
  obtain ⟨⟨Q, hQ⟩, rfl⟩ := hg
  simp only [LinearMap.domRestrict_apply]
  rw [inner_polyL2]
  exact integral_harmonic_mul_eq_zero hjk hP hQ

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
