/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovHomogeneous3D
public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

/-!
# The degree-one mode as a potential, and the lower bound (AH104, rung 1)

For the solution `w = homExt ψ g` of the transport problem, the degree-1 fibre mode is
`w₁ = homExt ψ (−e^{-μ} Σ W_k ξ_k)` for one covector field `W` on `ℝ³`, and
`X w₁ = −ψ(r) r e^{-2μ} (dˢW)(ξ/r, ξ/r)`. So `F + X w₁` is the quadratic form of `f − dˢW`, and its
cone norm bounds `∫_Ω e^{-μ} |f − dˢW|²` from below.

## Main results
* `geoX_covecFn`: `X(−e^{-μ} Σ W_k ξ_k) = −e^{-2μ} (dˢW)(ξ, ξ)`.
* `fibreProj_one_homExt`: the degree-1 mode of `homExt ψ g`.
* `exists_quadForm_lower_bound`: `c |B|² ≤ ∫_{S²} B(s, s)²` for symmetric `B`.
* `exists_wNormSq_lower_bound`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv conformalChristoffel
  sum_conformalChristoffel eval_of_totalDegree_le_one add_transpose_eq_zero_of_sphere)

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-- `B(ξ, ξ)`. -/
def quadForm (B : Fin 3 → Fin 3 → ℝ) (ξ : E3) : ℝ := ∑ i, ∑ j, B i j * ξ i * ξ j

/-- `(x, ξ) ↦ −e^{-μ(x)} Σ W_k(x) ξ_k`: minus the covector `W` on the unit vector `e^{-μ} ξ/|ξ|`. -/
def covecFn (μ : E3 → ℝ) (W : Fin 3 → E3 → ℝ) (q : P3) : ℝ :=
  -(Real.exp (-μ q.1) * ∑ k, W k q.1 * q.2 k)

lemma hasFDerivAt_covecFn {μ : E3 → ℝ} (hμ : Differentiable ℝ μ) {W : Fin 3 → E3 → ℝ}
    (hW : ∀ k, Differentiable ℝ (W k)) (q : P3) (U V : E3) :
    fderiv ℝ (covecFn μ W) q (U, V) = Real.exp (-μ q.1) *
      (fderiv ℝ μ q.1 U * ∑ k, W k q.1 * q.2 k -
        ∑ k, (fderiv ℝ (W k) q.1 U * q.2 k + W k q.1 * V k)) := by
  have h1 : HasFDerivAt (fun p : P3 => Real.exp (-μ p.1)) (Real.exp (-μ q.1) •
      (-(fderiv ℝ μ q.1).comp (ContinuousLinearMap.fst ℝ E3 E3))) q :=
    (((hμ q.1).hasFDerivAt.comp q hasFDerivAt_fst).neg).exp
  have h2 : ∀ k, HasFDerivAt (fun p : P3 => W k p.1 * p.2 k)
      (W k q.1 • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ E3 E3)) +
        q.2 k • (fderiv ℝ (W k) q.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) q := fun k =>
    ((hW k q.1).hasFDerivAt.comp q hasFDerivAt_fst).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt)
  have h3 := (h1.mul (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h2 k)).neg
  have h4 : HasFDerivAt (covecFn μ W) _ q := h3
  rw [h4.fderiv]
  simp [Fin.sum_univ_three]
  ring

/-- `X(−e^{-μ} Σ W_k ξ_k) = −e^{-2μ} (dˢW)(ξ, ξ)`. -/
lemma geoX_covecFn {μ : E3 → ℝ} (hμ : Differentiable ℝ μ) {W : Fin 3 → E3 → ℝ}
    (hW : ∀ k, Differentiable ℝ (W k)) (q : P3) :
    geoX μ (covecFn μ W) q =
      -(Real.exp (-μ q.1) ^ 2 * quadForm (fun i j => symDeriv μ W i j q.1) q.2) := by
  simp only [geoX, sprayZ, dd, ex, eξ, hasFDerivAt_covecFn hμ hW, quadForm, symDeriv,
    sum_conformalChristoffel, dotμ, nsq]
  simp only [Fin.sum_univ_three, map_zero, PiLp.single_apply, PiLp.zero_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, dμ]
  ring

lemma contDiff_covecFn {n : ℕ∞} {μ : E3 → ℝ} (hμ : ContDiff ℝ n μ) {W : Fin 3 → E3 → ℝ}
    (hW : ∀ k, ContDiff ℝ n (W k)) : ContDiff ℝ n (covecFn μ W) :=
  (((hμ.comp contDiff_fst).neg.exp).mul (ContDiff.sum fun k _ => ((hW k).comp contDiff_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd))).neg

/-- The covector field of the degree-1 mode of `w`: `W_k(x) = −e^{μ(x)} w₁(x, e_k)`. -/
def modeCovector (μ : E3 → ℝ) (w : P3 → ℝ) (k : Fin 3) (x : E3) : ℝ :=
  -(Real.exp (μ x) * fibreProj 1 w (x, EuclideanSpace.single k 1))

lemma contDiff_modeCovector {n : ℕ∞} {μ : E3 → ℝ} (hμ : ContDiff ℝ n μ) {w : P3 → ℝ}
    (hw : ContDiff ℝ n (fibreProj 1 w)) (k : Fin 3) : ContDiff ℝ n (modeCovector μ w k) :=
  (hμ.exp.mul (hw.comp (contDiff_id.prodMk contDiff_const))).neg

lemma evalE_linear {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous 1) (ζ : E3) :
    evalE P ζ = ∑ k, evalE P (EuclideanSpace.single k 1) * ζ k := by
  have h0 : P.coeff 0 = 0 := by
    by_contra h
    have := hP h
    simp at this
  have h := eval_of_totalDegree_le_one hP.totalDegree_le
  simp only [evalE, h, h0, zero_add]
  simp [Fin.sum_univ_three, PiLp.single_apply]

/-- The degree-1 fibre mode of a homogeneous extension. -/
lemma fibreProj_one_homExt (μ : E3 → ℝ) {ψ : ℝ → ℝ} (h1 : ψ 1 = 1) (h0 : ψ 0 = 0) (g : P3 → ℝ) :
    fibreProj 1 (homExt ψ g) = homExt ψ (covecFn μ (modeCovector μ (homExt ψ g))) := by
  have key : ∀ (x ξ : E3), ξ ≠ 0 → fibreProj 1 (homExt ψ g) (x, ξ) =
      ψ ‖ξ‖ * evalE (sphProjPoly 1 fun η => g (x, η)) (‖ξ‖⁻¹ • ξ) := by
    intro x ξ hξ
    have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [fibreProj_of_ne (by exact hξ), sphProj]
    have : sphProjPoly 1 (fun η => homExt ψ g ((x, ξ).1, ‖(x, ξ).2‖ • η)) =
        ψ ‖ξ‖ • sphProjPoly 1 fun η => g (x, η) := by
      rw [← sphProjPoly_smul]
      refine sphProjPoly_congr 1 fun s hs => ?_
      have hn : ‖s‖ = 1 := by simpa using hs
      simp only [homExt, dirMap_smul_sphere x hr ⟨s, hs⟩, Pi.smul_apply, smul_eq_mul]
      rw [norm_smul, hn, norm_norm, mul_one]
    rw [this]; simp [evalE]
  funext q
  obtain ⟨x, ξ⟩ := q
  by_cases hξ : ξ = 0
  · subst hξ; simp [fibreProj, homExt, h0]
  rw [key x ξ hξ, evalE_linear (sphProjPoly_isHomogeneous 1 _)]
  have he : ∀ k : Fin 3, fibreProj 1 (homExt ψ g) (x, EuclideanSpace.single k 1) =
      evalE (sphProjPoly 1 fun η => g (x, η)) (EuclideanSpace.single k 1) := by
    intro k
    rw [key x _ (by simp)]; simp [h1]
  simp only [homExt, covecFn, modeCovector, dirMap]
  simp only [he]
  congr 1
  rw [Real.exp_neg, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (Real.exp_pos (μ x)).ne'
  field_simp

/-! ### Positivity of the sphere average of a quadratic form -/

lemma continuous_quadForm_uncurry :
    Continuous fun p : (Fin 3 → Fin 3 → ℝ) × E3 => quadForm p.1 p.2 := by
  unfold quadForm; fun_prop

lemma continuous_sphere_quadForm_sq :
    Continuous fun B : Fin 3 → Fin 3 → ℝ => ∫ s, quadForm B (s : E3) ^ 2 ∂sphMeas := by
  have h : Continuous fun p : (Fin 3 → Fin 3 → ℝ) × sphere (0 : E3) 1 =>
      quadForm p.1 (p.2 : E3) ^ 2 :=
    (continuous_quadForm_uncurry.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).pow 2
  have := continuous_parametric_integral_of_continuous (μ := sphMeas)
    (f := fun (B : Fin 3 → Fin 3 → ℝ) (s : sphere (0 : E3) 1) => quadForm B (s : E3) ^ 2) h
    isCompact_univ
  simpa using this

/-- `c |B|² ≤ ∫_{S²} B(s, s)²` for symmetric `B`. -/
theorem exists_quadForm_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Fin 3 → Fin 3 → ℝ, (∀ i j, B i j = B j i) →
      c * ∑ i, ∑ j, B i j ^ 2 ≤ ∫ s, quadForm B (s : E3) ^ 2 ∂sphMeas := by
  set N : (Fin 3 → Fin 3 → ℝ) → ℝ := fun B => ∑ i, ∑ j, B i j ^ 2 with hN
  set Q : (Fin 3 → Fin 3 → ℝ) → ℝ := fun B => ∫ s, quadForm B (s : E3) ^ 2 ∂sphMeas with hQ
  have hNc : Continuous N := by simp only [hN]; fun_prop
  set K : Set (Fin 3 → Fin 3 → ℝ) := {B | (∀ i j, B i j = B j i) ∧ N B = 1} with hK
  have hKcl : IsClosed K := by
    have h1 : IsClosed {B : Fin 3 → Fin 3 → ℝ | ∀ i j, B i j = B j i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (by fun_prop)
    exact h1.inter (isClosed_eq hNc continuous_const)
  have hKb : K ⊆ closedBall 0 1 := by
    intro B hB
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hB.2]
    calc B i j ^ 2 ≤ ∑ j, B i j ^ 2 :=
          Finset.single_le_sum (f := fun j => B i j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, B i j ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hKc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hKcl hKb
  have hKn : K.Nonempty := by
    refine ⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, fun i j => by simp [and_comm], ?_⟩
    simp [hN, Fin.sum_univ_three]
  obtain ⟨B0, hB0, hmin⟩ := hKc.exists_isMinOn hKn continuous_sphere_quadForm_sq.continuousOn
  have hQ0 : ∀ B, 0 ≤ Q B := fun B => integral_nonneg fun _ => sq_nonneg _
  have hpos : 0 < Q B0 := by
    refine lt_of_le_of_ne (hQ0 _) fun h0 => ?_
    have hc : Continuous fun s : sphere (0 : E3) 1 => quadForm B0 (s : E3) ^ 2 :=
      (continuous_quadForm_uncurry.comp (continuous_const.prodMk continuous_subtype_val)).pow 2
    have hz := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg _)
      (integrable_sphere (g := fun ξ => quadForm B0 ξ ^ 2)
        ((continuous_quadForm_uncurry.comp (continuous_const.prodMk continuous_id)).pow 2))).1
          h0.symm
    have hz' := (hc.ae_eq_iff_eq (μ := sphMeas) continuous_const).1 hz
    have hB : ∀ i k, B0 i k + B0 k i = 0 := by
      refine add_transpose_eq_zero_of_sphere one_pos fun ξ hξ => ?_
      have hn : ‖ξ‖ = 1 := by
        rw [nsq_eq_norm_sq] at hξ
        nlinarith [norm_nonneg ξ]
      have h2 : quadForm B0 ξ ^ 2 = 0 := congrFun hz' ⟨ξ, by simpa using hn⟩
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    have hB' : ∀ i k, B0 i k = 0 := fun i k => by
      have := hB i k; rw [hB0.1 k i] at this; linarith
    have := hB0.2
    simp [hN, hB'] at this
  refine ⟨Q B0, hpos, fun B hB => ?_⟩
  have hNn : 0 ≤ N B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hNn.eq_or_lt with h0 | h0
  · change Q B0 * N B ≤ Q B
    rw [← h0, mul_zero]; exact hQ0 B
  set t := (√(N B))⁻¹ with ht
  have ht2 : t ^ 2 * N B = 1 := by
    rw [ht, inv_pow, Real.sq_sqrt hNn, inv_mul_cancel₀ h0.ne']
  have hmem : (fun i j => t * B i j) ∈ K := by
    refine ⟨fun i j => by simp only [hB i j], ?_⟩
    rw [← ht2]; simp only [hN, mul_pow, Finset.mul_sum]
  have hle : Q B0 ≤ Q fun i j => t * B i j := hmin hmem
  have hsc : (Q fun i j => t * B i j) = t ^ 2 * Q B := by
    simp only [hQ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [quadForm, Fin.sum_univ_three]; ring
  rw [hsc] at hle
  change Q B0 * N B ≤ Q B
  calc Q B0 * N B ≤ t ^ 2 * Q B * N B := mul_le_mul_of_nonneg_right hle hNn
    _ = (t ^ 2 * N B) * Q B := by ring
    _ = Q B := by rw [ht2, one_mul]

/-- **Lower bound.** If over `Ω` a function `H` equals `ψ(r) r e^{-2μ} B_x(ξ/r, ξ/r)` with `B`
symmetric and continuous in `x`, its cone norm bounds `∫_Ω e^{-μ} |B|²`. -/
theorem exists_wNormSq_lower_bound {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) (hψb : ∀ r, b < r → ψ r = 0) (h1 : ψ 1 = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ : E3 → ℝ), Continuous μ → ∀ (Ω : Set E3), IsOpen Ω → ∀ R : ℝ,
      Ω ⊆ closedBall 0 R → ∀ B : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, Continuous (B i j)) →
      (∀ i j x, B i j x = B j i x) → ∀ H : P3 → ℝ,
      (∀ q ∈ Ω ×ˢ (univ : Set E3), H q = homExt (fun r => ψ r * r)
        (fun p => Real.exp (-μ p.1) ^ 2 * quadForm (fun i j => B i j p.1) p.2) q) →
      c * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, B i j x ^ 2 ≤ wNormSq μ Ω H := by
  obtain ⟨c0, hc0, hq⟩ := exists_quadForm_lower_bound
  set η : ℝ → ℝ := fun r => r ^ 2 * (ψ r * r) ^ 2 with hη
  have hηc : Continuous η := (continuous_pow 2).mul ((hψ.mul continuous_id).pow 2)
  have z0 : ∀ r < a, η r = 0 := fun r hr => by simp [hη, hψ0 r hr]
  have zb : ∀ r, b < r → η r = 0 := fun r hr => by simp [hη, hψb r hr]
  set c1 := ∫ r in Ioi (0 : ℝ), r ^ 2 * η r with hc1
  have hpos : 0 < c1 := by
    have e : c1 = ∫ r, r ^ 2 * η r := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
      rw [z0 r (lt_of_le_of_lt (by simpa using hr) ha), mul_zero]
    rw [e]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 1) ((continuous_pow 2).mul hηc) ?_ (fun r => by simp only [hη]; positivity)
      (by simp [hη, h1])
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun r hr => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · simp [z0 r h]
    · simp [zb r h]
  refine ⟨c1 * c0, mul_pos hpos hc0, fun μ hμ Ω hΩ R hΩR B hB hBs H hH => ?_⟩
  have hBc : Continuous fun x : E3 => fun i j => B i j x :=
    continuous_pi fun i => continuous_pi fun j => hB i j
  have hg : Continuous fun p : P3 =>
      Real.exp (-μ p.1) * quadForm (fun i j => B i j p.1) p.2 ^ 2 :=
    (Real.continuous_exp.comp (hμ.comp continuous_fst).neg).mul
      ((continuous_quadForm_uncurry.comp ((hBc.comp continuous_fst).prodMk continuous_snd)).pow 2)
  have e : wNormSq μ Ω H = ∫ q in Ω ×ˢ univ, homExt η (fun p : P3 =>
      Real.exp (-μ p.1) * quadForm (fun i j => B i j p.1) p.2 ^ 2) q := by
    refine setIntegral_congr_fun (hΩ.measurableSet.prod MeasurableSet.univ) fun q hq' => ?_
    simp only [hH q hq', homExt, hη, nsq_eq_norm_sq, dirMap]
    have : Real.exp (3 * μ q.1) * Real.exp (-μ q.1) ^ 4 = Real.exp (-μ q.1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    linear_combination (‖q.2‖ ^ 2 * (ψ ‖q.2‖ * ‖q.2‖) ^ 2 *
      quadForm (fun i j => B i j q.1) (‖q.2‖⁻¹ • q.2) ^ 2) * this
  rw [e, setIntegral_homExt hηc ha z0 zb hg hΩ.measurableSet hΩR, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  simp only [integral_const_mul]
  rw [← integral_const_mul]
  have hSc : Continuous fun x : E3 =>
      Real.exp (-μ x) * ∫ s, quadForm (fun i j => B i j x) (s : E3) ^ 2 ∂sphMeas :=
    (Real.continuous_exp.comp hμ.neg).mul (continuous_sphere_quadForm_sq.comp hBc)
  have hBn : Continuous fun x : E3 => c0 * (Real.exp (-μ x) * ∑ i, ∑ j, B i j x ^ 2) :=
    continuous_const.mul ((Real.continuous_exp.comp hμ.neg).mul
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hB i j).pow 2))
  have hio : ∀ {f : E3 → ℝ}, Continuous f → IntegrableOn f Ω := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) R)).mono_set hΩR
  refine integral_mono (hio hBn) (hio hSc) fun x => ?_
  have := mul_le_mul_of_nonneg_left (hq (fun i j => B i j x) fun i j => hBs i j x)
    (Real.exp_pos (-μ x)).le
  simp only
  linarith

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
