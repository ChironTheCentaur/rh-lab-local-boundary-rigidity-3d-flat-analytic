/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsComplete3D

/-!
# The eigenvalue relation for spherical harmonics (AH84 rung 5, piece H1, for E0)

For `H ∈ harmonicPoly k`:
* `integral_gradSq_harmonic`: `∫_{S²} |∇H|² dσ = k (2k + 1) ∫_{S²} H² dσ` (full Euclidean
  gradient of the homogeneous extension);
* `sum_mul_evalE_pderiv`: Euler on the sphere, `Σᵢ xᵢ ∂ᵢH(x) = k H(x)`, so the tangential gradient
  `∇_S H = ∇H − (x·∇H) x` has `|∇_S H|² = |∇H|² − k² H²` on `S²`;
* `integral_sphGradSq_harmonic`: `∫_{S²} (|∇H|² − (k H)²) dσ = k (k + 1) ∫_{S²} H² dσ`, i.e.
  `‖∇_S H‖² = k(k+1) ‖H‖²`, the eigenvalue of `−Δ_{S²}` on degree `k`.

Route: the divergence identity `integral_radial_mul_sum_pderiv` for `Rᵢ = H ∂ᵢH`
(`Σ ∂ᵢRᵢ = |∇H|²`, `Σ xᵢRᵢ = k H²`), polar coordinates, and the radial relation
`(2m + 3) ∫ r² a(r²) r^{2m} = −2 ∫ r² a'(r²) r^{2m+2}` (from `Σ ∂ᵢ(xᵢ |x|^{2m})`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module

/-- `|∇P|² = Σᵢ (∂ᵢP)²` as a polynomial. -/
def gradSqPoly (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, pderiv i P ^ 2

lemma evalE_gradSqPoly (P : MvPolynomial (Fin 3) ℝ) (x : Ed 3) :
    evalE (gradSqPoly P) x = ∑ i : Fin 3, evalE (pderiv i P) x ^ 2 := by
  simp [gradSqPoly, evalE, map_sum]

/-- **Euler on the sphere.** `Σᵢ xᵢ ∂ᵢH(x) = k H(x)` for `H` homogeneous of degree `k`. -/
lemma sum_mul_evalE_pderiv {k : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous k)
    (x : Ed 3) : ∑ i : Fin 3, x i * evalE (pderiv i H) x = k * evalE H x := by
  have he := congrArg (fun P => evalE P x) hH.sum_X_mul_pderiv
  simp only [evalE_sum, evalE_mul, evalE_X] at he
  rw [he, evalE_natCast_smul]

lemma sphMeas_real_univ_pos : 0 < sphMeas.real univ := by
  have hne : sphMeas ≠ 0 := by
    unfold sphMeas; exact Measure.toSphere_ne_zero _
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hne) (measure_ne_top _ _)

lemma integral_nsqPoly_pow (j : ℕ) :
    ∫ s, evalE (nsqPoly ^ j) s ∂sphMeas = sphMeas.real univ := by
  have : ∀ s : sphere (0 : Ed 3) 1, evalE (nsqPoly ^ j) s = 1 := by
    intro s
    have hp : evalE (nsqPoly ^ j) s = evalE nsqPoly s ^ j := by simp [evalE]
    rw [hp, evalE_nsqPoly, norm_eq_of_mem_sphere]; simp
  simp [this]

/-- **Radial relation.** `(2m + 3) ∫ r² a(r²) r^{2m} = −2 ∫ r² a'(r²) r^{2m+2}` for the bump. -/
lemma radial_relation (m : ℕ) :
    ((2 * m + 3 : ℕ) : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 2 * (radialBump (r ^ 2) * r ^ (2 * m)) =
      -(2 * ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv (fun s => radialBump s) (r ^ 2) *
        r ^ (2 * m + 2))) := by
  set a : ℝ → ℝ := fun s => radialBump s
  have ha : ContDiff ℝ 1 a := radialBump.contDiff
  have has : HasCompactSupport a := radialBump.hasCompactSupport
  set F := nsqPoly ^ m
  have hF : F.IsHomogeneous (2 * m) := by
    simpa [mul_comm] using nsqPoly_isHomogeneous.pow m
  have hF2 : (nsqPoly ^ (m + 1)).IsHomogeneous (2 * m + 2) := by
    have := nsqPoly_isHomogeneous.pow (m + 1); convert this using 1
  have h2 := integral_radial_mul_sum_pderiv ha has (fun i => X i * F)
  rw [sum_pderiv_X_mul hF] at h2
  simp only [evalE_smul, sum_X_mul_X_mul] at h2
  -- polar coordinates on both sides
  have hL : ∫ x : Ed 3, a (‖x‖ ^ 2) * evalE F x =
      sphMeas.real univ * ∫ r in Ioi (0 : ℝ), r ^ 2 * (a (r ^ 2) * r ^ (2 * m)) := by
    rw [← integral_nsqPoly_pow m]
    exact integral_radial_mul_homogeneous hF (fun r => a (r ^ 2))
  have hR : ∫ x : Ed 3, deriv a (‖x‖ ^ 2) * (‖x‖ ^ 2 * evalE F x) =
      sphMeas.real univ * ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv a (r ^ 2) * r ^ (2 * m + 2)) := by
    rw [← integral_nsqPoly_pow (m + 1)]
    have := integral_radial_mul_homogeneous hF2 (fun r => deriv a (r ^ 2))
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, pow_succ, evalE_mul, evalE_nsqPoly]; ring
  have hmain : ((2 * m + 3 : ℕ) : ℝ) * (sphMeas.real univ *
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (a (r ^ 2) * r ^ (2 * m))) =
      -(2 * (sphMeas.real univ *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv a (r ^ 2) * r ^ (2 * m + 2)))) := by
    rw [← hL, ← hR, ← h2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    push_cast; ring
  have hc := sphMeas_real_univ_pos
  have : sphMeas.real univ * (((2 * m + 3 : ℕ) : ℝ) *
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (a (r ^ 2) * r ^ (2 * m))) =
      sphMeas.real univ * -(2 * ∫ r in Ioi (0 : ℝ),
        r ^ 2 * (deriv a (r ^ 2) * r ^ (2 * m + 2))) := by
    linear_combination hmain
  exact mul_left_cancel₀ hc.ne' this

/-- **Gradient identity.** For `H ∈ harmonicPoly k`, `∫_{S²} |∇H|² = k (2k + 1) ∫_{S²} H²`. -/
theorem integral_gradSq_harmonic {k : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H ∈ harmonicPoly k) :
    ∫ s, evalE (gradSqPoly H) s ∂sphMeas =
      ((k : ℝ) * (2 * k + 1)) * ∫ s, evalE H s ^ 2 ∂sphMeas := by
  obtain ⟨hHh, hHl⟩ := mem_harmonicPoly.mp hH
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ i, pderiv i H = 0 := pderiv_eq_zero_of_isHomogeneous_zero hHh
    simp [gradSqPoly, h0, evalE]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set a : ℝ → ℝ := fun s => radialBump s
  have ha : ContDiff ℝ 1 a := radialBump.contDiff
  have has : HasCompactSupport a := radialBump.hasCompactSupport
  have hG : (gradSqPoly H).IsHomogeneous (2 * m) := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have := (hHh.pderiv (i := i)).pow 2
    simpa [mul_comm] using this
  have hH2 : (H * H).IsHomogeneous (2 * m + 2) := by
    have := hHh.mul hHh; convert this using 1; ring
  -- divergence identity for `Rᵢ = H ∂ᵢH`
  have h1 := integral_radial_mul_sum_pderiv ha has (fun i => H * pderiv i H)
  have hdiv : ∑ i : Fin 3, pderiv i (H * pderiv i H) = gradSqPoly H := by
    have : ∀ i : Fin 3, pderiv i (H * pderiv i H) =
        pderiv i H ^ 2 + H * pderiv i (pderiv i H) := by
      intro i; simp only [Derivation.leibniz, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hHl, mul_zero, add_zero,
      gradSqPoly]
  have hx : ∀ x : Ed 3, evalE (∑ i : Fin 3, X i * (H * pderiv i H)) x =
      ((m + 1 : ℕ) : ℝ) * evalE (H * H) x := by
    intro x
    have he := sum_mul_evalE_pderiv hHh x
    simp only [evalE_sum, evalE_mul, evalE_X]
    rw [show ∑ i : Fin 3, x i * (evalE H x * evalE (pderiv i H) x) =
      evalE H x * ∑ i : Fin 3, x i * evalE (pderiv i H) x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, he]
    ring
  rw [hdiv] at h1
  simp only [hx] at h1
  -- polar coordinates
  have hL : ∫ x : Ed 3, a (‖x‖ ^ 2) * evalE (gradSqPoly H) x =
      (∫ s, evalE (gradSqPoly H) s ∂sphMeas) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * (a (r ^ 2) * r ^ (2 * m)) :=
    integral_radial_mul_homogeneous hG (fun r => a (r ^ 2))
  have hR : ∫ x : Ed 3, deriv a (‖x‖ ^ 2) * evalE (H * H) x =
      (∫ s, evalE (H * H) s ∂sphMeas) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv a (r ^ 2) * r ^ (2 * m + 2)) :=
    integral_radial_mul_homogeneous hH2 (fun r => deriv a (r ^ 2))
  have hR' : ∫ x : Ed 3, deriv a (‖x‖ ^ 2) * (((m + 1 : ℕ) : ℝ) * evalE (H * H) x) =
      ((m + 1 : ℕ) : ℝ) * ∫ x : Ed 3, deriv a (‖x‖ ^ 2) * evalE (H * H) x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [hL, hR', hR] at h1
  have hrel := radial_relation m
  have hpos := radial_factor_pos (2 * m)
  set I := ∫ r in Ioi (0 : ℝ), r ^ 2 * (a (r ^ 2) * r ^ (2 * m))
  set J := ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv a (r ^ 2) * r ^ (2 * m + 2))
  have hHH : ∫ s, evalE (H * H) s ∂sphMeas = ∫ s, evalE H s ^ 2 ∂sphMeas := by
    simp only [evalE_mul, sq]
  rw [hHH] at h1
  have key : (∫ s, evalE (gradSqPoly H) s ∂sphMeas) * I =
      (((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1) * ∫ s, evalE H s ^ 2 ∂sphMeas) * I := by
    push_cast at hrel h1 ⊢
    linear_combination h1 - (m + 1) * (∫ s, evalE H s ^ 2 ∂sphMeas) * hrel
  exact mul_right_cancel₀ hpos.ne' key

/-- **Eigenvalue relation.** For `H ∈ harmonicPoly k`, the tangential gradient satisfies
`∫_{S²} |∇_S H|² = ∫_{S²} (|∇H|² − (k H)²) = k (k + 1) ∫_{S²} H²`. -/
theorem integral_sphGradSq_harmonic {k : ℕ} {H : MvPolynomial (Fin 3) ℝ}
    (hH : H ∈ harmonicPoly k) :
    ∫ s, (evalE (gradSqPoly H) s - ((k : ℝ) * evalE H s) ^ 2) ∂sphMeas =
      ((k : ℝ) * (k + 1)) * ∫ s, evalE H s ^ 2 ∂sphMeas := by
  have hc : ∀ P : MvPolynomial (Fin 3) ℝ,
      Integrable (fun s : sphere (0 : Ed 3) 1 => evalE P s) sphMeas := fun P =>
    (ContinuousMap.memLp (μ := sphMeas) (p := 1) ℝ (restrictC P)).integrable le_rfl
  have hsq : Integrable (fun s : sphere (0 : Ed 3) 1 => ((k : ℝ) * evalE H s) ^ 2) sphMeas := by
    have := (hc (C ((k : ℝ) ^ 2) * H * H))
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    simp [evalE]; ring
  rw [integral_sub (hc _) hsq, integral_gradSq_harmonic hH]
  have : ∫ s, ((k : ℝ) * evalE H s) ^ 2 ∂sphMeas = (k : ℝ) ^ 2 * ∫ s, evalE H s ^ 2 ∂sphMeas := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
      simp only; ring)
  rw [this]; ring

/-- Pointwise on `S²`: `|∇H|² − (x·∇H)² = |∇H|² − (kH)²`. -/
lemma sphGradSq_eq {k : ℕ} {H : MvPolynomial (Fin 3) ℝ} (hH : H.IsHomogeneous k) (x : Ed 3) :
    evalE (gradSqPoly H) x - (∑ i : Fin 3, x i * evalE (pderiv i H) x) ^ 2 =
      evalE (gradSqPoly H) x - ((k : ℝ) * evalE H x) ^ 2 := by
  rw [sum_mul_evalE_pderiv hH]

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
