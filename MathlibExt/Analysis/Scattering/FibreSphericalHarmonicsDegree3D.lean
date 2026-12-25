/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsComplete3D

/-!
# `fibreProj` detects fibre degree (AH84 rung 5, piece H2)

`modeDegree_fibreProj : ModeDegree fibreProj Ω`: a continuous `g` agrees on every fibre sphere
over `Ω` with a polynomial of total degree `≤ m` iff all its fibre modes of degree `> m` vanish
on `Ω × ℝ³`.

* `scalePoly c P`: the polynomial `ξ ↦ P (c • ξ)` (componentwise `C (c ^ d)` times the degree-`d`
  part), of total degree `≤ totalDegree P`.
* (→) on the sphere of radius `ρ`, `η ↦ g (x, ρ η)` is `scalePoly ρ P`, so
  `sphProjPoly_eq_zero_of_totalDegree_lt` kills its components of degree `> m`.
* (←) for `r = ρ² > 0` the vanishing modes give `sphProjPoly k h = 0` for `k > m`, so
  `toL2_eq_sum_of_sphProjPoly_eq_zero` and continuity give `h = Q` on `S²`; then
  `g (x, ξ) = Q (ρ⁻¹ ξ) = scalePoly ρ⁻¹ Q ξ`. For `r = 0` take the constant `g (x, 0)`; `r < 0`
  is vacuous.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

lemma nsq_eq_norm_sq (ξ : Ed 3) : nsq ξ = ‖ξ‖ ^ 2 := by
  rw [nsq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `scalePoly c P` evaluates to `ξ ↦ P (c • ξ)`. -/
def scalePoly (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ d ∈ Finset.range (P.totalDegree + 1), C (c ^ d) * homogeneousComponent d P

lemma evalE_scalePoly (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) (ξ : Ed 3) :
    evalE (scalePoly c P) ξ = evalE P (c • ξ) := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  rw [scalePoly, evalE_sum, evalE_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [evalE_mul, evalE_smul_arg (homogeneousComponent_isHomogeneous d P)]
  simp [evalE]

lemma totalDegree_scalePoly_le (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (scalePoly c P).totalDegree ≤ P.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [Finset.mem_range] at hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (homogeneousComponent_isHomogeneous d P).totalDegree_le.trans (by omega)

/-- **H2.** `fibreProj` has the mode-degree property on any `Ω`. -/
theorem modeDegree_fibreProj (Ω : Set (Ed 3)) : ModeDegree fibreProj Ω := by
  intro g hg m
  constructor
  · -- (→) degree `≤ m` on fibre spheres kills the modes of degree `> m`
    rintro hdeg k hk ⟨x, ξ⟩ ⟨hx, -⟩
    by_cases hξ : ξ = 0
    · simp [fibreProj, hξ, show k ≠ 0 by omega]
    · obtain ⟨P, hP, hPg⟩ := hdeg x hx (‖ξ‖ ^ 2)
      have h0 : sphProjPoly k (fun η => g (x, ‖ξ‖ • η)) = 0 := by
        refine sphProjPoly_eq_zero_of_totalDegree_lt hk
          ((totalDegree_scalePoly_le ‖ξ‖ P).trans hP) fun s hs => ?_
        rw [evalE_scalePoly]
        refine hPg _ ?_
        rw [nsq_eq_norm_sq, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          mem_sphere_zero_iff_norm.mp hs, mul_one]
      rw [fibreProj_of_ne (p := (x, ξ)) hξ]
      simp only [sphProj, h0, evalE, map_zero]
  · -- (←) vanishing modes of degree `> m` give degree `≤ m` on every fibre sphere
    intro hmode x hx r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · refine ⟨0, by simp, fun ξ hξ => ?_⟩
      have : 0 ≤ nsq ξ := by rw [nsq_eq_norm_sq]; positivity
      linarith
    · refine ⟨C (g (x, 0)), by simp, fun ξ hξ => ?_⟩
      rw [nsq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hξ
      simp [hξ]
    · set ρ := Real.sqrt r with hρ
      have hρpos : 0 < ρ := Real.sqrt_pos.mpr hr
      set h : Ed 3 → ℝ := fun η => g (x, ρ • η) with hh
      -- every high mode of `h` vanishes on the sphere, hence vanishes
      have hk0 : ∀ k, m < k → sphProjPoly k h = 0 := by
        intro k hk
        refine eq_zero_of_forall_sphere (sphProjPoly_isHomogeneous k h) fun s => ?_
        have hs : ‖(s : Ed 3)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
        have hne : ρ • (s : Ed 3) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_smul, hs, Real.norm_of_nonneg hρpos.le, mul_one]
          exact hρpos.ne'
        have hn : ‖ρ • (s : Ed 3)‖ = ρ := by
          rw [norm_smul, hs, Real.norm_of_nonneg hρpos.le, mul_one]
        have := hmode k hk (x, ρ • (s : Ed 3)) ⟨hx, mem_univ _⟩
        rw [fibreProj_of_ne (p := (x, ρ • (s : Ed 3))) hne] at this
        simp only [hn, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul] at this
        exact this
      set Q := ∑ k ∈ Finset.range (m + 1), sphProjPoly k h with hQ
      have hL := toL2_eq_sum_of_sphProjPoly_eq_zero hk0
      rw [← hQ] at hL
      have hcont : Continuous h := by rw [hh]; fun_prop
      have hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas :=
        memLp_of_continuousOn hcont.continuousOn
      have hae : (fun s : sphere (0 : Ed 3) 1 => h s) =ᵐ[sphMeas]
          fun s : sphere (0 : Ed 3) 1 => evalE Q s := by
        have h1 := coeFn_toL2 hm
        rw [hL] at h1
        exact h1.symm.trans (coeFn_polyL2 Q)
      have heq : (fun s : sphere (0 : Ed 3) 1 => h s) =
          fun s : sphere (0 : Ed 3) 1 => evalE Q s :=
        (Continuous.ae_eq_iff_eq sphMeas (hcont.comp continuous_subtype_val)
          ((continuous_evalE Q).comp continuous_subtype_val)).mp hae
      refine ⟨scalePoly ρ⁻¹ Q, (totalDegree_scalePoly_le _ _).trans
        (totalDegree_sum_sphProjPoly_le m h), fun ξ hξ => ?_⟩
      have hnξ : ‖ξ‖ = ρ := by
        rw [hρ, ← hξ, nsq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      have hs : ρ⁻¹ • ξ ∈ sphere (0 : Ed 3) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le),
          hnξ, inv_mul_cancel₀ hρpos.ne']
      have := congrFun heq (⟨_, hs⟩ : sphere (0 : Ed 3) 1)
      simp only [hh, smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul] at this
      change g (x, ξ) = evalE (scalePoly ρ⁻¹ Q) ξ
      rw [evalE_scalePoly, this]

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
