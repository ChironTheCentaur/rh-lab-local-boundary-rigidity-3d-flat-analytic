/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D

/-!
# Rigidity in semigeodesic gauge from a quadratic ray bound (AH104, rung 2d, step 2)

This replaces the volume comparison of rung 2c. Suppose `0 ≤ I f ≤ C₀ M²`, where `M` bounds `f`
and its derivatives of order at most two. Then `|∇_s I f|² ≤ C M · I f` gives
`∫_Ω ∫_{S²} (|I f|² + |∇_s I f|²) ≤ C M³`, the gauge estimate gives `(∫ |f|²)² ≤ C M⁵`, and
interpolation with sixteen derivatives gives `f = 0` when the sixteenth derivatives are small.

`I f ≥ 0` follows from `d_{g₀} ≤ d_g` on the boundary (step 1). The upper bound `I f ≤ C₀ M²` is a
hypothesis here; on paper it follows from `d_g ≤ d_{g₀}`.

## Main results
* `one_le_of_logConvex_sixteen`: the numerical interpolation.
* `exists_ray_energy_cubic`: the energy bound `C M³`.
* `exists_gauge_rigidity_of_ray_le`: the rigidity statement.
* `rayTensor_nonneg_of_riemDist_le`: its hypothesis `0 ≤ I f` from boundary distances.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift sphMeas curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd exists_gauge_stability)
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D
open MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemDist)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D (IsSimpleOn expConformalMetric)

noncomputable section

local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- If `N` is log-convex up to `8` and `N(0)¹⁰ ≤ A N(2)⁵ N(1)⁶`, then `N 16` is bounded below. -/
theorem one_le_of_logConvex_sixteen {N : ℕ → ℝ} (hN : ∀ j ≤ 16, 0 < N j)
    (hc : ∀ j ≤ 14, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2)) {A : ℝ} (hA : 0 ≤ A)
    (h5 : N 0 ^ 10 ≤ A * N 2 ^ 5 * N 1 ^ 6) : 1 ≤ 8 ^ 10 * 8 ^ 105 * A * N 16 := by
  have p0 := hN 0 (by norm_num)
  have p1 := hN 1 (by norm_num)
  have p2 := hN 2 (by norm_num)
  set u := N 2 / N 1 with hu
  have hu0 : 0 < u := by positivity
  have hu2 : N 2 = u * N 1 := by rw [hu]; field_simp
  have hchain : ∀ k ≤ 14, (∏ i ∈ Finset.range k, u / 8 ^ (i + 1)) * N 2 ≤ N (2 + k) ∧
      u / 8 ^ k * N (1 + k) ≤ N (2 + k) := by
    intro k
    induction k with
    | zero => intro _; simp [← hu2]
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have q1 := hN (1 + k) (by omega)
      have q2 := hN (2 + k) (by omega)
      have c := hc (1 + k) (by omega)
      rw [show 1 + k + 1 = 2 + k by ring, show 1 + k + 2 = 2 + (k + 1) by ring] at c
      have s : u / 8 ^ (k + 1) * N (2 + k) ≤ N (2 + (k + 1)) := by
        have h1 : N (1 + k) * (u / 8 ^ k * N (2 + k)) ≤ N (1 + k) * (8 * N (2 + (k + 1))) := by
          nlinarith [mul_le_mul_of_nonneg_right i2 q2.le]
        have h2 := le_of_mul_le_mul_left h1 q1
        have h3 : u / 8 ^ (k + 1) * N (2 + k) = u / 8 ^ k * N (2 + k) / 8 := by
          rw [pow_succ]; field_simp
        rw [h3]; linarith
      refine ⟨?_, by rwa [show 1 + (k + 1) = 2 + k by ring]⟩
      rw [Finset.prod_range_succ]
      calc _ = u / 8 ^ (k + 1) * ((∏ i ∈ Finset.range k, u / 8 ^ (i + 1)) * N 2) := by ring
        _ ≤ u / 8 ^ (k + 1) * N (2 + k) := mul_le_mul_of_nonneg_left i1 (by positivity)
        _ ≤ _ := s
  have h9 : u ^ 14 * N 2 ≤ 8 ^ 105 * N 16 := by
    have := (hchain 14 le_rfl).1
    have e : (∏ i ∈ Finset.range 14, u / 8 ^ (i + 1)) = u ^ 14 / 8 ^ 105 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]; field_simp; norm_num
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have h1 : N 1 ≤ 8 * u * N 0 := by
    have c := hc 0 (by norm_num)
    norm_num at c
    rw [hu2] at c
    have : N 1 * N 1 ≤ N 1 * (8 * u * N 0) := by nlinarith
    exact le_of_mul_le_mul_left this p1
  have h02 : N 0 ^ 4 ≤ 8 ^ 6 * A * u ^ 6 * N 2 ^ 5 := by
    have h3 : N 1 ^ 6 ≤ (8 * u * N 0) ^ 6 := pow_le_pow_left₀ p1.le h1 6
    have h4 : N 0 ^ 6 * N 0 ^ 4 ≤ N 0 ^ 6 * (8 ^ 6 * A * u ^ 6 * N 2 ^ 5) := by
      calc N 0 ^ 6 * N 0 ^ 4 = N 0 ^ 10 := by ring
        _ ≤ A * N 2 ^ 5 * N 1 ^ 6 := h5
        _ ≤ A * N 2 ^ 5 * (8 * u * N 0) ^ 6 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h2 : N 2 ≤ 8 * u ^ 2 * N 0 := by
    rw [hu2]; nlinarith [mul_le_mul_of_nonneg_left h1 hu0.le]
  have h6 : N 2 ^ 4 * 1 ≤ N 2 ^ 4 * (8 ^ 10 * A * (u ^ 14 * N 2)) := by
    calc N 2 ^ 4 * 1 ≤ (8 * u ^ 2 * N 0) ^ 4 := by
          rw [mul_one]; exact pow_le_pow_left₀ p2.le h2 4
      _ = 8 ^ 4 * u ^ 8 * N 0 ^ 4 := by ring
      _ ≤ 8 ^ 4 * u ^ 8 * (8 ^ 6 * A * u ^ 6 * N 2 ^ 5) :=
          mul_le_mul_of_nonneg_left h02 (by positivity)
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  calc (1 : ℝ) ≤ 8 ^ 10 * A * (u ^ 14 * N 2) := h7
    _ ≤ 8 ^ 10 * A * (8 ^ 105 * N 16) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

section Rigidity

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- If `0 ≤ I f ≤ C₀ M²`, the ray energy of `f` is at most `C M³`. -/
theorem exists_ray_energy_cubic {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKΩ : K ⊆ Ω) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 2 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor hμ hR f x s) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2) →
        ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
          ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤ C * M ^ 3 := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩfin : volume Ω ≠ ⊤ := ((measure_mono hΩR).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨C₂, hC₂, h2⟩ := exists_fderiv_ray_sq_le hμ hR hh hfol hΩ hΩR hsc hKΩ
  refine ⟨volume.real Ω * (sphMeas.real univ * (2 * C₂ * C₀)), by positivity,
    fun f hf hfK M hM hfM hnn hup => ?_⟩
  have hb := h2 f hf hfK M hM hfM hnn
  have hsn : ∀ s : sphere (0 : E3) 1, ‖(s : E3)‖ = 1 := fun s => by simp
  have hpt : ∀ x ∈ Ω, ∀ s : sphere (0 : E3) 1, rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2 ≤ 2 * C₂ * C₀ * M ^ 3 := fun x hx s => by
    have h3 := hb x hx s (hsn s)
    have h4 := hnn x hx s (hsn s)
    have h5 : C₂ * M * rayTensor hμ hR f x (s : E3) ≤ C₂ * M * (C₀ * M ^ 2) :=
      mul_le_mul_of_nonneg_left (hup x hx s (hsn s)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h3.1 h4, h3.2]
  have hin : ∀ x ∈ Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤
        sphMeas.real univ * (2 * C₂ * C₀ * M ^ 3) := fun x hx => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun s => by positivity)
      (integrable_const (2 * C₂ * C₀ * M ^ 3)) (ae_of_all _ (hpt x hx))).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
  have hstep := integral_mono_of_nonneg (μ := volume.restrict Ω)
    (f := fun x => ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas)
    (ae_of_all _ fun x => integral_nonneg fun s => by positivity)
    (integrableOn_const (C := sphMeas.real univ * (2 * C₂ * C₀ * M ^ 3)) hΩfin)
    (by filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx using hin x hx)
  refine hstep.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul]; ring

/-- **Rigidity from a quadratic ray bound.** For every `C₀` there is `ε > 0` such that a symmetric
`f` supported in `K`, with `f(∂₀, ·) = 0` and sixteenth derivatives at most `ε`, vanishes if
`0 ≤ I f ≤ C₀ M²` for every `M` that bounds `f` and its derivatives of order at most two. -/
theorem exists_gauge_rigidity_of_ray_le (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor hμ hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2) →
        ∀ i j x, f i j x = 0 := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨C₁, hC₁, hst⟩ := exists_gauge_stability hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  obtain ⟨C₂, hC₂, hen⟩ := exists_ray_energy_cubic hμ hR hh hfol hΩ hΩR hsc hKΩ hC₀
  have hμc := hμ.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμc.continuousOn
  set D := 2 * R + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set m := Real.exp (-B) with hm
  have hm0 : 0 < m := Real.exp_pos _
  set v := volume.real (ball (0 : E3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set A := (32 / (m * v)) ^ 2 * (C₁ * C₂ * (D ^ 2) ^ 5) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the smallness constant
  set S := 8 ^ 10 * 8 ^ 105 * A * 9 + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨S⁻¹ / 2, by positivity, fun f hf hfs hfK hfg hf9 hnn hup => ?_⟩
  set ε := S⁻¹ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεS : ε * S < 1 := by rw [hε]; field_simp; norm_num
  by_contra hne
  push Not at hne
  obtain ⟨i₀, j₀, x₁, hx₁⟩ := hne
  -- one vector-valued map
  set F : E3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => f i j x with hF
  have hFc : ContDiff ℝ (16 : ℕ) F := contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    exact_mod_cast hf i j
  have hFK : ∀ x, F x ≠ 0 → x ∈ K := fun x hx => by
    by_contra hxK
    refine hx (funext fun i => funext fun j => ?_)
    by_contra h0; exact hxK (hfK i j x h0)
  have hts : tsupport F ⊆ K := closure_minimal (fun x hx => hFK x hx) hKc.isClosed
  have hFcs : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport F) hts
  have htsR : tsupport F ⊆ closedBall 0 R := hts.trans (hKΩ.trans hΩR)
  have hex : ∀ j : ℕ, ∃ x₀, j ≤ 16 → ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedFDeriv ℝ j F x₀‖ :=
    fun j => by
      by_cases hj : j ≤ 16
      · obtain ⟨x₀, h0⟩ := exists_max_iteratedFDeriv hFc hFcs hj
        exact ⟨x₀, fun _ => h0⟩
      · exact ⟨0, fun h0 => absurd h0 hj⟩
  choose X hX using hex
  set N : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j F (X j)‖ with hN
  have hNs : ∀ j < 16, N j ≤ D * N (j + 1) := fun j hj =>
    iteratedFDeriv_le_succ hFc hR htsR hj (hX (j + 1) hj) _
  have hN0 : 0 < N 0 := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h0 => hx₁ ?_) (hX 0 (by norm_num) x₁)
    have h1 : ‖F x₁‖ = 0 := by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0, norm_zero]
    exact congrFun (congrFun (norm_eq_zero.1 h1) i₀) j₀
  have hNp : ∀ j ≤ 16, 0 < N j := by
    intro j
    induction j with
    | zero => intro _; exact hN0
    | succ j ih =>
      intro hj
      exact pos_of_mul_pos_right ((ih (by omega)).trans_le (hNs j hj)) (by positivity)
  have hNc : ∀ j ≤ 14, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2) := fun j hj =>
    sq_iteratedFDeriv_le hFc (by omega) (hX j (by omega)) (hNp (j + 2) (by omega))
      (hX (j + 2) (by omega)) _
  -- components
  have hcomp : ∀ i j, ∀ k ≤ 16, ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ N k := fun i j k hk x => by
    set L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i) with hL
    have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
    have h1 := L.norm_iteratedFDeriv_comp_left (x := x) hFc.contDiffAt
      (by exact_mod_cast hk : ((k : ℕ) : WithTop ℕ∞) ≤ (16 : ℕ))
    have h2 : (L ∘ F) = f i j := rfl
    rw [h2] at h1
    exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans (hX k hk x))
  have hN9 : N 16 ≤ 9 * ε := by
    set E : Fin 3 → Fin 3 → ℝ →L[ℝ] (Fin 3 → Fin 3 → ℝ) := fun i j =>
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Fin 3 → ℝ) i).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) j) with hE
    have hE1 : ∀ i j, ‖E i j‖ ≤ 1 := fun i j =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
        simp [hE, Pi.norm_single]
    have hsum : F = fun x => ∑ p : Fin 3 × Fin 3, (E p.1 p.2 ∘ f p.1 p.2) x := by
      funext x a b
      simp only [Finset.sum_apply, Function.comp_apply, hE, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [hF]
      · intro j _ hj; simp [hj.symm]
      · simp
      · intro i _ hi; simp [hi.symm]
      · simp
    have hcd : ∀ p : Fin 3 × Fin 3, ContDiff ℝ (16 : ℕ) (E p.1 p.2 ∘ f p.1 p.2) := fun p =>
      (E p.1 p.2).contDiff.comp (by exact_mod_cast hf p.1 p.2)
    simp only [hN]
    rw [hsum, iteratedFDeriv_sum fun p _ => hcd p]
    simp only [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε fun p _ => ?_).trans (by simp)
    refine ((E p.1 p.2).norm_iteratedFDeriv_comp_left (n := (16 : ℕ))
      (by exact_mod_cast (hf p.1 p.2).contDiffAt) le_rfl).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hE1 _ _)).trans (hf9 _ _ _)
  -- the comparison hypotheses
  have hN02 : N 0 ≤ D ^ 2 * N 2 := by
    have a := hNs 0 (by norm_num); have b := hNs 1 (by norm_num)
    calc N 0 ≤ D * N 1 := a
      _ ≤ D * (D * N 2) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have hN12 : N 1 ≤ D ^ 2 * N 2 := by
    refine (hNs 1 (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (hNp 2 (by norm_num)).le)
    nlinarith
  have hN22 : N 2 ≤ D ^ 2 * N 2 :=
    le_mul_of_one_le_left (hNp 2 (by norm_num)).le (one_le_pow₀ hD1)
  have hBμ : ∀ x ∈ Ω, |μ x| ≤ B := fun x hx => hB x (hΩR hx)
  have hM0 : 0 ≤ D ^ 2 * N 2 := by have := hNp 2 (by norm_num); positivity
  have hfM : ∀ i j, ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ D ^ 2 * N 2 :=
    fun i j k hk x => (hcomp i j k (by omega) x).trans (by
      interval_cases k
      · exact hN02
      · exact hN12
      · exact hN22)
  have hf2 : ∀ i j, ContDiff ℝ 2 (f i j) := fun i j => (hf i j).of_le (by norm_num)
  have hquint : (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 ≤
      C₁ * C₂ * (D ^ 2 * N 2) ^ 5 := by
    have h1 := hst f (fun i j => (hf i j).of_le (by norm_num)) hfs hfK hfg _ hM0
      (fun i j x => by have := hfM i j 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero] at this)
      (fun a i j x => abs_pd_le (hfM i j 1 (by norm_num) x) a)
      (fun a b i j x => abs_pd_pd_le (hf2 i j) (hfM i j 2 le_rfl x) a b)
    have h2 := hen f hf2 hfK _ hM0 hfM hnn (hup _ hM0 hfM)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (le_of_eq (by ring))
  -- the lower bound for the mass
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hw : ∀ x ∈ Ω, m * ‖F x‖ ^ 2 ≤ Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := fun x hx => by
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hBμ x hx)).2])) ?_
      (sq_nonneg _) (Real.exp_pos _).le
    have h1 : ‖F x‖ ≤ √(∑ i, ∑ j, f i j x ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun j => f i j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, f i j x ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    calc ‖F x‖ ^ 2 ≤ √(∑ i, ∑ j, f i j x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwc : Continuous fun x => Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by fun_prop
  have hN0F : N 0 = ‖F (X 0)‖ := norm_iteratedFDeriv_zero
  have hmass := height_pow_five_le (hFc.of_le (by norm_num))
    (fun x hx => hKΩ (hFK x hx)) (hNp 1 (by norm_num))
    (fun x => by rw [← norm_iteratedFDeriv_one]; exact hX 1 (by norm_num) x) hm0 hw
    (fun x => by positivity)
    ((hwc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR)
    (x₀ := X 0) (by rw [← hN0F]; exact hN0)
  rw [← hN0F] at hmass
  have h1 := one_le_of_logConvex_sixteen hNp hNc hA0 (by
    calc N 0 ^ 10 = (N 0 ^ 5) ^ 2 := by ring
      _ ≤ (32 / (m * v) * N 1 ^ 3 * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by have := hN0; positivity) hmass 2
      _ = (32 / (m * v) * N 1 ^ 3) ^ 2 *
            (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ^ 2 := by ring
      _ ≤ (32 / (m * v) * N 1 ^ 3) ^ 2 * (C₁ * C₂ * (D ^ 2 * N 2) ^ 5) :=
          mul_le_mul_of_nonneg_left hquint (sq_nonneg _)
      _ = _ := by rw [hA]; ring)
  have h3 : 8 ^ 10 * 8 ^ 105 * A * N 16 ≤ 8 ^ 10 * 8 ^ 105 * A * (9 * ε) :=
    mul_le_mul_of_nonneg_left hN9 (by positivity)
  have h5 : ε * S = 8 ^ 10 * 8 ^ 105 * A * (9 * ε) + ε := by rw [hS]; ring
  linarith

/-- **`I f ≥ 0` from boundary distances**, for `f` small against `g₀` and `d_{g₀} ≤ d_g` on
`∂Ω × ∂Ω`. -/
theorem rayTensor_nonneg_of_riemDist_le {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hsmall : ∀ i j x, |f i j x| ≤ Real.exp (2 * μ x) / 3)
    (hdist : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
      riemDist (closure Ω) (expConformalMetric μ) p p' ≤
        riemDist (closure Ω) (perturbedMetric μ f) p p')
    {x : E3} (hx : x ∈ Ω) {s : E3} (hs : ‖s‖ = 1) : 0 ≤ rayTensor hμ hR f x s := by
  obtain ⟨T, hT0, hT⟩ := exists_exit_time hμ hR hh hfol hΩ hΩR hsc (subset_refl Ω)
  obtain ⟨T', hT', hle⟩ := ((length_comparison_of_riemDist_le hμ hR hh hfol hΩ hΩR hsc hU hΩU hf
    hfΩ hdist hx hs).and (eventually_ge_atTop T)).exists
  refine rayTensor_nonneg_of_length hμ hR (hT0.trans hle) hf hs (fun t ht i j => ?_)
    (fun t => neg_one_le_quad (norm_velocity_sq hμ hR hs t) fun i j => hsmall i j _) hT'
  by_contra hne
  exact hT x hx s hs t (hle.trans ht) (hfΩ i j _ hne)

end Rigidity

end

end MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D
