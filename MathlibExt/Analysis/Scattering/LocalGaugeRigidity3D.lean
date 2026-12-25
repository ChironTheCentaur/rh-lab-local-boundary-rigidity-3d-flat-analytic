/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRaySmall3D

/-!
# Local rigidity in semigeodesic gauge (AH104, rung 2c)

Let `g₀ = e^{2μ}δ` with `K ≤ 0`, and let `g = g₀ + f` be in the same semigeodesic gauge, `f`
supported in a fixed compact subset of the strictly convex domain `Ω`. If no `g₀`-geodesic is
shorter in `g` than in `g₀`, if `Vol(g) ≤ Vol(g₀)`, and if the ninth derivatives of `f` are at
most a constant `ε = ε(g₀, Ω, K)`, then `f = 0`.

The cubic bound `∫ |f|² ≤ C ‖f‖_{C²}³` of rung 2b is closed by interpolation. With
`N j = sup |D^j f|`, Landau's inequality gives `N(j)² ≤ 8 N(j-1) N(j+1)`, a bump of height `N 0` and
slope `N 1` has `L²` mass at least `c N(0)⁵ / N(1)³`, and nine derivatives are exactly enough to
get `1 ≤ C · N 9` when `f ≠ 0`.

## Main results
* `norm_fderiv_sq_le`: Landau's inequality for a map with Lipschitz derivative.
* `one_le_of_logConvex`: the numerical interpolation.
* `exists_gauge_rigidity`, and `exists_gauge_rigidity_tilt` on a ball in `e^{2ε x₀}δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd)
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D

noncomputable section

local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ### Landau's inequality -/

section Landau

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Landau's inequality**: `|G'|² ≤ 8 sup|G| · Lip(G')`. -/
theorem norm_fderiv_sq_le {G : E → W} {A B : ℝ} (hG : Differentiable ℝ G) (hA : ∀ x, ‖G x‖ ≤ A)
    (hB : 0 < B) (hL : ∀ x y, ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ B * ‖y - x‖) (x : E) :
    ‖fderiv ℝ G x‖ ^ 2 ≤ 8 * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x)
  have key : ∀ e : E, ‖e‖ = 1 → ‖fderiv ℝ G x e‖ ^ 2 ≤ 8 * A * B := fun e he => by
    set p := ‖fderiv ℝ G x e‖ with hp
    have hp0 : 0 ≤ p := norm_nonneg _
    set t := p / (2 * B) with ht
    have ht0 : 0 ≤ t := by positivity
    have hn : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := G)
      (φ := fderiv ℝ G x) (C := B * t) (s := segment ℝ x (x + t • e)) (fun w _ => hG w)
      (fun w hw => by
        refine (hL x w).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
        obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ x (x + t • e) ▸ hw :)
        simp only [add_sub_cancel_left]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1, hn]
        exact mul_le_of_le_one_left ht0 hθ.2)
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, hn, map_smul] at h1
    have h2 : t * p ≤ 2 * A + B * t * t := by
      have h3 : ‖t • fderiv ℝ G x e‖ = t * p := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have h4 := norm_sub_norm_le (t • fderiv ℝ G x e) (G (x + t • e) - G x)
      rw [h3, norm_sub_rev (t • fderiv ℝ G x e)] at h4
      have h5 := (norm_sub_le (G (x + t • e)) (G x)).trans (add_le_add (hA _) (hA _))
      linarith
    have h6 : p = 2 * B * t := by rw [ht]; field_simp
    rw [h6] at h2 ⊢
    nlinarith
  have h8 : 0 ≤ 8 * A * B := by positivity
  have hop : ‖fderiv ℝ G x‖ ≤ √(8 * A * B) :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun e he =>
      Real.le_sqrt_of_sq_le (key e he)
  calc _ ≤ √(8 * A * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = _ := Real.sq_sqrt h8

/-- The mean value inequality for `D^j F`. -/
lemma norm_iteratedFDeriv_sub_le {F : E → W} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j < n)
    {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ (j + 1) F x‖ ≤ B) (x y : E) :
    ‖iteratedFDeriv ℝ j F y - iteratedFDeriv ℝ j F x‖ ≤ B * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hF.differentiable_iteratedFDeriv (by exact_mod_cast hj) z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hB z) (mem_univ _) (mem_univ _)

/-- Log-convexity of the sup norms of the derivatives, up to the constant `8`. -/
theorem sq_iteratedFDeriv_le {F : E → W} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j + 2 ≤ n)
    {A B : ℝ} (hA : ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ A) (hB0 : 0 < B)
    (hB : ∀ x, ‖iteratedFDeriv ℝ (j + 2) F x‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ (j + 1) F x‖ ^ 2 ≤ 8 * A * B := by
  rw [← norm_fderiv_iteratedFDeriv]
  refine norm_fderiv_sq_le (hF.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : j < n)))
    hA hB0 (fun y z => ?_) x
  simp only [fderiv_iteratedFDeriv, Function.comp_apply]
  rw [← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm]
  exact norm_iteratedFDeriv_sub_le hF (by omega) hB y z

end Landau

/-! ### The numerical interpolation -/

/-- If `N` is log-convex up to `8` and `N(0)⁵ ≤ A N(2)³ N(1)³`, then `N 9` is bounded below. -/
theorem one_le_of_logConvex {N : ℕ → ℝ} (hN : ∀ j ≤ 9, 0 < N j)
    (hc : ∀ j ≤ 7, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2)) {A : ℝ} (hA : 0 ≤ A)
    (h5 : N 0 ^ 5 ≤ A * N 2 ^ 3 * N 1 ^ 3) : 1 ≤ 2 ^ 15 * 8 ^ 28 * A * N 9 := by
  have p0 := hN 0 (by norm_num)
  have p1 := hN 1 (by norm_num)
  have p2 := hN 2 (by norm_num)
  set u := N 2 / N 1 with hu
  have hu0 : 0 < u := by positivity
  have hu2 : N 2 = u * N 1 := by rw [hu]; field_simp
  have hchain : ∀ k ≤ 7, (∏ i ∈ Finset.range k, u / 8 ^ (i + 1)) * N 2 ≤ N (2 + k) ∧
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
  have h9 : u ^ 7 * N 2 ≤ 8 ^ 28 * N 9 := by
    have := (hchain 7 le_rfl).1
    have e : (∏ i ∈ Finset.range 7, u / 8 ^ (i + 1)) = u ^ 7 / 8 ^ 28 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]; field_simp; norm_num
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have h1 : N 1 ≤ 8 * u * N 0 := by
    have c := hc 0 (by norm_num)
    norm_num at c
    rw [hu2] at c
    have : N 1 * N 1 ≤ N 1 * (8 * u * N 0) := by nlinarith
    exact le_of_mul_le_mul_left this p1
  have h02 : N 0 ^ 2 ≤ 512 * A * u ^ 3 * N 2 ^ 3 := by
    have h3 : N 1 ^ 3 ≤ (8 * u * N 0) ^ 3 := pow_le_pow_left₀ p1.le h1 3
    have h4 : N 0 ^ 3 * N 0 ^ 2 ≤ N 0 ^ 3 * (512 * A * u ^ 3 * N 2 ^ 3) := by
      calc N 0 ^ 3 * N 0 ^ 2 = N 0 ^ 5 := by ring
        _ ≤ A * N 2 ^ 3 * N 1 ^ 3 := h5
        _ ≤ A * N 2 ^ 3 * (8 * u * N 0) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h2 : N 2 ≤ 8 * u ^ 2 * N 0 := by
    rw [hu2]; nlinarith [mul_le_mul_of_nonneg_left h1 hu0.le]
  have h6 : N 2 ^ 2 * 1 ≤ N 2 ^ 2 * (2 ^ 15 * A * (u ^ 7 * N 2)) := by
    calc N 2 ^ 2 * 1 ≤ (8 * u ^ 2 * N 0) ^ 2 := by
          rw [mul_one]; exact pow_le_pow_left₀ p2.le h2 2
      _ = 64 * u ^ 4 * N 0 ^ 2 := by ring
      _ ≤ 64 * u ^ 4 * (512 * A * u ^ 3 * N 2 ^ 3) := mul_le_mul_of_nonneg_left h02 (by positivity)
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  calc (1 : ℝ) ≤ 2 ^ 15 * A * (u ^ 7 * N 2) := h7
    _ ≤ 2 ^ 15 * A * (8 ^ 28 * N 9) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by ring

/-! ### Compactly supported maps on `ℝ³` -/

section Compact

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A maximum of `|D^j F|`. -/
lemma exists_max_iteratedFDeriv {F : E3 → W} {n : ℕ} (hF : ContDiff ℝ n F)
    (hc : HasCompactSupport F) {j : ℕ} (hj : j ≤ n) :
    ∃ x₀, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedFDeriv ℝ j F x₀‖ :=
  (hF.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm.exists_forall_ge_of_hasCompactSupport
    (hc.iteratedFDeriv j).norm

/-- For `F` supported in `closedBall 0 R`, `sup |D^j F| ≤ (2R + 1) sup |D^{j+1} F|`. -/
lemma iteratedFDeriv_le_succ {F : E3 → W} {n : ℕ} (hF : ContDiff ℝ n F) {R : ℝ} (hR : 0 < R)
    (hs : tsupport F ⊆ closedBall 0 R) {j : ℕ} (hj : j < n) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ (j + 1) F x‖ ≤ B) (x : E3) :
    ‖iteratedFDeriv ℝ j F x‖ ≤ (2 * R + 1) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hz : ∀ z : E3, R < ‖z‖ → iteratedFDeriv ℝ j F z = 0 := fun z hz => by
    by_contra hne
    have := hs (support_iteratedFDeriv_subset j hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  rcases le_or_gt ‖x‖ R with hx | hx
  · set y : E3 := EuclideanSpace.single 0 (R + 1) with hy
    have hyn : ‖y‖ = R + 1 := by
      rw [hy, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h := norm_iteratedFDeriv_sub_le hF hj hB y x
    rw [hz y (by linarith), sub_zero] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) hB0
  · rw [hz x hx, norm_zero]; positivity

/-- A map of height `H` at `x₀` and slope at most `G` has `|F| ≥ H/2` on a ball of radius
`H/(2G)`, so `H⁵ ≤ C G³ ∫ w |F|²`. -/
theorem height_pow_five_le {F : E3 → W} (hF : ContDiff ℝ 1 F) {Ω : Set E3}
    (hsupp : ∀ x, F x ≠ 0 → x ∈ Ω) {G : ℝ} (hG0 : 0 < G) (hG : ∀ x, ‖fderiv ℝ F x‖ ≤ G)
    {w : E3 → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ x ∈ Ω, m * ‖F x‖ ^ 2 ≤ w x)
    (hw0 : ∀ x, 0 ≤ w x) (hwi : IntegrableOn w Ω) {x₀ : E3} (hx₀ : 0 < ‖F x₀‖) :
    ‖F x₀‖ ^ 5 ≤ 32 / (m * volume.real (ball (0 : E3) 1)) * G ^ 3 * ∫ x in Ω, w x := by
  set H := ‖F x₀‖ with hH
  set r := H / (2 * G) with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ x ∈ ball x₀ r, H / 2 ≤ ‖F x‖ := fun x hx => by
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
      (fun z _ => hF.differentiable (by norm_num) z) (fun z _ => hG z) (mem_univ x₀) (mem_univ x)
    have h2 : ‖x - x₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hx
    have h3 : G * ‖x - x₀‖ ≤ H / 2 := by
      calc G * ‖x - x₀‖ ≤ G * r := mul_le_mul_of_nonneg_left h2.le hG0.le
        _ = H / 2 := by rw [hr]; field_simp
    have h4 := norm_sub_norm_le (F x₀) (F x)
    rw [norm_sub_rev] at h4
    linarith
  have hsub : ball x₀ r ⊆ Ω := fun x hx => hsupp x fun h0 => by
    have := hball x hx; rw [h0, norm_zero] at this; linarith
  set v := volume.real (ball (0 : E3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : volume.real (ball x₀ r) = r ^ 3 * v := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hr0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hv, Measure.real]
    simp
  have h1 : m * (H / 2) ^ 2 * (r ^ 3 * v) ≤ ∫ x in Ω, w x := by
    calc m * (H / 2) ^ 2 * (r ^ 3 * v) = ∫ x in ball x₀ r, m * (H / 2) ^ 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul]; ring
      _ ≤ ∫ x in ball x₀ r, w x := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hwi.mono_set hsub) measurableSet_ball fun x hx => ?_
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hball x hx) 2)
            hm.le).trans (hw x (hsub hx))
      _ ≤ _ := setIntegral_mono_set hwi (ae_of_all _ hw0) (ae_of_all _ fun _ hx => hsub hx)
  have h2 : m * (H / 2) ^ 2 * (r ^ 3 * v) = m * v * H ^ 5 / (32 * G ^ 3) := by
    rw [hr]; field_simp; ring
  rw [h2, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end Compact

/-! ### Rigidity -/

section Rigidity

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Local rigidity in semigeodesic gauge.** There is `ε > 0`, depending on the background
`g₀ = e^{2μ}δ`, on `Ω` and on the compact set `K ⊆ Ω`, such that a symmetric `f` supported in `K`,
with `f(∂₀, ·) = 0` and ninth derivatives at most `ε`, vanishes if no `g₀`-geodesic is shorter in
`g₀ + f` than in `g₀` and the volume of `g₀ + f` is at most that of `g₀`. -/
theorem exists_gauge_rigidity (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 9 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 9 (f i j) x‖ ≤ ε) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∀ᶠ T in atTop, 2 * T ≤ perturbedLength hμ hR T f x s) →
      (∫ x in Ω, volDensity μ f x ≤ ∫ x in Ω, Real.exp (3 * μ x)) →
        ∀ i j x, f i j x = 0 := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨C, hC, hcub⟩ := exists_gauge_cubic_bound hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  have hμc := hμ.continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμc.continuousOn
  set D := 2 * R + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set m := Real.exp (-B) with hm
  have hm0 : 0 < m := Real.exp_pos _
  set v := volume.real (ball (0 : E3) 1) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set A := 32 / (m * v) * (C * (D ^ 2) ^ 3) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the smallness constant
  set S := 2 ^ 15 * 8 ^ 28 * A * 9 + D ^ 9 * 27 * Real.exp (2 * B) + 1 with hS
  have hS0 : 0 < S := by positivity
  refine ⟨S⁻¹ / 2, by positivity, fun f hf hfs hfK hfg hf9 hlen hvol => ?_⟩
  set ε := S⁻¹ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεS : ε * S < 1 := by rw [hε]; field_simp; norm_num
  by_contra hne
  push Not at hne
  obtain ⟨i₀, j₀, x₁, hx₁⟩ := hne
  -- one vector-valued map
  set F : E3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => f i j x with hF
  have hFc : ContDiff ℝ (9 : ℕ) F := contDiff_pi.2 fun i => contDiff_pi.2 fun j => by
    exact_mod_cast hf i j
  have hFK : ∀ x, F x ≠ 0 → x ∈ K := fun x hx => by
    by_contra hxK
    refine hx (funext fun i => funext fun j => ?_)
    by_contra h0; exact hxK (hfK i j x h0)
  have hts : tsupport F ⊆ K := closure_minimal (fun x hx => hFK x hx) hKc.isClosed
  have hFcs : HasCompactSupport F := hKc.of_isClosed_subset (isClosed_tsupport F) hts
  have htsR : tsupport F ⊆ closedBall 0 R := hts.trans (hKΩ.trans hΩR)
  have hex : ∀ j : ℕ, ∃ x₀, j ≤ 9 → ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ ‖iteratedFDeriv ℝ j F x₀‖ :=
    fun j => by
      by_cases hj : j ≤ 9
      · obtain ⟨x₀, h0⟩ := exists_max_iteratedFDeriv hFc hFcs hj
        exact ⟨x₀, fun _ => h0⟩
      · exact ⟨0, fun h0 => absurd h0 hj⟩
  choose X hX using hex
  set N : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j F (X j)‖ with hN
  have hNs : ∀ j < 9, N j ≤ D * N (j + 1) := fun j hj =>
    iteratedFDeriv_le_succ hFc hR htsR hj (hX (j + 1) hj) _
  have hN0 : 0 < N 0 := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h0 => hx₁ ?_) (hX 0 (by norm_num) x₁)
    have h1 : ‖F x₁‖ = 0 := by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0, norm_zero]
    exact congrFun (congrFun (norm_eq_zero.1 h1) i₀) j₀
  have hNp : ∀ j ≤ 9, 0 < N j := by
    intro j
    induction j with
    | zero => intro _; exact hN0
    | succ j ih =>
      intro hj
      exact pos_of_mul_pos_right ((ih (by omega)).trans_le (hNs j hj)) (by positivity)
  have hNc : ∀ j ≤ 7, N (j + 1) ^ 2 ≤ 8 * N j * N (j + 2) := fun j hj =>
    sq_iteratedFDeriv_le hFc (by omega) (hX j (by omega)) (hNp (j + 2) (by omega))
      (hX (j + 2) (by omega)) _
  -- components
  have hcomp : ∀ i j, ∀ k ≤ 9, ∀ x, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ N k := fun i j k hk x => by
    set L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i) with hL
    have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)
    have h1 := L.norm_iteratedFDeriv_comp_left (x := x) hFc.contDiffAt
      (by exact_mod_cast hk : ((k : ℕ) : WithTop ℕ∞) ≤ (9 : ℕ))
    have h2 : (L ∘ F) = f i j := rfl
    rw [h2] at h1
    exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans (hX k hk x))
  have hN9 : N 9 ≤ 9 * ε := by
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
    have hcd : ∀ p : Fin 3 × Fin 3, ContDiff ℝ (9 : ℕ) (E p.1 p.2 ∘ f p.1 p.2) := fun p =>
      (E p.1 p.2).contDiff.comp (by exact_mod_cast hf p.1 p.2)
    simp only [hN]
    rw [hsum, iteratedFDeriv_sum fun p _ => hcd p]
    simp only [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε fun p _ => ?_).trans (by simp)
    refine ((E p.1 p.2).norm_iteratedFDeriv_comp_left (n := (9 : ℕ))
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
  have hN09 : N 0 ≤ D ^ 9 * N 9 := by
    have : ∀ k ≤ 9, N 0 ≤ D ^ k * N k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans ?_
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hNs k hk) (by positivity)
    exact this 9 le_rfl
  have hBμ : ∀ x ∈ Ω, |μ x| ≤ B := fun x hx => hB x (hΩR hx)
  have hcmp : Comparison hμ hR f Ω := by
    refine ⟨fun i j x => ?_, hlen, hvol⟩
    by_cases h0 : f i j x = 0
    · rw [h0, abs_zero]; positivity
    have hx := hKΩ (hfK i j x h0)
    have h1 : |f i j x| ≤ N 0 := by
      have := hcomp i j 0 (by norm_num) x
      rwa [norm_iteratedFDeriv_zero] at this
    have h2 : |f i j x| ≤ D ^ 9 * (9 * ε) :=
      h1.trans (hN09.trans (mul_le_mul_of_nonneg_left hN9 (by positivity)))
    have h3 : D ^ 9 * (9 * ε) * (3 * Real.exp (2 * B)) ≤ 1 := by
      have h4 : 0 ≤ ε * (2 ^ 15 * 8 ^ 28 * A * 9 + 1) := by positivity
      have h5 : ε * S = ε * (2 ^ 15 * 8 ^ 28 * A * 9 + 1) +
        D ^ 9 * (9 * ε) * (3 * Real.exp (2 * B)) := by rw [hS]; ring
      linarith
    have h6 : 1 ≤ Real.exp (2 * μ x) * Real.exp (2 * B) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [(abs_le.1 (hBμ x hx)).1])
    have h7 : D ^ 9 * (9 * ε) * (3 * Real.exp (2 * B)) ≤
        Real.exp (2 * μ x) / 3 * (3 * Real.exp (2 * B)) := by
      refine h3.trans (h6.trans (le_of_eq ?_)); ring
    exact h2.trans (le_of_mul_le_mul_right h7 (by positivity))
  have hcubic := hcub f (fun i j => (hf i j).of_le (by norm_num)) hfs hfK hfg (D ^ 2 * N 2)
    (by have := hNp 2 (by norm_num); positivity)
    (fun i j k hk x => (hcomp i j k (by omega) x).trans (by
      interval_cases k
      · exact hN02
      · exact hN12
      · exact hN22)) hcmp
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
  have h1 := one_le_of_logConvex hNp hNc hA0 (by
    have h2 : 0 ≤ 32 / (m * v) * N 1 ^ 3 := by have := hNp 1 (by norm_num); positivity
    calc N 0 ^ 5 ≤ _ := hmass
      _ ≤ 32 / (m * v) * N 1 ^ 3 * (C * (D ^ 2 * N 2) ^ 3) := mul_le_mul_of_nonneg_left hcubic h2
      _ = _ := by rw [hA]; ring)
  have h3 : 2 ^ 15 * 8 ^ 28 * A * N 9 ≤ 2 ^ 15 * 8 ^ 28 * A * (9 * ε) :=
    mul_le_mul_of_nonneg_left hN9 (by positivity)
  have h4 : 0 ≤ ε * (D ^ 9 * 27 * Real.exp (2 * B)) := by positivity
  have h5 : ε * S = 2 ^ 15 * 8 ^ 28 * A * (9 * ε) + ε * (D ^ 9 * 27 * Real.exp (2 * B)) + ε := by
    rw [hS]; ring
  linarith

/-- `exists_gauge_rigidity` on a ball in the metric `e^{2a x₀}δ`, `0 ≤ a`, `a (R + 1) ≤ 1/6`,
`0 < ρ ≤ R`. -/
theorem exists_gauge_rigidity_tilt {a : ℝ} (ha : 0 ≤ a) (haR : a * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 9 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 9 (f i j) x‖ ≤ ε) →
      (∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → ∀ᶠ T in atTop,
        2 * T ≤ perturbedLength (CurvedPestovNoReturn3D.contDiff_tilt a) hR T f x s) →
      (∫ x in ball (0 : E3) ρ, volDensity (CurvedPestovNoReturn3D.tilt a) f x ≤
        ∫ x in ball (0 : E3) ρ, Real.exp (3 * CurvedPestovNoReturn3D.tilt a x)) →
        ∀ i j x, f i j x = 0 :=
  exists_gauge_rigidity (CurvedPestovNoReturn3D.contDiff_tilt a) hR
    (CurvedGaugeRigidity3D.pd_tilt a) (CurvedPestovNoReturn3D.curvForm_tilt_nonpos a)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_tilt hR ha haR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR ha haR hρR) hKc hKρ

end Rigidity

end

end MathlibExt.Analysis.Scattering.LocalGaugeRigidity3D
