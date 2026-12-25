/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# Small Euclidean balls are simple for every smooth metric (BR2 J9a)

For a smooth cometric `G = g⁻¹` and a point `p` with `‖p‖ < R`, the Euclidean balls `B(p, δ)` with
`δ` small are **simple** for `g` (`isMetricSimpleOn_ball`): they are geodesically convex, every
unit geodesic leaves them in bounded time, and `exp` has no conjugate points on them. This is the
input `IsMetricSimpleOn` of the calibration `MetricChordCalibration3D` and the first variation
`MetricFirstVariation3D`, now available near every point for every metric.

## Proof
Along a unit geodesic `(x(t), ξ(t))` put `f = ‖x - p‖²` and `w = ⟪x - p, G(x) ξ⟫`. Then
`f' = 2w` and `w' = ‖G(x) ξ‖² + ⟪x - p, A⟫` with `A = d/dt (G(x) ξ)` (`velAccel`). On a compact
neighbourhood `‖G(x) ξ‖² ≥ m > 0` and `‖A‖ ≤ C`, so `w' ≥ m / 2` in `B(p, δ)` once `δ C ≤ m / 2`:
* `f` is quasi-convex, so a geodesic segment with both ends in `B(p, δ)` and inside its closure
  stays inside (`IsMetricPolarConvexOn`);
* `f(t) ≥ (m / 2) t² - 2 δ M t`, so a geodesic stays in the ball for time less than
  `T(δ) = 2 δ (2M + m + 1) / m` (`IsMetricNonTrappingOn`); in particular every covector of the
  domain of `exp_x` is small;
* `D exp_x(ξ) = ∂_ξ (lowFlow 1)(x, ξ)` is continuous in `(x, ξ)` and equals `G(p)` at `(p, 0)`, so
  it is invertible near `(p, 0)` (`MetricNoConjugatePointsOn`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-- The time derivative of the velocity `G(x) ξ` along the Hamiltonian flow:
`A(x, ξ) = DG(x)[G(x) ξ] ξ - G(x) ∂_x H(x, ξ)`. -/
noncomputable def velAccel (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : Ed d :=
  fderiv ℝ G q.1 (G q.1 q.2) q.2 - G q.1 (posGrad (metricHam G) q)

section SmallBall

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
lemma continuous_velAccel : Continuous (velAccel G) := by
  have hGc : Continuous G := hG.smooth.continuous
  have hDG : Continuous (fderiv ℝ G) := hG.smooth.continuous_fderiv (by simp)
  have hPG : Continuous (posGrad (metricHam G)) :=
    (contDiff_posGrad (n := 0) ((contDiff_metricHam hG.smooth).of_le (by simp))).continuous
  unfold velAccel
  refine (((hDG.comp continuous_fst).clm_apply ((hGc.comp continuous_fst).clm_apply
    continuous_snd)).clm_apply continuous_snd).sub ((hGc.comp continuous_fst).clm_apply hPG)

/-- **Acceleration of the velocity** along the flow, in the ball and on the band. -/
lemma hasDerivAt_metricVelocity {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {t : ℝ} (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => G (metricFlow hG hR s q).1 (metricFlow hG hR s q).2)
      (velAccel G (metricFlow hG hR t q)) t := by
  have hx := metricFlow_velocity hG hR hq ht
  have hp := metricFlow_momentum hG hR hq ht
  have hGx : HasDerivAt (fun s => G (metricFlow hG hR s q).1)
      (fderiv ℝ G (metricFlow hG hR t q).1
        (G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2)) t :=
    ((hG.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hx
  have h := hGx.clm_apply hp
  convert h using 1
  simp [velAccel, sub_eq_add_neg]

/-! ## Uniform constants near `p` -/

include hG in
/-- **Uniform constants** on a compact neighbourhood `closedBall p r₀ ⊆ closedBall 0 R` of `p`:
on the unit shell, `‖G(x) θ‖² ≥ m > 0`, `‖A(x, θ)‖ ≤ C`, `‖G(x) θ‖ ≤ M`, `‖θ‖ ≤ B`. -/
lemma exists_smallBall_constants {p : Ed d} (hp : ‖p‖ < R) :
    ∃ r₀ > 0, ∃ m > 0, ∃ C ≥ 0, ∃ M ≥ 0, ∃ B ≥ 0, ‖p‖ + r₀ ≤ R ∧
      ∀ x ∈ closedBall p r₀, ∀ θ : Ed d, metricHam G (x, θ) = 1 / 2 →
        m ≤ ⟪G x θ, G x θ⟫ ∧ ‖velAccel G (x, θ)‖ ≤ C ∧ ‖G x θ‖ ≤ M ∧ ‖θ‖ ≤ B := by
  set r₀ := (R - ‖p‖) / 2 with hr₀
  have hr₀0 : 0 < r₀ := by rw [hr₀]; linarith
  obtain ⟨B₀, hB₀⟩ := isCoerciveOn_metricHam hG R
  set B := max B₀ 0
  have hxR : ∀ x ∈ closedBall p r₀, ‖x‖ ≤ R := fun x hx => by
    have := norm_le_of_mem_closedBall hx
    have h2 : ‖x‖ ≤ ‖p‖ + dist x p := by
      calc ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
        _ = ‖p‖ + dist x p := by rw [dist_eq_norm]; ring
    linarith [mem_closedBall.1 hx]
  have hθB : ∀ x ∈ closedBall p r₀, ∀ θ : Ed d, metricHam G (x, θ) = 1 / 2 → ‖θ‖ ≤ B :=
    fun x hx θ hθ => (hB₀ (x, θ) (by linarith [hxR x hx]) (by rw [hθ]; norm_num)).trans
      (le_max_left _ _)
  set S : Set (Phase d) := (closedBall p r₀ ×ˢ closedBall (0 : Ed d) B) ∩
    {q | metricHam G q = 1 / 2}
  have hHc : Continuous (metricHam G) := (contDiff_metricHam hG.smooth).continuous
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq hHc continuous_const)
  have hmem : ∀ x ∈ closedBall p r₀, ∀ θ : Ed d, metricHam G (x, θ) = 1 / 2 → (x, θ) ∈ S :=
    fun x hx θ hθ => ⟨⟨hx, by simpa using hθB x hx θ hθ⟩, hθ⟩
  have hGc : Continuous G := hG.smooth.continuous
  have hv : Continuous fun q : Phase d => G q.1 q.2 :=
    (hGc.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn (continuous_velAccel hG).continuousOn
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hv.continuousOn
  have hpos : ∀ q ∈ S, 0 < ⟪G q.1 q.2, G q.1 q.2⟫ := by
    rintro ⟨x, θ⟩ ⟨-, hθ⟩
    have hθ0 : θ ≠ 0 := by
      rintro rfl; simp [metricHam] at hθ
    have : G x θ ≠ 0 := fun h => hθ0 (injective_cometric hG x (by rw [h, map_zero]))
    exact real_inner_self_pos.2 this
  obtain ⟨m, hm, hmS⟩ : ∃ m > 0, ∀ q ∈ S, m ≤ ⟪G q.1 q.2, G q.1 q.2⟫ := by
    by_cases hne : S.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne
        (hv.inner (𝕜 := ℝ) hv).continuousOn
      exact ⟨_, hpos q₀ hq₀, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun q hq => absurd ⟨q, hq⟩ hne⟩
  refine ⟨r₀, hr₀0, m, hm, max C₀ 0, le_max_right _ _, max M₀ 0, le_max_right _ _, B,
    le_max_right _ _, by rw [hr₀]; linarith, fun x hx θ hθ => ?_⟩
  have hq := hmem x hx θ hθ
  exact ⟨hmS _ hq, (hC₀ _ hq).trans (le_max_left _ _), (hM₀ _ hq).trans (le_max_left _ _),
    hθB x hx θ hθ⟩

/-! ## The radial quantities along a geodesic -/

/-- Along a unit geodesic in `closedBall p δ ⊆ closedBall 0 R` the radial function
`f = ⟪x - p, x - p⟫` has derivative `2 w`, `w = ⟪x - p, G(x) ξ⟫`, and `w' ≥ m - δ C`. -/
lemma radial_derivs {p : Ed d} {q : Phase d} (hq : metricHam G q = 1 / 2) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => ⟪(metricFlow hG hR s q).1 - p, (metricFlow hG hR s q).1 - p⟫)
      (2 * ⟪(metricFlow hG hR t q).1 - p,
        G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2⟫) t ∧
    HasDerivAt (fun s => ⟪(metricFlow hG hR s q).1 - p,
        G (metricFlow hG hR s q).1 (metricFlow hG hR s q).2⟫)
      (⟪G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2,
          G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2⟫ +
        ⟪(metricFlow hG hR t q).1 - p, velAccel G (metricFlow hG hR t q)⟫) t := by
  have hband : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  have hx := (metricFlow_velocity hG hR hband ht).sub_const p
  have hA := hasDerivAt_metricVelocity hG hR hband ht
  refine ⟨?_, ?_⟩
  · have h := hx.inner ℝ hx
    convert h using 1
    rw [real_inner_comm (G _ _)]; ring
  · have h := hx.inner ℝ hA
    convert h using 1
    ring

lemma monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {S : ℝ}
    (hf : ∀ t ∈ Icc 0 S, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc 0 S, 0 ≤ f' t) :
    MonotoneOn f (Icc 0 S) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt) ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact (hf s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hf s ⟨hs.1.le, hs.2.le⟩).deriv]
    exact h s ⟨hs.1.le, hs.2.le⟩

lemma inner_sub_self_lt_iff {x p : Ed d} {δ : ℝ} (hδ : 0 < δ) :
    ⟪x - p, x - p⟫ < δ ^ 2 ↔ x ∈ ball p δ := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, mem_ball, sq_lt_sq₀ dist_nonneg hδ.le]

lemma inner_sub_self_le_iff {x p : Ed d} {δ : ℝ} (hδ : 0 < δ) :
    ⟪x - p, x - p⟫ ≤ δ ^ 2 ↔ x ∈ closedBall p δ := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, mem_closedBall, sq_le_sq₀ dist_nonneg hδ.le]

/-- On the punctured domain, `exp_x(s ξ)` runs along the unit geodesic from `(x, ξ / N(ξ))`. -/
lemma flow_eq_metricExp {x ξ : Ed d} (hξ : ξ ≠ 0) {t : ℝ} (ht : t ∈ Ioc 0 (metricNorm G x ξ)) :
    (metricFlow hG hR t (x, metricDir G x ξ)).1 =
      metricExp hG hR x ((t / metricNorm G x ξ) • ξ) := by
  have hN := metricNorm_pos hG (p := x) hξ
  rw [metricExp_smul hG hR x ξ (div_pos ht.1 hN), div_mul_cancel₀ _ hN.ne']

/-! ## Convexity and exit time of a small ball -/

section Radial

variable {p : Ed d} {δ m C M : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hδC : δ * C ≤ m / 2)
  (hR' : ∀ x ∈ closedBall p δ, ‖x‖ ≤ R)
  (hK : ∀ x ∈ closedBall p δ, ∀ θ : Ed d, metricHam G (x, θ) = 1 / 2 →
    m ≤ ⟪G x θ, G x θ⟫ ∧ ‖velAccel G (x, θ)‖ ≤ C ∧ ‖G x θ‖ ≤ M)
include hδ hδC hR' hK

/-- The radial `w` grows at rate at least `m / 2` while the geodesic is in `closedBall p δ`. -/
lemma radial_w_deriv {q : Phase d} (hq : metricHam G q = 1 / 2) {t : ℝ}
    (hxt : (metricFlow hG hR t q).1 ∈ closedBall p δ) :
    HasDerivAt (fun s => ⟪(metricFlow hG hR s q).1 - p,
        G (metricFlow hG hR s q).1 (metricFlow hG hR s q).2⟫)
      (⟪G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2,
          G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2⟫ +
        ⟪(metricFlow hG hR t q).1 - p, velAccel G (metricFlow hG hR t q)⟫) t ∧
    m / 2 ≤ ⟪G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2,
          G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2⟫ +
        ⟪(metricFlow hG hR t q).1 - p, velAccel G (metricFlow hG hR t q)⟫ := by
  refine ⟨(radial_derivs hG hR (p := p) hq (hR' _ hxt)).2, ?_⟩
  have hH : metricHam G ((metricFlow hG hR t q).1, (metricFlow hG hR t q).2) = 1 / 2 := by
    rw [Prod.mk.eta, metricFlow_ham, hq]
  obtain ⟨h1, h2, -⟩ := hK _ hxt _ hH
  rw [Prod.mk.eta] at h2
  have hd : ‖(metricFlow hG hR t q).1 - p‖ ≤ δ := by
    rw [← dist_eq_norm]; exact mem_closedBall.1 hxt
  have h3 := abs_real_inner_le_norm ((metricFlow hG hR t q).1 - p)
    (velAccel G (metricFlow hG hR t q))
  have h4 : ‖(metricFlow hG hR t q).1 - p‖ * ‖velAccel G (metricFlow hG hR t q)‖ ≤ δ * C :=
    mul_le_mul hd h2 (norm_nonneg _) hδ.le
  have := neg_abs_le ⟪(metricFlow hG hR t q).1 - p, velAccel G (metricFlow hG hR t q)⟫
  linarith

include hm in
/-- **Geodesic convexity of a small ball**: a unit geodesic segment in `closedBall p δ` with both
ends in `ball p δ` lies in `ball p δ`. -/
lemma mem_ball_of_ends {q : Phase d} (hq : metricHam G q = 1 / 2) {S : ℝ}
    (hin : ∀ t ∈ Icc 0 S, (metricFlow hG hR t q).1 ∈ closedBall p δ)
    (h0 : q.1 ∈ ball p δ) (hS : (metricFlow hG hR S q).1 ∈ ball p δ) :
    ∀ t ∈ Ioo 0 S, (metricFlow hG hR t q).1 ∈ ball p δ := by
  intro t ht
  set f := fun s => ⟪(metricFlow hG hR s q).1 - p, (metricFlow hG hR s q).1 - p⟫
  set w := fun s => ⟪(metricFlow hG hR s q).1 - p,
    G (metricFlow hG hR s q).1 (metricFlow hG hR s q).2⟫
  have hf : ∀ s ∈ Icc 0 S, HasDerivAt f ((fun _ => (2 : ℝ)) s * w s) s := fun s hs =>
    (radial_derivs hG hR (p := p) hq (hR' _ (hin s hs))).1
  have hw : MonotoneOn w (Icc 0 S) :=
    monotoneOn_Icc_of_hasDerivAt (fun s hs =>
      (radial_w_deriv hG hR hδ hδC hR' hK hq (hin s hs)).1)
      (fun s hs => by
        have := (radial_w_deriv hG hR hδ hδC hR' hK hq (hin s hs)).2; linarith)
  have hq0 : (metricFlow hG hR 0 q).1 = q.1 := by rw [metricFlow_zero]
  have hf0 : f 0 < δ ^ 2 := by
    simp only [f]; rw [hq0]; exact (inner_sub_self_lt_iff hδ).2 h0
  have hfS : f S < δ ^ 2 := (inner_sub_self_lt_iff hδ).2 hS
  have := lt_of_deriv_monotone hf (fun _ _ => two_pos) hw hf0.le hfS.le (Or.inl hf0) ht
  exact (inner_sub_self_lt_iff hδ).1 this

include hm in
/-- **Exit time of a small ball**: a unit geodesic staying in `closedBall p δ` on `[0, S]` and
inside `ball p δ` at time `S` has `S < 2 δ (2M + m + 1) / m`. -/
lemma lt_exitTime {q : Phase d} (hq : metricHam G q = 1 / 2) {S : ℝ} (hS0 : 0 ≤ S)
    (hin : ∀ t ∈ Icc 0 S, (metricFlow hG hR t q).1 ∈ closedBall p δ)
    (hS : (metricFlow hG hR S q).1 ∈ ball p δ) :
    S < 2 * δ * (2 * M + m + 1) / m := by
  set f := fun s => ⟪(metricFlow hG hR s q).1 - p, (metricFlow hG hR s q).1 - p⟫
  set w := fun s => ⟪(metricFlow hG hR s q).1 - p,
    G (metricFlow hG hR s q).1 (metricFlow hG hR s q).2⟫
  have hwd := fun s (hs : s ∈ Icc 0 S) => radial_w_deriv hG hR hδ hδC hR' hK hq (hin s hs)
  -- `w s - (m / 2) s` is nondecreasing
  have hw1 : MonotoneOn (fun s => w s - m / 2 * s) (Icc 0 S) :=
    monotoneOn_Icc_of_hasDerivAt (fun s hs => ((hwd s hs).1.sub
      ((hasDerivAt_id s).const_mul (m / 2))))
      (fun s hs => by have := (hwd s hs).2; simp only [mul_one]; linarith)
  have h0mem : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS0⟩
  -- `w 0 ≥ -δ M`
  have hw0 : -(δ * M) ≤ w 0 := by
    have hx0 := hin 0 h0mem
    have hH : metricHam G ((metricFlow hG hR 0 q).1, (metricFlow hG hR 0 q).2) = 1 / 2 := by
      rw [Prod.mk.eta, metricFlow_ham, hq]
    obtain ⟨-, -, hM⟩ := hK _ hx0 _ hH
    have hd : ‖(metricFlow hG hR 0 q).1 - p‖ ≤ δ := by
      rw [← dist_eq_norm]; exact mem_closedBall.1 hx0
    have h3 := abs_real_inner_le_norm ((metricFlow hG hR 0 q).1 - p)
      (G (metricFlow hG hR 0 q).1 (metricFlow hG hR 0 q).2)
    have h4 := mul_le_mul hd hM (norm_nonneg _) hδ.le
    have := neg_abs_le (w 0)
    simp only [w] at this ⊢
    linarith
  -- `f s - (m / 2) s² + 2 δ M s` is nondecreasing
  have hh : MonotoneOn (fun s => f s - m / 2 * s ^ 2 + 2 * (δ * M) * s) (Icc 0 S) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun s hs =>
      (((radial_derivs hG hR (p := p) hq (hR' _ (hin s hs))).1.sub
        ((hasDerivAt_pow 2 s).const_mul (m / 2))).add
        ((hasDerivAt_id s).const_mul (2 * (δ * M))))) (fun s hs => ?_)
    have := hw1 h0mem hs hs.1
    simp only [mul_zero, sub_zero] at this
    simp only [mul_one, Nat.cast_ofNat]
    nlinarith
  have hfS := hh h0mem ⟨hS0, le_rfl⟩ hS0
  have hf0 : 0 ≤ f 0 := real_inner_self_nonneg
  have hfSlt : f S < δ ^ 2 := (inner_sub_self_lt_iff hδ).2 hS
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    add_zero] at hfS
  by_contra hge
  push Not at hge
  set T := 2 * δ * (2 * M + m + 1) / m
  have hM0 : 0 ≤ M := by
    have hx0 := hin 0 h0mem
    have hH : metricHam G ((metricFlow hG hR 0 q).1, (metricFlow hG hR 0 q).2) = 1 / 2 := by
      rw [Prod.mk.eta, metricFlow_ham, hq]
    exact (norm_nonneg _).trans (hK _ hx0 _ hH).2.2
  have hT : m * T = 2 * δ * (2 * M + m + 1) := by simp only [T]; field_simp
  have hlin : δ * (m + 1) ≤ m / 2 * S - 2 * (δ * M) := by nlinarith
  have hTpos : 0 < T := by positivity
  have key : 2 * δ ^ 2 ≤ S * (m / 2 * S - 2 * (δ * M)) := by
    have h1 : T * (δ * (m + 1)) ≤ S * (m / 2 * S - 2 * (δ * M)) :=
      mul_le_mul hge hlin (by positivity) hS0
    have h2 : 2 * δ ^ 2 ≤ T * (δ * (m + 1)) := by
      have : m * (T * (δ * (m + 1))) = 2 * δ ^ 2 * ((2 * M + m + 1) * (m + 1)) := by
        rw [← mul_assoc, hT]; ring
      have h5 : m ≤ (2 * M + m + 1) * (m + 1) := by nlinarith
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_left hc hm
      nlinarith [sq_nonneg δ]
    linarith
  nlinarith

omit hδ hδC hR' hK in
/-- A geodesic of the punctured domain of `exp_x` in `ball p δ` stays in `closedBall p δ`. -/
lemma mem_closedBall_of_polarDomain {x ξ : Ed d} (hx : x ∈ ball p δ)
    (hξ : ξ ∈ metricPolarDomain hG hR x (ball p δ)) :
    ∀ t ∈ Icc 0 (metricNorm G x ξ), (metricFlow hG hR t (x, metricDir G x ξ)).1 ∈ ball p δ := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h; rw [metricFlow_zero]; exact hx
  · rw [flow_eq_metricExp hG hR hξ.1 ⟨h, ht.2⟩]
    have hN := metricNorm_pos hG (p := x) hξ.1
    exact hξ.2 _ ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩

include hm in
/-- **Every covector of the domain of `exp_x` in `ball p δ` is short**: `N(ξ) < T(δ)`. -/
lemma metricNorm_lt_of_polarDomain {x ξ : Ed d} (hx : x ∈ ball p δ)
    (hξ : ξ ∈ metricPolarDomain hG hR x (ball p δ)) :
    metricNorm G x ξ < 2 * δ * (2 * M + m + 1) / m := by
  have hN := metricNorm_pos hG (p := x) hξ.1
  have hin := mem_closedBall_of_polarDomain hG hR hx hξ
  exact lt_exitTime hG hR hδ hm hδC hR' hK (metricHam_metricDir hG hξ.1) hN.le
    (fun t ht => ball_subset_closedBall (hin t ht)) (hin _ ⟨hN.le, le_rfl⟩)

include hm in
/-- **Small balls are geodesically convex.** -/
theorem isMetricPolarConvexOn_ball : IsMetricPolarConvexOn hG hR (ball p δ) := by
  intro x hx ξ hξ hseg hend s hs
  rw [closure_ball p hδ.ne'] at hseg
  have hN := metricNorm_pos hG (p := x) hξ
  set N := metricNorm G x ξ
  have hin : ∀ t ∈ Icc 0 N, (metricFlow hG hR t (x, metricDir G x ξ)).1 ∈ closedBall p δ := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; rw [metricFlow_zero]; exact ball_subset_closedBall hx
    · rw [flow_eq_metricExp hG hR hξ ⟨h, ht.2⟩]
      exact hseg _ ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, one_smul]; exact hend
  · have := mem_ball_of_ends hG hR hδ hm hδC hR' hK (metricHam_metricDir hG hξ) hin hx hend
      (s * N) ⟨mul_pos hs.1 hN, by nlinarith⟩
    rwa [flow_eq_metricExp hG hR hξ ⟨mul_pos hs.1 hN, by nlinarith⟩,
      mul_div_cancel_right₀ _ hN.ne'] at this

include hm in
/-- **Small balls are non-trapping**, with exit time `T(δ) = 2 δ (2M + m + 1) / m`. -/
theorem isMetricNonTrappingOn_ball (hM : 0 ≤ M) :
    IsMetricNonTrappingOn hG hR (ball p δ) (2 * δ * (2 * M + m + 1) / m) := by
  intro x hx θ hθ
  set T := 2 * δ * (2 * M + m + 1) / m
  have hT : 0 < T := by positivity
  by_contra hc
  push Not at hc
  have hin : ∀ t ∈ Icc 0 T, (metricFlow hG hR t (x, θ)).1 ∈ closedBall p δ := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; rw [metricFlow_zero]; exact ball_subset_closedBall hx
    · exact ball_subset_closedBall (hc t ⟨h, ht.2⟩)
  exact (lt_exitTime hG hR hδ hm hδC hR' hK hθ hT.le hin (hc T ⟨hT, le_rfl⟩)).false

end Radial

/-! ## No conjugate points on a small ball -/

/-- The time-one position of the low-energy flow, as a function of the phase point. -/
noncomputable def lowExp (z : Phase d) : Ed d := (lowFlow hG hR 1 z).1

lemma contDiff_lowExp (n : ℕ) : ContDiff ℝ n (lowExp hG hR) := by
  have h := hamFlow_contDiff (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) n
  exact contDiff_fst.comp (h.comp (contDiff_id.prodMk contDiff_const))

/-- The fibre derivative `∂_ξ lowExp (x, ξ)`. -/
noncomputable def lowExpD (z : Phase d) : Ed d →L[ℝ] Ed d :=
  (fderiv ℝ (lowExp hG hR) z).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d))

lemma continuous_lowExpD : Continuous (lowExpD hG hR) :=
  ((contDiff_lowExp hG hR 1).continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma hasFDerivAt_lowExp_right (x ξ : Ed d) :
    HasFDerivAt (fun ξ' => lowExp hG hR (x, ξ')) (lowExpD hG hR (x, ξ)) ξ :=
  ((contDiff_lowExp hG hR 1).differentiable one_ne_zero (x, ξ)).hasFDerivAt.comp ξ
    (hasFDerivAt_prodMk_right x ξ)

/-- Near a short covector `ξ` (`N(ξ) < 1/2`, unit geodesic of length `N(ξ)` provably in the ball by
the speed bound), `exp_x` is the low-energy time-one map. -/
lemma metricExp_eventuallyEq_lowExp {M₁ : ℝ}
    (hM₁ : ∀ (q : Phase d) (t : ℝ), 0 ≤ t → ‖(metricFlow hG hR t q).1 - q.1‖ ≤ M₁ * t)
    {x ξ : Ed d} (hN : metricNorm G x ξ < 1 / 2) (hxR : ‖x‖ + M₁ * metricNorm G x ξ < R) :
    metricExp hG hR x =ᶠ[𝓝 ξ] fun ξ' => lowExp hG hR (x, ξ') := by
  have hc := continuous_metricNorm (G := G) x
  have hmem : {ξ' | metricNorm G x ξ' < 1 / 2 ∧ ‖x‖ + M₁ * metricNorm G x ξ' < R} ∈ 𝓝 ξ :=
    ((isOpen_lt hc continuous_const).inter (isOpen_lt (continuous_const.add
      (continuous_const.mul hc)) continuous_const)).mem_nhds ⟨hN, hxR⟩
  filter_upwards [hmem] with ξ' hξ'
  by_cases h0 : ξ' = 0
  · subst h0; rw [metricExp_zero]; simp [lowExp, lowFlow_zero_momentum]
  refine metricExp_eq_lowFlow hG hR h0 hξ'.1.le fun s hs => ?_
  have h := hM₁ (x, metricDir G x ξ') s hs.1
  have hM₁0 : 0 ≤ M₁ := by
    have := (norm_nonneg _).trans (hM₁ (x, metricDir G x ξ') 1 zero_le_one)
    linarith
  calc ‖(metricFlow hG hR s (x, metricDir G x ξ')).1‖
      = ‖((metricFlow hG hR s (x, metricDir G x ξ')).1 - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖(metricFlow hG hR s (x, metricDir G x ξ')).1 - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ M₁ * s + ‖x‖ := by gcongr
    _ ≤ R := by nlinarith [hs.2, hξ'.2]

lemma eventually_mul_lt (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * a < b := by
  have h : Tendsto (fun δ : ℝ => δ * a) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const a
  exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds hb))

/-- **Small Euclidean balls are simple, for every smooth metric (BR2 J9a).** For `‖p‖ < R` and all
small `δ > 0`, the ball `B(p, δ)` has no conjugate points, is geodesically convex and non-trapping,
hence `IsMetricSimpleOn`. -/
theorem eventually_isMetricSimpleOn_ball {p : Ed d} (hp : ‖p‖ < R) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsMetricSimpleOn hG hR (ball p δ) ∧
      MetricNoConjugatePointsOn hG hR (ball p δ) ∧ IsMetricPolarConvexOn hG hR (ball p δ) ∧
      ∃ T, IsMetricNonTrappingOn hG hR (ball p δ) T := by
  obtain ⟨r₀, hr₀, m, hm, C, hC, M, hM, B, hB, hpr, hK₀⟩ := exists_smallBall_constants hG hp
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_metricFlow_speed_bound hG hR
  have hD0 : lowExpD hG hR (p, 0) = G p := by
    rw [← fderiv_metricExp_zero hG hR hp]
    exact ((hasFDerivAt_lowExp_right hG hR p 0).congr_of_eventuallyEq
      (metricExp_eventuallyEq_lowFlow hG hR hp)).fderiv.symm
  have hO : IsOpen (lowExpD hG hR ⁻¹'
      range ((↑) : (Ed d ≃L[ℝ] Ed d) → Ed d →L[ℝ] Ed d)) :=
    ContinuousLinearEquiv.isOpen.preimage (continuous_lowExpD hG hR)
  have hp0 : ((p, (0 : Ed d)) : Phase d) ∈ lowExpD hG hR ⁻¹'
      range ((↑) : (Ed d ≃L[ℝ] Ed d) → Ed d →L[ℝ] Ed d) :=
    ⟨cometricEquiv hG p, by rw [coe_cometricEquiv, hD0]⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hp0
  set K := 2 * (2 * M + m + 1) / m
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt C (half_pos hm),
    eventually_mul_lt 1 hε, eventually_mul_lt (K * B) hε, eventually_mul_lt K one_half_pos,
    eventually_mul_lt (1 + K * M₁) hr₀] with δ hδ h2 h3 h4 h5 h6
  have hδ : 0 < δ := hδ
  have hK0 : 0 ≤ K := by positivity
  have hδr : δ ≤ r₀ := by nlinarith [mul_nonneg hK0 hM₁0]
  have hT : 2 * δ * (2 * M + m + 1) / m = δ * K := by simp only [K]; ring
  have hR' : ∀ x ∈ closedBall p δ, ‖x‖ ≤ R := fun x hx => by
    have h1 : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
      calc ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [← dist_eq_norm] at h1
    linarith [mem_closedBall.1 hx]
  have hK : ∀ x ∈ closedBall p δ, ∀ θ : Ed d, metricHam G (x, θ) = 1 / 2 →
      m ≤ ⟪G x θ, G x θ⟫ ∧ ‖velAccel G (x, θ)‖ ≤ C ∧ ‖G x θ‖ ≤ M := fun x hx θ hθ => by
    obtain ⟨a, b, c, -⟩ := hK₀ x (closedBall_subset_closedBall hδr hx) θ hθ
    exact ⟨a, b, c⟩
  have hδC : δ * C ≤ m / 2 := h2.le
  have hconv := isMetricPolarConvexOn_ball hG hR hδ hm hδC hR' hK
  have hNT := isMetricNonTrappingOn_ball hG hR hδ hm hδC hR' hK hM
  have hconj : MetricNoConjugatePointsOn hG hR (ball p δ) := by
    intro x hx ξ hξ
    have hNlt := metricNorm_lt_of_polarDomain hG hR hδ hm hδC hR' hK hx hξ
    rw [hT] at hNlt
    have hN0 := metricNorm_pos hG (p := x) hξ.1
    have hxr : x ∈ closedBall p r₀ := closedBall_subset_closedBall hδr (ball_subset_closedBall hx)
    have hdirB : ‖metricDir G x ξ‖ ≤ B := (hK₀ x hxr _ (metricHam_metricDir hG hξ.1)).2.2.2
    have hξn : ‖ξ‖ < ε := by
      have : ‖ξ‖ = metricNorm G x ξ * ‖metricDir G x ξ‖ := by
        conv_lhs => rw [← smul_metricDir hG x ξ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN0]
      rw [this]
      calc metricNorm G x ξ * ‖metricDir G x ξ‖ ≤ δ * K * B :=
            mul_le_mul hNlt.le hdirB (norm_nonneg _) (by positivity)
        _ < ε := by linarith
    have hmemO : ((x, ξ) : Phase d) ∈ ball ((p, (0 : Ed d)) : Phase d) ε := by
      rw [mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt ((mem_ball.1 hx).trans (by linarith)) hξn
    obtain ⟨e, he⟩ := hεO hmemO
    have hxR : ‖x‖ + M₁ * metricNorm G x ξ < R := by
      have h1 : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
        calc ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [← dist_eq_norm] at h1
      have h7 := mem_ball.1 hx
      have h8 : M₁ * metricNorm G x ξ ≤ M₁ * (δ * K) := mul_le_mul_of_nonneg_left hNlt.le hM₁0
      nlinarith
    have hf := ((hasFDerivAt_lowExp_right hG hR x ξ).congr_of_eventuallyEq
      (metricExp_eventuallyEq_lowExp hG hR hM₁ (by linarith) hxR)).fderiv
    rw [hf, ← he]
    exact e.surjective
  have hsub : ball p δ ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall, dist_zero_right]; exact hR' x (ball_subset_closedBall hx)
  exact ⟨isMetricSimpleOn_of_noConjugatePoints_of_convex hG hR isOpen_ball hsub (convex_ball p δ)
    ⟨p, mem_ball_self hδ⟩ hconj hconv hNT, hconj, hconv, _, hNT⟩

end SmallBall

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
