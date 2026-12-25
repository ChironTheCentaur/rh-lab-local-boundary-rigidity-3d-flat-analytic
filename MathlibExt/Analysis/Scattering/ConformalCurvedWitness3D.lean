/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalFlatWitness3D

/-!
# Curved Conformal Metrics: Convex Balls and Non-Trapping (AH66E, rung E9)

For a smooth conformal metric `e^{2μ} I` on `ℝ^d` this file discharges two of the three
per-metric hypotheses of `mukhometov_conformal_rigidity_3D_noConjugatePoints` for **curved**
`μ`, by explicit criteria on `μ`:

* `isStrictlyConvexBoundary_ball`: the ball `{‖x‖² - r² < 0}` has a strictly convex boundary
  for `e^{2μ} I` as soon as `1 + Dμ(x) x > 0` on the sphere `‖x‖ = r`. This is exact: along a
  tangent unit-speed geodesic `(‖x‖²)'' = 2 ‖ẋ‖² (1 + Dμ(x) x)`.
* `isNonTrapping_of_small_gradient` (time made explicit in
  `isNonTrapping_of_small_gradient_explicit`): if `6 ‖x‖ ‖∇μ(x)‖ ≤ 1` and `|μ| ≤ M` on the ball
  containing `Q_L`, the flow is non-trapping on `Q_L` (with an explicit time). Along a
  unit-speed geodesic, `(‖x‖²)'' ≥ 2 ‖ẋ‖² (1 - 3 ‖x‖ ‖∇μ‖) ≥ e^{-2M} > 0`, so `‖x‖²` grows
  quadratically and leaves the cube.
* `bowlFactor ε x = ε ‖x‖²`, `0 ≤ ε ≤ 1 / (12 B²)`, satisfies both criteria
  (`bowl_isStrictlyConvexBoundary`, `bowl_isNonTrapping`), and its geodesics bend
  (`bowl_geodesic_curved`: the geodesic through `a e₀` with velocity `⟂` has acceleration
  `2 ε ‖v‖² a e₀ ≠ 0`).
* `mukhometov_conformal_rigidity_3D_curved_ball`: Mukhometov on the 3D cube for two metrics
  each satisfying the two criteria above on a ball, with **only** `NoConjugatePointsOn` left as a
  hypothesis on each side.

`NoConjugatePointsOn` for curved `μ` is the remaining input here; for the bowl it is proved in
`ConformalNoConjugateSmall3D` (E9c).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

section Curved

variable {d : ℕ}

/-- Inner product of the position with the spray acceleration. -/
lemma inner_spray_acc (μ : Ed d → ℝ) (x v : Ed d) :
    ⟪x, (conformalSpray μ (x, v)).2⟫ =
      (-2 * fderiv ℝ μ x v) * ⟪x, v⟫ + ‖v‖ ^ 2 * fderiv ℝ μ x x := by
  simp only [conformalSpray, inner_add_right, inner_smul_right]
  rw [real_inner_comm (gradient μ x) x, inner_gradient]

/-- **E9a: strict convexity of a ball for a curved conformal metric.** The boundary of
`{‖x‖² - r² < 0}` is strictly convex for `e^{2μ} I` when `1 + Dμ(x) x > 0` on `‖x‖² = r²`. -/
theorem isStrictlyConvexBoundary_ball {μ : Ed d → ℝ} (R r : ℝ)
    (hμr : ∀ x : Ed d, ‖x‖ ^ 2 = r ^ 2 → -1 < fderiv ℝ μ x x) :
    IsStrictlyConvexBoundary μ R (fun x => ‖x‖ ^ 2 - r ^ 2) := by
  intro q hq _ hρ hdρ
  have hd1 : fderiv ℝ (fun x : Ed d => ‖x‖ ^ 2 - r ^ 2) = fun x => 2 • innerSL ℝ x := by
    funext x
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const _).fderiv
  have hL : HasFDerivAt (fun y : Ed d => innerSL ℝ y) (innerSL ℝ) q.1 := (innerSL ℝ).hasFDerivAt
  have hd2 := (hL.const_smul (2 : ℕ)).fderiv
  have hfun : (fun x : Ed d => 2 • innerSL ℝ x) = (2 • fun y : Ed d => innerSL ℝ y) := rfl
  have hv : q.2 ≠ 0 := by
    rintro h; simp [conformalEnergy, h] at hq
  have hvn : 0 < ‖q.2‖ ^ 2 := by positivity
  rw [hd1] at hdρ
  have htan : ⟪q.1, q.2⟫ = 0 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply] at hdρ
    linarith
  have hsph : ‖q.1‖ ^ 2 = r ^ 2 := by simp only at hρ; linarith
  have hacc : ⟪q.1, (conformalSpray μ q).2⟫ = _ := inner_spray_acc μ q.1 q.2
  rw [htan, mul_zero, zero_add] at hacc
  rw [hd1, hfun, hd2]
  simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hacc]
  have := hμr q.1 hsph
  nlinarith

/-- `‖v‖ = e^{-μ(x)}` on the unit shell. -/
lemma norm_eq_exp_neg_of_energy {μ : Ed d → ℝ} {x v : Ed d}
    (h : Real.exp (2 * μ x) * ‖v‖ ^ 2 = 1) : ‖v‖ = Real.exp (-μ x) := by
  have he : Real.exp (2 * μ x) = Real.exp (μ x) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : (Real.exp (μ x) * ‖v‖) ^ 2 = 1 := by rw [mul_pow, ← he, h]
  have h2 : Real.exp (μ x) * ‖v‖ = 1 := by
    have := mul_nonneg (Real.exp_pos (μ x)).le (norm_nonneg v)
    nlinarith
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h2)

/-- **E9b: non-trapping for a small gradient.** If `6 ‖x‖ ‖∇μ(x)‖ ≤ 1` and `|μ(x)| ≤ M` on
`closedBall 0 (√d L / 2)`, which `closedBall 0 R` contains, every unit-speed geodesic from the
closed cube `Q_L` leaves the open cube by an explicit time. -/
theorem isNonTrapping_of_small_gradient_explicit (hd : 0 < d) {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) {L M : ℝ}
    (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hgrad : ∀ x : Ed d, ‖x‖ ≤ Real.sqrt d * (L / 2) → 6 * (‖x‖ * ‖gradient μ x‖) ≤ 1)
    (hM : ∀ x : Ed d, ‖x‖ ≤ Real.sqrt d * (L / 2) → |μ x| ≤ M) :
    IsNonTrapping hμ hR L (2 * (2 * (Real.sqrt d * (L / 2)) * Real.exp M +
      Real.sqrt d * (L / 2) + 1) / Real.exp (-2 * M)) := by
  set B := Real.sqrt d * (L / 2) with hB
  set c := Real.exp (-2 * M) with hc
  set A := 2 * B * Real.exp M with hA
  intro q hq hE
  have hq0 := norm_le_of_mem_closure_openCube hd hq
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM q.1 hq0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hq0
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by rw [hc]; exact Real.exp_le_one_iff.2 (by linarith)
  have hA0 : 0 ≤ A := by positivity
  set T := 2 * (A + B + 1) / c with hT
  have hT0 : 0 ≤ T := by positivity
  have hTB : B ≤ T := by
    rw [hT, le_div_iff₀ hc0]; nlinarith
  by_contra hcon
  push Not at hcon
  have hin : ∀ t ∈ Icc 0 T, ‖(conformalGeodesicFlow hμ hR t q).1‖ < B := fun t ht =>
    norm_lt_of_mem_openCube hd (by simpa using hcon t ht)
  set X : ℝ → Ed d := fun t => (conformalGeodesicFlow hμ hR t q).1 with hXdef
  set V : ℝ → Ed d := fun t => (conformalGeodesicFlow hμ hR t q).2 with hVdef
  have hgeo : ∀ t ∈ Icc 0 T, HasDerivAt X (V t) t ∧
      HasDerivAt V (conformalSpray μ (X t, V t)).2 t ∧
      Real.exp (2 * μ (X t)) * ‖V t‖ ^ 2 = 1 := fun t ht => by
    obtain ⟨-, h1, h2, h3⟩ :=
      conformalGeodesicFlow_isGeodesic hμ hR hE ((hin t ht).le.trans hLR)
    exact ⟨h1, h2, h3⟩
  -- second derivative of `‖X‖²` is at least `c`
  set g : ℝ → ℝ := fun t => 2 * ⟪X t, V t⟫ with hgdef
  set g' : ℝ → ℝ := fun t => 2 * (⟪X t, (conformalSpray μ (X t, V t)).2⟫ + ⟪V t, V t⟫)
    with hg'def
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hgeo t ht
    exact ((h1.inner ℝ h2).const_mul 2)
  have hg'c : ∀ t ∈ Icc 0 T, c ≤ g' t := fun t ht => by
    obtain ⟨-, -, h3⟩ := hgeo t ht
    have hXB := (hin t ht).le
    have hsm := hgrad (X t) hXB
    have hacc := inner_spray_acc μ (X t) (V t)
    have hVn := norm_eq_exp_neg_of_energy h3
    have hVc : c ≤ ‖V t‖ ^ 2 := by
      rw [hVn, ← Real.exp_nat_mul, hc]
      apply Real.exp_le_exp.2
      have := abs_le.1 (hM (X t) hXB)
      push_cast; linarith
    have ha : |fderiv ℝ μ (X t) (V t)| ≤ ‖gradient μ (X t)‖ * ‖V t‖ := by
      rw [← inner_gradient]; exact abs_real_inner_le_norm _ _
    have hb : |fderiv ℝ μ (X t) (X t)| ≤ ‖X t‖ * ‖gradient μ (X t)‖ := by
      rw [← inner_gradient, mul_comm]; exact abs_real_inner_le_norm _ _
    have hxv : |⟪X t, V t⟫| ≤ ‖X t‖ * ‖V t‖ := abs_real_inner_le_norm _ _
    have h1 : |fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫| ≤
        ‖gradient μ (X t)‖ * ‖V t‖ * (‖X t‖ * ‖V t‖) := by
      rw [abs_mul]; exact mul_le_mul ha hxv (abs_nonneg _) (by positivity)
    have h1' := neg_abs_le (fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫)
    have hb' := neg_abs_le (fderiv ℝ μ (X t) (X t))
    have hV2 : 0 ≤ ‖V t‖ ^ 2 := sq_nonneg _
    have hP : ‖X t‖ * ‖gradient μ (X t)‖ ≤ 1 / 6 := by linarith
    have hprod : ‖V t‖ ^ 2 * fderiv ℝ μ (X t) (X t) ≥ -(‖V t‖ ^ 2 * (1 / 6)) := by
      have : -(1 / 6 : ℝ) ≤ fderiv ℝ μ (X t) (X t) := by linarith
      nlinarith
    have hup : fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫ ≤ ‖V t‖ ^ 2 * (1 / 6) := by
      have e : ‖gradient μ (X t)‖ * ‖V t‖ * (‖X t‖ * ‖V t‖) =
          (‖X t‖ * ‖gradient μ (X t)‖) * ‖V t‖ ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hP hV2
      linarith [le_abs_self (fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫)]
    simp only [hg'def, real_inner_self_eq_norm_sq]
    rw [hacc]
    have e2 : -2 * fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫ =
        -2 * (fderiv ℝ μ (X t) (V t) * ⟪X t, V t⟫) := by ring
    rw [e2]
    linarith
  -- `g - c t` is monotone on `[0, T]`
  have hcont : ∀ {F F' : ℝ → ℝ}, (∀ t ∈ Icc 0 T, HasDerivAt F (F' t) t) →
      ContinuousOn F (Icc 0 T) := fun hF t ht => (hF t ht).continuousAt.continuousWithinAt
  have hk : MonotoneOn (fun t => g t - c * t) (Icc 0 T) := by
    have hkd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => g t - c * t) (g' t - c) t := fun t ht => by
      exact ((hg t ht).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hcont hkd)
      (fun t ht => (hkd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    linarith [hg'c t (interior_subset ht)]
  -- `‖X‖² - g 0 t - c t² / 2` is monotone on `[0, T]`
  have hf : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => ⟪X t, X t⟫ - g 0 * t - c * t ^ 2 / 2)
      (g t - g 0 - c * t) t := fun t ht => by
    obtain ⟨h1, -, -⟩ := hgeo t ht
    have := ((h1.inner ℝ h1).sub ((hasDerivAt_id' t).const_mul (g 0))).sub
      (((hasDerivAt_pow 2 t).const_mul c).div_const 2)
    refine this.congr_deriv ?_
    simp only [hgdef, real_inner_comm (V t) (X t)]
    push_cast; ring
  have hh : MonotoneOn (fun t => ⟪X t, X t⟫ - g 0 * t - c * t ^ 2 / 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hcont hf)
      (fun t ht => (hf t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
    have := hk h0 (interior_subset ht) (interior_subset ht).1
    simp only at this
    linarith
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hTm : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have hmono := hh h0 hTm hT0
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at hmono
  -- bounds at the ends
  have hXT : ⟪X T, X T⟫ < B ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_lt_pow_left₀ (hin T hTm) (norm_nonneg _) two_ne_zero
  have hX0 : 0 ≤ ⟪X 0, X 0⟫ := real_inner_self_nonneg
  have hg0 : -A ≤ g 0 := by
    obtain ⟨-, -, h3⟩ := hgeo 0 h0
    have hVn := norm_eq_exp_neg_of_energy h3
    have hX0B : ‖X 0‖ ≤ B := (hin 0 h0).le
    have hV0 : ‖V 0‖ ≤ Real.exp M := by
      rw [hVn]; apply Real.exp_le_exp.2
      have := abs_le.1 (hM (X 0) hX0B); linarith
    have := neg_abs_le ⟪X 0, V 0⟫
    have hxv : |⟪X 0, V 0⟫| ≤ ‖X 0‖ * ‖V 0‖ := abs_real_inner_le_norm _ _
    have : ‖X 0‖ * ‖V 0‖ ≤ B * Real.exp M :=
      mul_le_mul hX0B hV0 (norm_nonneg _) hB0
    simp only [hgdef, hA]; linarith
  have hcT : c * T = 2 * (A + B + 1) := by rw [hT]; field_simp
  -- `B² > ‖X T‖² ≥ g 0 T + c T² / 2 ≥ T (B + 1) ≥ B²`
  have : c * T ^ 2 / 2 = T * (A + B + 1) := by rw [sq, ← mul_assoc, hcT]; ring
  nlinarith [mul_le_mul_of_nonneg_left hg0 hT0]

/-- **E9b: non-trapping for a small gradient** (existential form). -/
theorem isNonTrapping_of_small_gradient (hd : 0 < d) {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) {L M : ℝ}
    (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hgrad : ∀ x : Ed d, ‖x‖ ≤ Real.sqrt d * (L / 2) → 6 * (‖x‖ * ‖gradient μ x‖) ≤ 1)
    (hM : ∀ x : Ed d, ‖x‖ ≤ Real.sqrt d * (L / 2) → |μ x| ≤ M) :
    ∃ T, IsNonTrapping hμ hR L T :=
  ⟨_, isNonTrapping_of_small_gradient_explicit hd hμ hR hLR hgrad hM⟩

end Curved

/-! ## The bowl metric `μ(x) = ε ‖x‖²` -/

/-- The bowl conformal factor `μ(x) = ε ‖x‖²`. -/
noncomputable def bowlFactor {d : ℕ} (ε : ℝ) : Ed d → ℝ := fun x => ε * ‖x‖ ^ 2

lemma contDiff_bowlFactor {d : ℕ} (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bowlFactor (d := d) ε) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

lemma fderiv_bowlFactor {d : ℕ} (ε : ℝ) (x v : Ed d) :
    fderiv ℝ (bowlFactor ε) x v = 2 * ε * ⟪x, v⟫ := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ε).fderiv
  rw [show bowlFactor (d := d) ε = fun x => ε * ‖x‖ ^ 2 from rfl, h]
  simp only [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    Pi.mul_apply, Pi.ofNat_apply]
  rw [innerSL_apply_apply]
  ring

lemma gradient_bowlFactor {d : ℕ} (ε : ℝ) (x : Ed d) :
    gradient (bowlFactor ε) x = (2 * ε) • x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, fderiv_bowlFactor, inner_smul_left]
  simp

/-- **The bowl ball is strictly convex** for every `ε ≥ 0` and every radius. -/
theorem bowl_isStrictlyConvexBoundary {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (R r : ℝ) :
    IsStrictlyConvexBoundary (bowlFactor (d := d) ε) R (fun x => ‖x‖ ^ 2 - r ^ 2) :=
  isStrictlyConvexBoundary_ball R r fun x _ => by
    rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]
    have := sq_nonneg ‖x‖
    nlinarith

/-- **The bowl metric is non-trapping** on `Q_L` when `0 ≤ ε ≤ 1 / (12 B²)`,
`B = √d L / 2 ≤ R`. -/
theorem bowl_isNonTrapping {d : ℕ} (hd : 0 < d) {ε R L : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hεB : 12 * ε * (Real.sqrt d * (L / 2)) ^ 2 ≤ 1) :
    ∃ T, IsNonTrapping (contDiff_bowlFactor (d := d) ε) hR L T := by
  refine isNonTrapping_of_small_gradient hd _ hR hLR (fun x hx => ?_)
    (M := ε * (Real.sqrt d * (L / 2)) ^ 2) (fun x hx => ?_)
  · rw [gradient_bowlFactor, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h0 := norm_nonneg x
    have : ‖x‖ ^ 2 ≤ (Real.sqrt d * (L / 2)) ^ 2 := pow_le_pow_left₀ h0 hx 2
    nlinarith
  · rw [bowlFactor, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hε

/-- **The bowl metric is curved:** for `ε ≠ 0`, `a ≠ 0` and `v ⟂ x = a e₀` on the unit shell,
the geodesic acceleration at `x` is `2 ε ‖v‖² x ≠ 0`, so geodesics are not straight lines. -/
theorem bowl_geodesic_curved {ε a : ℝ} (hε : ε ≠ 0) (ha : a ≠ 0) {v : Ed 3}
    (hv : v ≠ 0) (hperp : ⟪EuclideanSpace.single (0 : Fin 3) a, v⟫ = 0) :
    (conformalSpray (bowlFactor ε) (EuclideanSpace.single (0 : Fin 3) a, v)).2 =
        (2 * ε * ‖v‖ ^ 2) • EuclideanSpace.single (0 : Fin 3) a ∧
      (2 * ε * ‖v‖ ^ 2) • EuclideanSpace.single (0 : Fin 3) a ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [conformalSpray, fderiv_bowlFactor, hperp, mul_zero, zero_smul, zero_add,
      gradient_bowlFactor, smul_smul]
    congr 1; ring
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine smul_ne_zero (by positivity) ?_
    simpa using ha

/-! ## Mukhometov for curved balls: only `NoConjugatePointsOn` left -/

/-- **Mukhometov on the 3D cube for curved metrics on balls (E9).** Two smooth conformal metrics
`e^{2μᵢ} I` with equal boundary distances on `∂Q_L` coincide on the closed cube, provided each
satisfies on `B = √3 L'' / 2`: `6 ‖x‖ ‖∇μᵢ(x)‖ ≤ 1` and `|μᵢ| ≤ Mᵢ` (non-trapping),
`1 + Dμᵢ(x) x > 0` on the sphere of radius `L'' / 2` (strictly convex ball), and has no conjugate
points on that ball. Convexity and non-trapping are proved, not assumed. -/
theorem mukhometov_conformal_rigidity_3D_curved_ball {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R) {M₁ M₂ : ℝ}
    (hg₁ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ₁ x‖) ≤ 1)
    (hg₂ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ₂ x‖) ≤ 1)
    (hM₁ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ₁ x| ≤ M₁)
    (hM₂ : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ₂ x| ≤ M₂)
    (hc₁ : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ₁ x x)
    (hc₂ : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ₂ x x)
    (hconj₁ : NoConjugatePointsOn hμ₁ hR (ball 0 (L'' / 2)))
    (hconj₂ : NoConjugatePointsOn hμ₂ hR (ball 0 (L'' / 2)))
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∀ x ∈ closure (openCube 3 L), μ₁ x = μ₂ x := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL' : 0 < L' := hL.trans hLL
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  have hL'L'' : L' ≤ L'' := by nlinarith [mul_nonneg (sub_nonneg.2 hs3) hL'.le]
  obtain ⟨T₁, hNT₁⟩ := isNonTrapping_of_small_gradient (by norm_num) hμ₁ hR (L := L'')
    (by exact_mod_cast hRL) (by exact_mod_cast hg₁) (by exact_mod_cast hM₁)
  obtain ⟨T₂, hNT₂⟩ := isNonTrapping_of_small_gradient (by norm_num) hμ₂ hR (L := L'')
    (by exact_mod_cast hRL) (by exact_mod_cast hg₂) (by exact_mod_cast hM₂)
  have hUρ := ball_eq_setOf_sq_sub_sq_neg (d := 3) (r := L'' / 2) (by linarith)
  have hK : closure (openCube 3 L') ⊆ ball (0 : Ed 3) (L'' / 2) :=
    closure_openCube_subset_ball (by linarith)
  exact mukhometov_conformal_rigidity_3D_noConjugatePoints hμ₁ hμ₂ hR hL hLL hL'L'' hRL
    hNT₁ hNT₂ (contDiff_sq_sub_sq _) (contDiff_sq_sub_sq _) hUρ hUρ (convex_ball _ _)
    (convex_ball _ _) hK hK ball_subset_openCube ball_subset_openCube
    (isStrictlyConvexBoundary_ball R _ hc₁) (isStrictlyConvexBoundary_ball R _ hc₂)
    hconj₁ hconj₂ hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
