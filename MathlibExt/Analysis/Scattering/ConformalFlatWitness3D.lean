/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalSimpleFromConvex3D

/-!
# The Flat End-to-End Witness for Mukhometov 3D (AH66E, rung E8)

Every hypothesis that the capstone `mukhometov_conformal_rigidity_3D_noConjugatePoints` asks of
one metric is discharged here for the Euclidean metric `μ = 0` on a ball `U = ball 0 r`:

* `flat_expPolar_eq`: for `μ = 0`, `exp_p(w) = p + w` while `‖p‖ + ‖w‖ ≤ R`;
* `noConjugatePointsOn_flat`: the flat metric has no conjugate points on any `U ⊆ ball 0 r`
  with `3 r ≤ R` (`D exp_p = id`);
* `ball_eq_setOf_sq_sub_sq_neg`: `ball 0 r = {‖x‖² - r² < 0}`, so the ball has the `C²`
  defining function of `isStrictlyConvexBoundary_flat_ball`;
* `closure_openCube_subset_ball`, `ball_subset_openCube`: the cube/ball sandwich
  `closure Q_{L'} ⊆ ball 0 (L''/2) ⊆ Q_{L''}` when `√3 L' < L''`.

The end-to-end result `mukhometov_conformal_rigidity_3D_flat_ball` then reads: a smooth
conformal metric on `ℝ³` that satisfies the capstone's hypotheses and has the **Euclidean**
boundary distances on `∂Q_L` is Euclidean on the closed cube. `flat_ball_isRigidityInstance`
checks that the flat metric itself meets every hypothesis of the second slot, so the theorem is
not vacuous.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

section FlatExp

variable {d : ℕ} {R : ℝ} (hR : 0 < R)

/-- **Flat exponential map.** For `μ = 0`, `exp_p(w) = p + w` as long as the segment stays in
`closedBall 0 R`, which `‖p‖ + ‖w‖ ≤ R` guarantees. -/
theorem flat_expPolar_eq {p w : Ed d} (hw : w ≠ 0) (hpw : ‖p‖ + ‖w‖ ≤ R) :
    expPolar (d := d) ConformalGeodesicFlow3D.contDiff_zero_fun hR p w = p + w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hrad : polarRadius (fun _ : Ed d => (0 : ℝ)) p w = ‖w‖ := by
    simp [polarRadius]
  have hdir : polarDir (fun _ : Ed d => (0 : ℝ)) p w = ‖w‖⁻¹ • w := by
    simp [polarDir, polarRadius]
  have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hline : ∀ s ∈ Icc 0 ‖w‖, ‖p + s • (‖w‖⁻¹ • w)‖ ≤ R := fun s hs => by
    calc ‖p + s • (‖w‖⁻¹ • w)‖ ≤ ‖p‖ + ‖s • (‖w‖⁻¹ • w)‖ := norm_add_le _ _
      _ = ‖p‖ + s := by rw [norm_smul, hunit, mul_one, Real.norm_of_nonneg hs.1]
      _ ≤ R := by linarith [hs.2]
  have h := conformalGeodesicFlow_flat (x := p) hR hunit hline ‖w‖ ⟨hn.le, le_rfl⟩
  rw [expPolar, hrad, hdir, h, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- **No conjugate points for the flat metric** on any `U ⊆ ball 0 r` with `3 r ≤ R`:
`exp_p` is `w ↦ p + w` near every point of its domain, so `D exp_p(v) = id`. -/
theorem noConjugatePointsOn_flat {U : Set (Ed d)} {r : ℝ} (hU : U ⊆ ball 0 r)
    (hr : 3 * r ≤ R) :
    NoConjugatePointsOn (d := d) ConformalGeodesicFlow3D.contDiff_zero_fun hR U := by
  intro p hp v hv
  have hpr : ‖p‖ < r := mem_ball_zero_iff.1 (hU hp)
  have hv0 : v ≠ 0 := hv.1
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- the domain only contains vectors shorter than `2 r`
  have hvr : ‖v‖ < 2 * r := by
    by_contra hge
    push Not at hge
    have hr0 : 0 < r := (norm_nonneg p).trans_lt hpr
    set s : ℝ := 2 * r / ‖v‖ with hs
    have hs0 : 0 < s := div_pos (by linarith) hvn
    have hs1 : s ≤ 1 := (div_le_one hvn).2 hge
    have hsv : ‖s • v‖ = 2 * r := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hvn.ne']
    have hsv0 : s • v ≠ 0 := smul_ne_zero hs0.ne' hv0
    have hin := hU (hv.2 s ⟨hs0, hs1⟩)
    rw [flat_expPolar_eq hR hsv0 (by rw [hsv]; linarith), mem_ball_zero_iff] at hin
    have := norm_sub_norm_le (s • v) (-p)
    rw [sub_neg_eq_add, norm_neg, add_comm, hsv] at this
    linarith
  have hopen : IsOpen {w : Ed d | w ≠ 0 ∧ ‖p‖ + ‖w‖ < R} :=
    isOpen_ne.inter (isOpen_lt (continuous_const.add continuous_norm) continuous_const)
  have hev : expPolar (d := d) ConformalGeodesicFlow3D.contDiff_zero_fun hR p =ᶠ[𝓝 v]
      fun w => p + w :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hv0, by linarith⟩)
      fun w hw => flat_expPolar_eq hR hw.1 hw.2.le
  rw [hev.fderiv_eq, fderiv_const_add, fderiv_fun_id]
  exact fun b => ⟨b, rfl⟩

end FlatExp

/-! ## The ball as a sublevel set, and the cube/ball sandwich -/

lemma ball_eq_setOf_sq_sub_sq_neg {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ball (0 : Ed d) r = {x | ‖x‖ ^ 2 - r ^ 2 < 0} := by
  ext x
  rw [mem_ball_zero_iff, mem_ofPred_eq, sub_neg]
  constructor
  · intro h; exact pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero
  · intro h; exact lt_of_pow_lt_pow_left₀ 2 hr h

lemma contDiff_sq_sub_sq {d : ℕ} (r : ℝ) : ContDiff ℝ 2 (fun x : Ed d => ‖x‖ ^ 2 - r ^ 2) :=
  (contDiff_norm_sq ℝ).sub contDiff_const

lemma closure_openCube_subset_ball {L r : ℝ} (hL : Real.sqrt 3 * (L / 2) < r) :
    closure (openCube 3 L) ⊆ ball (0 : Ed 3) r := fun x hx => by
  rw [mem_ball_zero_iff]
  have := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) hx
  push_cast at this
  linarith

lemma ball_subset_openCube {d : ℕ} {L : ℝ} : ball (0 : Ed d) (L / 2) ⊆ openCube d L :=
  fun x hx i => by
    rw [mem_ball_zero_iff] at hx
    have : |x i| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
    linarith

/-! ## E8: the end-to-end flat witness -/

/-- **The flat metric meets every hypothesis of one slot of the capstone** on the ball
`U = ball 0 (L''/2)` with defining function `‖x‖² - (L''/2)²`, when `L < L'`, `√3 L' < L''`
and `3 √3 L'' / 2 ≤ R`. Each conjunct is one hypothesis of
`mukhometov_conformal_rigidity_3D_noConjugatePoints`, in its order. -/
theorem flat_ball_isRigidityInstance {R : ℝ} (hR : 0 < R) {L' L'' : ℝ}
    (hL' : 0 < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : 3 * Real.sqrt 3 * L'' / 2 ≤ R) :
    IsNonTrapping (d := 3) ConformalGeodesicFlow3D.contDiff_zero_fun hR L'' (Real.sqrt 3 * L'') ∧
    ContDiff ℝ 2 (fun x : Ed 3 => ‖x‖ ^ 2 - (L'' / 2) ^ 2) ∧
    ball (0 : Ed 3) (L'' / 2) = {x | ‖x‖ ^ 2 - (L'' / 2) ^ 2 < 0} ∧
    Convex ℝ (ball (0 : Ed 3) (L'' / 2)) ∧
    closure (openCube 3 L') ⊆ ball (0 : Ed 3) (L'' / 2) ∧
    ball (0 : Ed 3) (L'' / 2) ⊆ openCube 3 L'' ∧
    IsStrictlyConvexBoundary (fun _ : Ed 3 => (0 : ℝ)) R (fun x => ‖x‖ ^ 2 - (L'' / 2) ^ 2) ∧
    NoConjugatePointsOn (d := 3) ConformalGeodesicFlow3D.contDiff_zero_fun hR
      (ball 0 (L'' / 2)) := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hL'.le) hL'L
  refine ⟨isNonTrapping_flat (by norm_num) hR hRL, contDiff_sq_sub_sq _,
    ball_eq_setOf_sq_sub_sq_neg (by linarith), convex_ball _ _,
    closure_openCube_subset_ball (by linarith), ball_subset_openCube,
    isStrictlyConvexBoundary_flat_ball R _,
    noConjugatePointsOn_flat hR subset_rfl ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hs3) hL''.le]

/-- **Flat end-to-end Mukhometov (E8).** Let `e^{2μ} I` be a smooth conformal metric on `ℝ³`,
with no conjugate points on an open convex `U = {ρ < 0}`, `closure Q_{L'} ⊆ U ⊆ Q_{L''}`, whose
boundary is strictly convex for it, non-trapping on `Q_{L''}`. If its distances between points
of `∂Q_L` are the **Euclidean** ones, then `μ = 0` on the closed cube. Every hypothesis on the
Euclidean side is proved (`flat_ball_isRigidityInstance`), none is assumed. -/
theorem mukhometov_conformal_rigidity_3D_flat_ball {μ : Ed 3 → ℝ}
    (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : Real.sqrt 3 * L' < L'')
    (hRL : 3 * Real.sqrt 3 * L'' / 2 ≤ R) {T : ℝ} (hNT : IsNonTrapping hμ hR L'' T)
    {ρ : Ed 3 → ℝ} (hρ : ContDiff ℝ 2 ρ) {U : Set (Ed 3)} (hUρ : U = {x | ρ x < 0})
    (hUc : Convex ℝ U) (hK : closure (openCube 3 L') ⊆ U) (hUL : U ⊆ openCube 3 L'')
    (hcvx : IsStrictlyConvexBoundary μ R ρ) (hconj : NoConjugatePointsOn hμ hR U)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric (fun _ : Ed 3 => (0 : ℝ))) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = 0 := by
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL'L'' : L' ≤ L'' := by nlinarith [mul_nonneg (sub_nonneg.2 hs3) (hL.trans hLL).le]
  obtain ⟨hNT₀, hρ₀, hUρ₀, hUc₀, hK₀, hUL₀, hcvx₀, hconj₀⟩ :=
    flat_ball_isRigidityInstance hR (hL.trans hLL) hL'L hRL
  have hLR : Real.sqrt 3 * (L'' / 2) ≤ R := by
    have : 0 ≤ Real.sqrt 3 * L'' :=
      mul_nonneg (Real.sqrt_nonneg _) ((hL.trans hLL).le.trans hL'L'')
    linarith
  exact mukhometov_conformal_rigidity_3D_noConjugatePoints hμ
    ConformalGeodesicFlow3D.contDiff_zero_fun hR hL hLL hL'L'' hLR hNT hNT₀ hρ hρ₀ hUρ hUρ₀ hUc hUc₀
    hK hK₀ hUL hUL₀ hcvx hcvx₀ hconj hconj₀ hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
