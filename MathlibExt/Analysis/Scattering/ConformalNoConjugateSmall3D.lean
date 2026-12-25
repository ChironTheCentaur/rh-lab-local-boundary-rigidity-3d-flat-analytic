/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalCurvedWitness3D

/-!
# No Conjugate Points for Small Curved Conformal Metrics (AH66E, rung E9c)

The bowl metric `e^{2μ} I`, `μ(x) = ε ‖x‖²`, has **no conjugate points** on the ball
`ball 0 (L'' / 2)` for small explicit `ε ≥ 0`, so it is a curved witness of Mukhometov's
theorem on the 3D cube with no hypothesis left on its side.

Route: write `b = N c + n θ` (`N = N(v)`, `θ = v / N`, `c = Dθ(v) b ⟂ θ`, `n = DN(v) b`), so
`D exp_p(v) b = Y_x(N) + n ẋ(N)` with `Y(t) = Dφ_t(p, θ)(0, c)` the Jacobi field. Along the
geodesic the cut-off field is the spray, `Y' = DS(φ_t) Y` with `DS = [[0, I], [A, B]]`,
`‖A‖ ≤ 6 ε`, `‖B‖ ≤ 12 ε r`. A bootstrap gives `‖Y_x(N) - N c‖ ≤ N ‖c‖ / 2`, the base velocity
drifts by `≤ 6 ε r N ≤ ‖θ‖ / 2`, and these force `b = 0` when `D exp_p(v) b = 0`. Injective
gives onto in finite dimension. `N` is bounded by the explicit non-trapping time of E9b.

## Main results
* `jacobi_bootstrap`: if `X' = V`, `‖V'‖ ≤ a ‖X‖ + b ‖V‖` on `[0, N]`, `X 0 = 0`, `V 0 = c` and
  `k = a N² + b N < 1`, then `‖V t - c‖ ≤ k / (1 - k) ‖c‖` and `‖X t - t c‖ ≤ t k / (1 - k) ‖c‖`.
  (A sup bootstrap with the mean value inequality; no exponential appears.)
* `hasDerivAt_fderiv_flow`, `hasDerivAt_jacobi`: the variational equation at every time.
* `fderiv_cutoffField_eq_spray`: on the open band the cut-off field has the spray's derivative.
* `fderiv_conformalSpray_bowl_apply`, `norm_bowl_acc_le`, `norm_fderiv_bowl_snd_le`: the bowl
  spray derivative and its block bounds.
* `bowl_noConjugatePointsOn`: no conjugate points on `ball 0 r` given non-trapping by time `T`,
  `ε (6 T² + 12 r T) ≤ 1/3`, `24 ε r T ≤ 1`, `ε r² ≤ 1/2`.
* `bowl_noConjugatePointsOn_ball`: in 3D, for `0 ≤ ε`, `400 ε (5 B + 1)² ≤ 1`, `B = √3 L'' / 2 ≤ R`.
* `mukhometov_conformal_rigidity_3D_bowl`: a conformal metric meeting the E9 criteria with the
  bowl's boundary distances on `∂Q_L` IS the bowl on the closed cube; nothing is assumed about
  the bowl.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

open Real Metric Set Filter _root_.Topology Function

section Bootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bootstrap for the Jacobi equation.** If `X' = V`, `‖V'‖ ≤ a ‖X‖ + b ‖V‖` on `[0, N]`,
`X 0 = 0`, `V 0 = c` and `k = a N² + b N < 1`, then `V` stays within `k / (1 - k) ‖c‖` of `c`
and `X t` within `t k / (1 - k) ‖c‖` of `t c`. -/
theorem jacobi_bootstrap {X V g : ℝ → E} {a b N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hX : ∀ t ∈ Icc 0 N, HasDerivAt X (V t) t) (hV : ∀ t ∈ Icc 0 N, HasDerivAt V (g t) t)
    (hg : ∀ t ∈ Icc 0 N, ‖g t‖ ≤ a * ‖X t‖ + b * ‖V t‖) (hX0 : X 0 = 0) {c : E} (hV0 : V 0 = c)
    (hk : a * N ^ 2 + b * N < 1) :
    ∀ t ∈ Icc 0 N,
      ‖V t - c‖ ≤ (a * N ^ 2 + b * N) / (1 - (a * N ^ 2 + b * N)) * ‖c‖ ∧
      ‖X t - t • c‖ ≤ t * ((a * N ^ 2 + b * N) / (1 - (a * N ^ 2 + b * N)) * ‖c‖) := by
  set k := a * N ^ 2 + b * N with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hVc : ContinuousOn (fun t => ‖V t - c‖) (Icc 0 N) := fun t ht =>
    ((hV t ht).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hN) hVc
  set M := ‖V s - c‖ with hMdef
  have hM0 : 0 ≤ M := norm_nonneg _
  have hle : ∀ t ∈ Icc 0 N, ‖V t - c‖ ≤ M := fun t ht => hmax ht
  -- `X t - t c` moves at speed `≤ M`
  have hXc : ∀ t ∈ Icc 0 N, ‖X t - t • c‖ ≤ M * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => X t - t • c)
      (f' := fun t => V t - c) (C := M) (a := 0) (b := N)
      (fun t ht => by
        have := (hX t ht).sub ((hasDerivAt_id t).smul_const c)
        rw [one_smul] at this
        exact this.hasDerivWithinAt)
      (fun t ht => hle t (Ico_subset_Icc_self ht))
    intro t ht
    simpa [hX0] using h t ht
  -- hence `‖V'‖ ≤ (a N + b) (‖c‖ + M)`
  have hgb : ∀ t ∈ Icc 0 N, ‖g t‖ ≤ (a * N + b) * (‖c‖ + M) := by
    intro t ht
    have h1 : ‖X t‖ ≤ N * (‖c‖ + M) := by
      calc ‖X t‖ = ‖(X t - t • c) + t • c‖ := by rw [sub_add_cancel]
        _ ≤ M * t + t * ‖c‖ := by
          refine (norm_add_le _ _).trans (add_le_add (hXc t ht) ?_)
          rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ N * (‖c‖ + M) := by nlinarith [ht.1, ht.2, norm_nonneg c]
    have h2 : ‖V t‖ ≤ ‖c‖ + M := by
      calc ‖V t‖ = ‖(V t - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖V t - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + M := by linarith [hle t ht]
    calc ‖g t‖ ≤ a * ‖X t‖ + b * ‖V t‖ := hg t ht
      _ ≤ a * (N * (‖c‖ + M)) + b * (‖c‖ + M) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a * N + b) * (‖c‖ + M) := by ring
  -- hence `‖V t - c‖ ≤ k (‖c‖ + M)`
  have hVk : ∀ t ∈ Icc 0 N, ‖V t - c‖ ≤ k * (‖c‖ + M) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := g)
      (C := (a * N + b) * (‖c‖ + M)) (a := 0) (b := N)
      (fun t ht => (hV t ht).hasDerivWithinAt) (fun t ht => hgb t (Ico_subset_Icc_self ht))
    intro t ht
    have h' := h t ht
    rw [hV0, sub_zero] at h'
    have hcM : 0 ≤ ‖c‖ + M := by positivity
    calc ‖V t - c‖ ≤ (a * N + b) * (‖c‖ + M) * t := h'
      _ ≤ (a * N + b) * (‖c‖ + M) * N :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = k * (‖c‖ + M) := by rw [hkdef]; ring
  have hMk : M ≤ k / (1 - k) * ‖c‖ := by
    have h := hVk s hs
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  refine fun t ht => ⟨(hle t ht).trans hMk, ?_⟩
  calc ‖X t - t • c‖ ≤ M * t := hXc t ht
    _ ≤ (k / (1 - k) * ‖c‖) * t := mul_le_mul_of_nonneg_right hMk ht.1
    _ = t * (k / (1 - k) * ‖c‖) := by ring

end Bootstrap

section Variational

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- **The variational equation at every time:** `∂ₛ Dφₛ(q) = DW(φₜ q) ∘ Dφₜ(q)` at `s = t`. -/
theorem hasDerivAt_fderiv_flow (q : Phase d) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (φ s) q)
      ((fderiv ℝ (cutoffField μ hR) (φ t q)).comp (fderiv ℝ (φ t) q)) t := by
  set J := fderiv ℝ (φ t) q
  have hG : (fun s => fderiv ℝ (φ s) q) = fun s => (fderiv ℝ (φ (s - t)) (φ t q)).comp J := by
    funext s
    have hs : s = (s - t) + t := by ring
    conv_lhs => rw [hs]
    rw [fderiv_conformalGeodesicFlow_add]
  rw [hG]
  have h0 := hasDerivAt_fderiv_flow_zero hμ hR (φ t q)
  rw [← sub_self t] at h0
  have h1 := h0.comp_sub_const t t
  have h2 := h1.clm_comp (hasDerivAt_const t J)
  simpa using h2

/-- The **Jacobi field** `Y(s) = Dφₛ(q) w` solves `Y' = DW(φₛ q) Y`. -/
theorem hasDerivAt_jacobi (q w : Phase d) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (φ s) q w)
      (fderiv ℝ (cutoffField μ hR) (φ t q) (fderiv ℝ (φ t) q w)) t := by
  have h := (hasDerivAt_fderiv_flow hμ hR q t).clm_apply (hasDerivAt_const t w)
  simpa using h

lemma fderiv_flow_zero_apply (q w : Phase d) : fderiv ℝ (φ 0) q w = w := by
  have : φ 0 = id := funext (conformalGeodesicFlow_zero hμ hR)
  rw [this, fderiv_id]
  rfl

include hμ in
/-- Inside the open band `‖x‖ < R`, `3/4 < E < 5/4` the cut-off field is the spray, so their
derivatives agree. -/
lemma fderiv_cutoffField_eq_spray {q : Phase d} (hq : ‖q.1‖ < R)
    (hE : conformalEnergy μ q ∈ Ioo (3 / 4 : ℝ) (5 / 4)) :
    fderiv ℝ (cutoffField μ hR) q = fderiv ℝ (conformalSpray μ) q := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  have hO : IsOpen {p : Phase d | ‖p.1‖ < R ∧ conformalEnergy μ p ∈ Ioo (3 / 4 : ℝ) (5 / 4)} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_Ioo.preimage (contDiff_conformalEnergy hμ).continuous)
  filter_upwards [hO.mem_nhds ⟨hq, hE⟩] with p hp
  rw [cutoffField_eq_factor_smul, cutoffFactor_eq_one hR hp.1.le (Ioo_subset_Icc_self hp.2),
    one_smul]

end Variational

section Bowl

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The bowl spray, written out: `(v, -4ε⟨x, v⟩ v + 2ε‖v‖² x)`. -/
lemma conformalSpray_bowl (ε : ℝ) (q : Phase d) :
    conformalSpray (bowlFactor ε) q =
      (q.2, (-4 * ε * ⟪q.1, q.2⟫) • q.2 + (2 * ε * ‖q.2‖ ^ 2) • q.1) := by
  simp only [conformalSpray, fderiv_bowlFactor, gradient_bowlFactor, smul_smul]
  congr 2 <;> ring_nf

/-- **The derivative of the bowl spray**, applied to `(a, b)`. -/
lemma fderiv_conformalSpray_bowl_apply (ε : ℝ) (q h : Phase d) :
    fderiv ℝ (conformalSpray (bowlFactor ε)) q h =
      (h.2, (-4 * ε * (⟪h.1, q.2⟫ + ⟪q.1, h.2⟫)) • q.2 + (-4 * ε * ⟪q.1, q.2⟫) • h.2 +
        ((2 * ε * (2 * ⟪q.2, h.2⟫)) • q.1 + (2 * ε * ‖q.2‖ ^ 2) • h.1)) := by
  have h2 : ContDiff ℝ (1 + 1) (bowlFactor (d := d) ε) :=
    (contDiff_bowlFactor (d := d) ε).of_le (WithTop.coe_le_coe.2 le_top)
  have hS : ContDiff ℝ 1 (conformalSpray (bowlFactor (d := d) ε)) :=
    contDiff_conformalSpray h2
  have hline : HasDerivAt (fun s : ℝ => q + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q
  have h1 := ((hS.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)
  -- the same derivative, computed along the line
  have hx : HasDerivAt (fun s : ℝ => q.1 + s • h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.1).const_add q.1
  have hv : HasDerivAt (fun s : ℝ => q.2 + s • h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.2).const_add q.2
  have hin := hx.inner ℝ hv
  have hn := hv.norm_sq
  have h2 : HasDerivAt (fun s : ℝ => conformalSpray (bowlFactor ε) (q + s • h))
      (h.2, (-4 * ε * (⟪h.1, q.2⟫ + ⟪q.1, h.2⟫)) • q.2 + (-4 * ε * ⟪q.1, q.2⟫) • h.2 +
        ((2 * ε * (2 * ⟪q.2, h.2⟫)) • q.1 + (2 * ε * ‖q.2‖ ^ 2) • h.1)) 0 := by
    have hfun : (fun s : ℝ => conformalSpray (bowlFactor ε) (q + s • h)) = fun s : ℝ =>
        (q.2 + s • h.2, (-4 * ε * ⟪q.1 + s • h.1, q.2 + s • h.2⟫) • (q.2 + s • h.2) +
          (2 * ε * ‖q.2 + s • h.2‖ ^ 2) • (q.1 + s • h.1)) := by
      funext s; rw [conformalSpray_bowl]; rfl
    rw [hfun]
    refine hv.prodMk ?_
    have hA := ((hin.const_mul (-4 * ε)).smul hv)
    have hB := ((hn.const_mul (2 * ε)).smul hx)
    convert hA.add hB using 1
    simp only [zero_smul, add_zero]
    rw [add_comm ⟪q.1, h.2⟫ ⟪h.1, q.2⟫]
    abel
  exact h1.unique h2

end Bowl

section BowlBounds

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open scoped RealInnerProductSpace

variable {d : ℕ} {ε r : ℝ}

lemma norm_smul_le_mul {s A B : ℝ} {w : Ed d} (hs : |s| ≤ A) (hw : ‖w‖ ≤ B) (hA : 0 ≤ A) :
    ‖s • w‖ ≤ A * B := by
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hs hw (norm_nonneg _) hA

lemma abs_const_mul_le {c y Y : ℝ} (hc : 0 ≤ c) (hy : |y| ≤ Y) : |c * y| ≤ c * Y := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hy hc

lemma abs_neg4_mul_le {y Y : ℝ} (hε : 0 ≤ ε) (hy : |y| ≤ Y) : |-4 * ε * y| ≤ 4 * ε * Y := by
  rw [abs_mul, abs_mul, abs_of_nonneg hε, show |(-4 : ℝ)| = 4 by norm_num, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hε) (by norm_num)

/-- The bowl geodesic acceleration is at most `6 ε r` on `‖x‖ ≤ r`, `‖v‖ ≤ 1`. -/
lemma norm_bowl_acc_le (hε : 0 ≤ ε) {x v : Ed d} (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖(conformalSpray (bowlFactor ε) (x, v)).2‖ ≤ 6 * ε * r := by
  rw [conformalSpray_bowl]
  dsimp only
  have hi := abs_real_inner_le_norm x v
  have hx0 := norm_nonneg x
  have hv0 := norm_nonneg v
  have hr0 : 0 ≤ r := hx0.trans hx
  have hxv : |⟪x, v⟫| ≤ r := hi.trans (by nlinarith)
  have hv2 : |‖v‖ ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have t1 : ‖(-4 * ε * ⟪x, v⟫) • v‖ ≤ 4 * ε * r * 1 :=
    norm_smul_le_mul (abs_neg4_mul_le hε hxv) hv (by positivity)
  have t2 : ‖(2 * ε * ‖v‖ ^ 2) • x‖ ≤ 2 * ε * 1 * r :=
    norm_smul_le_mul (abs_const_mul_le (by positivity) hv2) hx (by positivity)
  calc _ ≤ ‖(-4 * ε * ⟪x, v⟫) • v‖ + ‖(2 * ε * ‖v‖ ^ 2) • x‖ := norm_add_le _ _
    _ ≤ 6 * ε * r := by linarith

/-- The second block of the bowl spray derivative: `≤ 6 ε ‖a‖ + 12 ε r ‖b‖` on `‖x‖ ≤ r`,
`‖v‖ ≤ 1`. -/
lemma norm_fderiv_bowl_snd_le (hε : 0 ≤ ε) {x v : Ed d} (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ 1)
    (h : Phase d) :
    ‖(fderiv ℝ (conformalSpray (bowlFactor ε)) (x, v) h).2‖ ≤
      6 * ε * ‖h.1‖ + 12 * ε * r * ‖h.2‖ := by
  rw [fderiv_conformalSpray_bowl_apply]
  dsimp only
  have hx0 := norm_nonneg x
  have hv0 := norm_nonneg v
  have ha0 := norm_nonneg h.1
  have hb0 := norm_nonneg h.2
  have hr0 : 0 ≤ r := hx0.trans hx
  have i1 : |⟪h.1, v⟫| ≤ ‖h.1‖ := (abs_real_inner_le_norm h.1 v).trans (by nlinarith)
  have i2 : |⟪x, h.2⟫| ≤ r * ‖h.2‖ := (abs_real_inner_le_norm x h.2).trans (by nlinarith)
  have i3 : |⟪x, v⟫| ≤ r := (abs_real_inner_le_norm x v).trans (by nlinarith)
  have i4 : |2 * ⟪v, h.2⟫| ≤ 2 * ‖h.2‖ :=
    abs_const_mul_le (by norm_num) ((abs_real_inner_le_norm v h.2).trans (by nlinarith))
  have hv2 : |‖v‖ ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have i12 : |⟪h.1, v⟫ + ⟪x, h.2⟫| ≤ ‖h.1‖ + r * ‖h.2‖ := (abs_add_le _ _).trans (by linarith)
  have e1 : ‖(-4 * ε * (⟪h.1, v⟫ + ⟪x, h.2⟫)) • v‖ ≤ 4 * ε * (‖h.1‖ + r * ‖h.2‖) * 1 :=
    norm_smul_le_mul (abs_neg4_mul_le hε i12) hv (by positivity)
  have e2 : ‖(-4 * ε * ⟪x, v⟫) • h.2‖ ≤ 4 * ε * r * ‖h.2‖ :=
    norm_smul_le_mul (abs_neg4_mul_le hε i3) le_rfl (by positivity)
  have e3 : ‖(2 * ε * (2 * ⟪v, h.2⟫)) • x‖ ≤ 2 * ε * (2 * ‖h.2‖) * r :=
    norm_smul_le_mul (abs_const_mul_le (by positivity) i4) hx (by positivity)
  have e4 : ‖(2 * ε * ‖v‖ ^ 2) • h.1‖ ≤ 2 * ε * 1 * ‖h.1‖ :=
    norm_smul_le_mul (abs_const_mul_le (by positivity) hv2) le_rfl (by positivity)
  calc _ ≤ ‖(-4 * ε * (⟪h.1, v⟫ + ⟪x, h.2⟫)) • v‖ + ‖(-4 * ε * ⟪x, v⟫) • h.2‖ +
        (‖(2 * ε * (2 * ⟪v, h.2⟫)) • x‖ + ‖(2 * ε * ‖v‖ ^ 2) • h.1‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by nlinarith

end BowlBounds

section NoConjugate

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open scoped RealInnerProductSpace

variable {d : ℕ} {ε : ℝ} {R : ℝ} (hR : 0 < R)

local notation "hB" => contDiff_bowlFactor (d := d) ε
local notation "φ" => conformalGeodesicFlow (contDiff_bowlFactor (d := d) ε) hR

omit hR in
/-- The `θ`-derivative of the flow position is the position part of the Jacobi field. -/
lemma fderiv_flowPos_space {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) (hR : 0 < R)
    (p θ c : Ed d) (t : ℝ) :
    fderiv ℝ (flowPos hμ hR p) (θ, t) (c, 0) =
      (fderiv ℝ (conformalGeodesicFlow hμ hR t) (p, θ) (0, c)).1 := by
  have h1 : HasFDerivAt (fun w : Ed d => ((w, t) : Ed d × ℝ))
      ((ContinuousLinearMap.id ℝ (Ed d)).prod (0 : Ed d →L[ℝ] ℝ)) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ)
  have hA := ((differentiable_flowPos hμ hR p) (θ, t)).hasFDerivAt.comp θ h1
  have h2 : HasFDerivAt (fun w : Ed d => ((p, w) : Phase d))
      ((0 : Ed d →L[ℝ] Ed d).prod (ContinuousLinearMap.id ℝ (Ed d))) θ :=
    (hasFDerivAt_const p θ).prodMk (hasFDerivAt_id θ)
  have hB' := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp θ
    (((differentiable_conformalGeodesicFlow hμ hR t) (p, θ)).hasFDerivAt.comp θ h2)
  have := congrArg (fun A : Ed d →L[ℝ] Ed d => A c) (hA.unique hB')
  simpa using this

omit hR in
/-- The closing algebra: if `b = N c + n θ` with `θ ⟂ c` and `b = -(e₁ + n e₂)` with
`‖e₁‖ ≤ N ‖c‖ / 2`, `‖e₂‖ ≤ ‖θ‖ / 2`, then `b = 0`. -/
lemma eq_zero_of_polar_error {N n : ℝ} {c θ e₁ e₂ b : Ed d} (hN : 0 < N)
    (hpol : N • c + n • θ = b) (horth : ⟪θ, c⟫ = 0) (herr : b = -(e₁ + n • e₂))
    (h₁ : ‖e₁‖ ≤ N / 2 * ‖c‖) (h₂ : ‖e₂‖ ≤ 1 / 2 * ‖θ‖) : b = 0 := by
  have hbn : ‖b‖ ≤ 1 / 2 * (N * ‖c‖ + |n| * ‖θ‖) := by
    rw [herr, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left h₂ (abs_nonneg n)
    linarith
  have hb2 : ‖b‖ ^ 2 = (N * ‖c‖) ^ 2 + (|n| * ‖θ‖) ^ 2 := by
    rw [← hpol, norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm, horth,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hN]
    simp only [mul_zero, conj_trivial, add_zero]
  have hx0 : 0 ≤ N * ‖c‖ := by positivity
  have hy0 : 0 ≤ |n| * ‖θ‖ := by positivity
  have h1 : ‖b‖ ^ 2 ≤ (1 / 2 * (N * ‖c‖ + |n| * ‖θ‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbn 2
  have : ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg (N * ‖c‖ - |n| * ‖θ‖), sq_nonneg ‖b‖]
  exact norm_eq_zero.1 ((pow_eq_zero_iff (n := 2) (by norm_num)).1 this)

/-- **No conjugate points for the bowl, pointwise:** `D exp_p(v)` is injective for every `v` in
the polar domain of `ball 0 r`, when `ε` is small against the non-trapping time `T`. -/
theorem bowl_fderiv_expPolar_injective {r T : ℝ} (hrR : r ≤ R) (hε : 0 ≤ ε)
    (hNT : IsNonTrappingOn hB hR (ball 0 r) T)
    (hk : ε * (6 * T ^ 2 + 12 * r * T) ≤ 1 / 3) (hdrift : 24 * ε * r * T ≤ 1)
    (hr2 : ε * r ^ 2 ≤ 1 / 2) {p : Ed d} (hp : p ∈ ball (0 : Ed d) r) {v : Ed d}
    (hv : v ∈ polarDomain hB hR p (ball 0 r)) :
    Injective (fderiv ℝ (expPolar hB hR p) v) := by
  have hv0 : v ≠ 0 := hv.1
  set θ := polarDir (bowlFactor ε) p v with hθdef
  set N := polarRadius (bowlFactor ε) p v with hNdef
  set q0 : Phase d := (p, θ) with hq0
  have hN : 0 < N := polarRadius_pos hv0
  have hNT' : N < T := polarRadius_lt_of_nonTrapping hB hR hNT hp hv
  have hr0 : 0 < r := by
    have := mem_ball_zero_iff.1 hp; linarith [norm_nonneg p]
  have hE : conformalEnergy (bowlFactor ε) q0 = 1 := conformalEnergy_polarDir hv0
  have hEs : ∀ s, conformalEnergy (bowlFactor ε) (φ s q0) = 1 := fun s => by
    rw [conformalGeodesicFlow_energy, hE]
  have htraj : ∀ s ∈ Icc 0 N, ‖(φ s q0).1‖ < r := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, conformalGeodesicFlow_zero]; simpa using hp
    · have hs' : s / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 hs.2⟩
      have := hv.2 _ hs'
      rw [expPolar_smul_eq hB hR hs'.1, div_mul_cancel₀ _ hN.ne'] at this
      simpa using this
  have hnorm_v : ∀ s, ‖(φ s q0).2‖ = Real.exp (-bowlFactor ε (φ s q0).1) := fun s =>
    norm_eq_exp_neg_of_energy (by simpa [conformalEnergy] using hEs s)
  have hbowl0 : ∀ x : Ed d, 0 ≤ bowlFactor ε x := fun x => by
    unfold bowlFactor; positivity
  have hvs : ∀ s, ‖(φ s q0).2‖ ≤ 1 := fun s => by
    rw [hnorm_v]; exact Real.exp_le_one_iff.2 (by linarith [hbowl0 (φ s q0).1])
  have hband : ∀ s ∈ Icc 0 N, fderiv ℝ (cutoffField (bowlFactor ε) hR) (φ s q0) =
      fderiv ℝ (conformalSpray (bowlFactor ε)) (φ s q0) := fun s hs =>
    fderiv_cutoffField_eq_spray hB hR ((htraj s hs).trans_le hrR) (by rw [hEs]; norm_num)
  -- the base velocity drifts by at most `6 ε r N`
  have hdr : ‖(φ N q0).2 - θ‖ ≤ 6 * ε * r * N := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => (φ s q0).2)
      (f' := fun s => (conformalSpray (bowlFactor ε) (φ s q0)).2) (C := 6 * ε * r)
      (a := 0) (b := N)
      (fun s hs => by
        have := (conformalGeodesicFlow_isGeodesic hB hR hE
          (((htraj s hs).trans_le hrR).le)).1
        exact ((ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s
          this).hasDerivWithinAt)
      (fun s hs => by
        have hx := (htraj s (Ico_subset_Icc_self hs)).le
        exact norm_bowl_acc_le hε hx (hvs s))
      N (right_mem_Icc.2 hN.le)
    simpa [conformalGeodesicFlow_zero, hq0] using h
  intro b₁ b₂ hb
  rw [← sub_eq_zero]
  set b := b₁ - b₂
  have hb0 : fderiv ℝ (expPolar hB hR p) v b = 0 := by
    rw [map_sub, hb, sub_self]
  set c := fderiv ℝ (polarDir (bowlFactor ε) p) v b
  set n := fderiv ℝ (polarRadius (bowlFactor ε) p) v b
  -- the Jacobi field with initial data `(0, c)`
  set Y : ℝ → Phase d := fun s => fderiv ℝ (φ s) q0 (0, c) with hYdef
  have hYd : ∀ s ∈ Icc 0 N, HasDerivAt Y
      (fderiv ℝ (conformalSpray (bowlFactor ε)) (φ s q0) (Y s)) s := fun s hs => by
    rw [← hband s hs]; exact hasDerivAt_jacobi hB hR q0 (0, c) s
  have hX : ∀ s ∈ Icc 0 N, HasDerivAt (fun s => (Y s).1) (Y s).2 s := fun s hs => by
    have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
    convert this using 1
    · rfl
    · rw [fderiv_conformalSpray_bowl_apply]; rfl
  have hV : ∀ s ∈ Icc 0 N, HasDerivAt (fun s => (Y s).2)
      (fderiv ℝ (conformalSpray (bowlFactor ε)) (φ s q0) (Y s)).2 s := fun s hs =>
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
  have hg : ∀ s ∈ Icc 0 N, ‖(fderiv ℝ (conformalSpray (bowlFactor ε)) (φ s q0) (Y s)).2‖ ≤
      6 * ε * ‖(Y s).1‖ + 12 * ε * r * ‖(Y s).2‖ := fun s hs => by
    have := norm_fderiv_bowl_snd_le (r := r) hε (htraj s hs).le (hvs s) (Y s)
    simpa using this
  have hY0 : Y 0 = (0, c) := fderiv_flow_zero_apply hB hR q0 (0, c)
  have hkN : 6 * ε * N ^ 2 + 12 * ε * r * N ≤ 1 / 3 := by
    have h1 : N ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hN.le hNT'.le 2
    have h2 := mul_le_mul_of_nonneg_left h1 hε
    have h3 := mul_le_mul_of_nonneg_left hNT'.le (mul_nonneg hε hr0.le)
    nlinarith
  have hboot := jacobi_bootstrap (a := 6 * ε) (b := 12 * ε * r) (c := c) (by positivity)
    (by positivity) hN.le hX hV hg (by simp [hY0]) (by simp [hY0]) (by linarith)
    N (right_mem_Icc.2 hN.le)
  set k := 6 * ε * N ^ 2 + 12 * ε * r * N
  have hk0 : 0 ≤ k := by positivity
  have hkk : k / (1 - k) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hXN : ‖(Y N).1 - N • c‖ ≤ N / 2 * ‖c‖ := by
    refine hboot.2.trans ?_
    have := mul_le_mul_of_nonneg_right hkk (norm_nonneg c)
    nlinarith
  -- `D exp_p(v) b = Yx(N) + n ẋ(N)`
  have hD : fderiv ℝ (expPolar hB hR p) v b = (Y N).1 + n • (φ N q0).2 := by
    rw [(hasFDerivAt_expPolar_flowPos hB hR p hv0).fderiv]
    have hsplit : ((c, n) : Ed d × ℝ) = (c, 0) + n • ((0 : Ed d), (1 : ℝ)) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [hsplit, map_add, map_smul, fderiv_flowPos_space, fderiv_flowPos_time,
      cutoffField_eq_spray hR ((htraj N (right_mem_Icc.2 hN.le)).trans_le hrR).le (hEs N)]
    rfl
  have hpol : N • c + n • θ = b := polar_fderiv_identity hv0 b
  have horth : ⟪θ, c⟫ = 0 := inner_polarDir_fderiv hv0 b
  have hθn : ‖θ‖ = Real.exp (-bowlFactor ε p) := by
    have := hnorm_v 0
    simpa [conformalGeodesicFlow_zero, hq0] using this
  have hθhalf : 1 / 2 ≤ ‖θ‖ := by
    rw [hθn]
    have hμp : bowlFactor ε p ≤ 1 / 2 := by
      have h1 : ‖p‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg p)
        (mem_ball_zero_iff.1 hp).le 2
      unfold bowlFactor; nlinarith
    have := Real.add_one_le_exp (-bowlFactor ε p)
    linarith
  -- the error
  have herr : b = -(((Y N).1 - N • c) + n • ((φ N q0).2 - θ)) := by
    have h0 : (Y N).1 + n • (φ N q0).2 = 0 := hD ▸ hb0
    rw [← hpol]
    rw [smul_sub]
    have : (Y N).1 = -(n • (φ N q0).2) := eq_neg_of_add_eq_zero_left h0
    rw [this]; abel
  have hdriftN : ‖(φ N q0).2 - θ‖ ≤ 1 / 2 * ‖θ‖ := by
    refine hdr.trans ?_
    have : 6 * ε * r * N ≤ 6 * ε * r * T :=
      mul_le_mul_of_nonneg_left hNT'.le (by positivity : (0 : ℝ) ≤ 6 * ε * r)
    linarith
  exact eq_zero_of_polar_error hN hpol horth herr hXN hdriftN

/-- **No conjugate points for the bowl** on `ball 0 r`, for `ε` small against the
non-trapping time. -/
theorem bowl_noConjugatePointsOn {r T : ℝ} (hrR : r ≤ R) (hε : 0 ≤ ε)
    (hNT : IsNonTrappingOn hB hR (ball 0 r) T)
    (hk : ε * (6 * T ^ 2 + 12 * r * T) ≤ 1 / 3) (hdrift : 24 * ε * r * T ≤ 1)
    (hr2 : ε * r ^ 2 ≤ 1 / 2) :
    NoConjugatePointsOn hB hR (ball (0 : Ed d) r) := fun p hp v hv =>
  LinearMap.injective_iff_surjective.1
    (by exact bowl_fderiv_expPolar_injective hR hrR hε hNT hk hdrift hr2 hp hv)

end NoConjugate

section BowlWitness

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open scoped RealInnerProductSpace

lemma isNonTrapping_mono_time {d : ℕ} {μ : Ed d → ℝ} {hμ : ContDiff ℝ (⊤ : ℕ∞) μ} {R : ℝ}
    {hR : 0 < R} {L T T' : ℝ} (hT : T ≤ T') (h : IsNonTrapping hμ hR L T) :
    IsNonTrapping hμ hR L T' := fun q hq hE => by
  obtain ⟨t, ht, hout⟩ := h q hq hE
  exact ⟨t, ⟨ht.1, ht.2.trans hT⟩, hout⟩

/-- **E9c: the bowl metric has no conjugate points** on `ball 0 (L'' / 2)` in 3D, for
`0 ≤ ε` and `400 ε (5 B + 1)² ≤ 1`, `B = √3 L'' / 2 ≤ R`. -/
theorem bowl_noConjugatePointsOn_ball {ε R L'' : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (hL'' : 0 < L'')
    (hRL : Real.sqrt 3 * (L'' / 2) ≤ R)
    (hsmall : 400 * ε * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1) :
    NoConjugatePointsOn (contDiff_bowlFactor (d := 3) ε) hR (ball (0 : Ed 3) (L'' / 2)) := by
  set B := Real.sqrt 3 * (L'' / 2) with hB
  set M := ε * B ^ 2 with hM
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hB0 : 0 < B := by positivity
  have hrB : L'' / 2 ≤ B := by nlinarith
  have hs1 : 1 ≤ 5 * B + 1 := by linarith
  have hεs : ε * (5 * B + 1) ^ 2 ≤ 1 / 400 := by linarith
  have hεB : 12 * ε * B ^ 2 ≤ 1 := by nlinarith
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 / 12 := by nlinarith
  have hNT := isNonTrapping_of_small_gradient_explicit (by norm_num)
    (contDiff_bowlFactor (d := 3) ε) hR (L := L'') (M := M) hRL (fun x hx => by
      rw [gradient_bowlFactor, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h0 := norm_nonneg x
      have : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 hx 2
      nlinarith) (fun x hx => by
      rw [bowlFactor, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hε)
  -- the explicit time is at most `T₀ = 4 (5 B + 1)`
  set T₀ := 4 * (5 * B + 1) with hT₀
  have he1 : Real.exp M ≤ 2 := by
    have := Real.exp_le_exp.2 hM1
    have h2 : Real.exp (1 / 12 : ℝ) ≤ 2 := by
      by_contra hc
      have h12 : (2 : ℝ) ^ 12 < Real.exp (1 / 12) ^ 12 :=
        pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h12
      norm_num at h12
      linarith [Real.exp_one_lt_d9]
    linarith
  have he2 : 1 / 2 ≤ Real.exp (-2 * M) := by
    have := Real.add_one_le_exp (-2 * M); linarith
  have hTle : 2 * (2 * B * Real.exp M + B + 1) / Real.exp (-2 * M) ≤ T₀ := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have : 2 * (2 * B * Real.exp M + B + 1) ≤ 2 * (5 * B + 1) := by nlinarith
    nlinarith
  have hNT₀ := isNonTrapping_mono_time hTle hNT
  have hNTon := isNonTrappingOn_of_isNonTrapping _ hR hNT₀ (ball_subset_openCube (L := L''))
  have hr0 : 0 ≤ L'' / 2 := by linarith
  refine bowl_noConjugatePointsOn hR (hrB.trans hRL) hε hNTon ?_ ?_ ?_
  · have h1 : 12 * (L'' / 2) * T₀ ≤ 12 * (5 * B + 1) * T₀ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    have h2 : ε * (6 * T₀ ^ 2 + 12 * (L'' / 2) * T₀) ≤ ε * (144 * (5 * B + 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hε; rw [hT₀]; nlinarith
    nlinarith
  · have : 24 * ε * (L'' / 2) * T₀ ≤ 96 * (ε * (5 * B + 1) ^ 2) := by
      have h1 : ε * (L'' / 2) * (5 * B + 1) ≤ ε * (5 * B + 1) * (5 * B + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hε) (by linarith)
      rw [hT₀]; nlinarith
    nlinarith
  · have : (L'' / 2) ^ 2 ≤ (5 * B + 1) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
    nlinarith

/-- **Mukhometov for the bowl metric, with no hypothesis on the bowl side (E9c).** Let
`e^{2μ} I` satisfy the E9 criteria (small gradient, bounded, convex sphere) and have no conjugate
points on `ball 0 (L'' / 2)`. If it has the same boundary distances on `∂Q_L` as the bowl metric
`μ_ε(x) = ε ‖x‖²`, `0 ≤ ε`, `400 ε (5 B + 1)² ≤ 1`, `B = √3 L'' / 2`, then `μ = μ_ε` on the
closed cube. -/
theorem mukhometov_conformal_rigidity_3D_bowl {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {ε R : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L')
    (hL'L : Real.sqrt 3 * L' < L'') (hRL : Real.sqrt 3 * (L'' / 2) ≤ R) {M : ℝ}
    (hsmall : 400 * ε * (5 * (Real.sqrt 3 * (L'' / 2)) + 1) ^ 2 ≤ 1)
    (hg : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → 6 * (‖x‖ * ‖gradient μ x‖) ≤ 1)
    (hM : ∀ x : Ed 3, ‖x‖ ≤ Real.sqrt 3 * (L'' / 2) → |μ x| ≤ M)
    (hc : ∀ x : Ed 3, ‖x‖ ^ 2 = (L'' / 2) ^ 2 → -1 < fderiv ℝ μ x x)
    (hconj : NoConjugatePointsOn hμ hR (ball 0 (L'' / 2)))
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric (bowlFactor ε)) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = bowlFactor ε x := by
  set B := Real.sqrt 3 * (L'' / 2) with hB
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hL'' : 0 < L'' := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (hL.trans hLL).le) hL'L
  have hB0 : 0 < B := by positivity
  have hεB : 12 * ε * B ^ 2 ≤ 1 := by nlinarith
  refine mukhometov_conformal_rigidity_3D_curved_ball hμ (contDiff_bowlFactor ε) hR hL hLL hL'L
    hRL (M₂ := ε * B ^ 2) hg (fun x hx => ?_) hM (fun x hx => ?_) hc (fun x _ => ?_) hconj
    (bowl_noConjugatePointsOn_ball hR hε hL'' hRL hsmall) hdist
  · rw [gradient_bowlFactor, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h0 := norm_nonneg x
    have : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 hx 2
    nlinarith
  · rw [bowlFactor, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hε
  · rw [fderiv_bowlFactor, real_inner_self_eq_norm_sq]
    have := sq_nonneg ‖x‖
    nlinarith

end BowlWitness

end MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D
