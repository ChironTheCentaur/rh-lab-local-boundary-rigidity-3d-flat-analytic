/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGaussLemma3D
public import MathlibExt.Analysis.Scattering.ConformalMukhometovSimple3D

/-!
# Geodesic Polar Coordinates of a Conformal Metric (AH66K, rungs C2-C3)

For `g = e^{2μ} I` and a base point `p`, the **polar exponential map**

  `expPolar p v = x(N(v))` for the geodesic from `p` with unit `g`-speed direction `v / N(v)`,

where `N(v) = e^{μ(p)} |v|` is the `g(p)`-length of `v`, is the exponential map `exp_p` away from
`v = 0` (written with the unit-shell flow, so no time rescaling of the cut-off flow is needed).

## Main results
* `flow_smul_eq` (C2): rescaling `v ↦ r v` of the cut-off flow inside the ball and the energy
  band:
  `φ_u(x, r v) = (x(r u), r v(r u))`.
* `expPolar_smul`: along a geodesic of energy `E` in the band, `expPolar p (s w) = x_w(s)`.
* `expPolar_fderiv_inner` (C3): the **Gauss lemma in polar form**,
  `e^{2μ(x)} ⟨D expPolar(v) b, ẋ⟩ = D N(v) b`.
* `norm_fderiv_le_of_polar` (C3): a differentiable function `u` with `u ∘ expPolar = N` near `v`,
  at a point where `D expPolar(v)` is onto, has `‖Du(expPolar v)‖ ≤ e^{μ(expPolar v)}`: the
  geodesic polar radius is a calibration wherever it is differentiable.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace

section Polar

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-! ## C2: rescaling inside the band -/

/-- **Rescaling (C2).** If `E(q)` and `r² E(q)` are in the band and the trajectory of `q` stays
in `closedBall 0 R` on `[0, r T]`, then `φ_u(x, r v) = (x(r u), r v(r u))` on `[0, T]`. -/
theorem flow_smul_eq {q : Phase d} (hE : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4))
    {r : ℝ} (hr : 0 < r) (hrE : r ^ 2 * conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4))
    {T : ℝ}
    (hball : ∀ u ∈ Icc 0 T, ‖(φ (r * u) q).1‖ ≤ R) :
    ∀ u ∈ Icc 0 T, φ u (q.1, r • q.2) = ((φ (r * u) q).1, r • (φ (r * u) q).2) := by
  set γ : ℝ → Phase d := fun u => ((φ (r * u) q).1, r • (φ (r * u) q).2)
  have hγ0 : γ 0 = (q.1, r • q.2) := by simp [γ, conformalGeodesicFlow_zero]
  have hγ : ∀ u ∈ Icc 0 T, HasDerivAt γ (cutoffField μ hR (γ u)) u := by
    intro u hu
    have hW := conformalGeodesicFlow_hasDerivAt hμ hR q (r * u)
    have hEu : conformalEnergy μ (φ (r * u) q) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
      rw [conformalGeodesicFlow_energy]; exact hE
    rw [cutoffField_eq_factor_smul, cutoffFactor_eq_one hR (hball u hu) hEu, one_smul] at hW
    have hc : HasDerivAt (fun u => φ (r * u) q) (r • conformalSpray μ (φ (r * u) q)) u := by
      have := hW.scomp u ((hasDerivAt_id u).const_mul r)
      rw [mul_one] at this
      exact this
    set Lr : Phase d →L[ℝ] Phase d :=
      (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod
        (r • ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
    have hd' := Lr.hasFDerivAt.comp_hasDerivAt u hc
    have hγE : conformalEnergy μ (γ u) = r ^ 2 * conformalEnergy μ q := by
      have h1 := conformalGeodesicFlow_energy hμ hR q (r * u)
      simp only [γ, conformalEnergy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow] at h1 ⊢
      rw [← h1]; ring
    have hfield : cutoffField μ hR (γ u) = conformalSpray μ (γ u) := by
      rw [cutoffField_eq_factor_smul,
        cutoffFactor_eq_one hR (q := γ u) (hball u hu) (hγE ▸ hrE), one_smul]
    rw [hfield]
    have hfun : γ = Lr ∘ fun u => φ (r * u) q := by
      funext u; simp [γ, Lr]
    rw [hfun]
    refine hd'.congr_deriv ?_
    simp only [Function.comp_apply, Lr, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', smul_apply,
      ContinuousLinearMap.coe_snd', map_smul]
    rw [conformalSpray_smul]
    simp only [Prod.smul_mk, smul_smul, Prod.mk.eta, sq]
  have hKflow := (cutoffField_bounds hμ hR).choose_spec.choose_spec.2
  intro u hu
  exact (ODE_solution_unique_of_mem_Icc_right (v := fun _ => cutoffField μ hR)
    (s := fun _ => univ) (fun _ _ => hKflow.lipschitzOnWith)
    (fun u hu => (hγ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hγ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun u _ => (conformalGeodesicFlow_hasDerivAt hμ hR _ u).continuousAt.continuousWithinAt)
    (fun u _ => (conformalGeodesicFlow_hasDerivAt hμ hR _ u).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by rw [hγ0, conformalGeodesicFlow_zero]) hu).symm

/-! ## The polar exponential map -/

/-- The `g(p)`-length `N(v) = e^{μ(p)} |v|`. -/
noncomputable def polarRadius (μ : Ed d → ℝ) (p v : Ed d) : ℝ := Real.exp (μ p) * ‖v‖

/-- The unit-shell direction `v / N(v)`. -/
noncomputable def polarDir (μ : Ed d → ℝ) (p v : Ed d) : Ed d :=
  (polarRadius μ p v)⁻¹ • v

/-- **Polar exponential map** `exp_p(v) = x(N(v))`, `x` the unit-speed geodesic from `p` in the
direction `v / N(v)`. -/
noncomputable def expPolar (p v : Ed d) : Ed d :=
  (φ (polarRadius μ p v) (p, polarDir μ p v)).1

/-- The velocity at the endpoint of the polar geodesic. -/
noncomputable def expPolarVel (p v : Ed d) : Ed d :=
  (φ (polarRadius μ p v) (p, polarDir μ p v)).2

lemma polarRadius_pos {p v : Ed d} (hv : v ≠ 0) : 0 < polarRadius μ p v :=
  mul_pos (Real.exp_pos _) (norm_pos_iff.2 hv)

lemma conformalEnergy_polarDir {p v : Ed d} (hv : v ≠ 0) :
    conformalEnergy μ (p, polarDir μ p v) = 1 := by
  have hN := polarRadius_pos (μ := μ) (p := p) hv
  simp only [conformalEnergy, polarDir, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN,
    mul_pow, inv_pow]
  rw [polarRadius, mul_pow, show Real.exp (2 * μ p) = Real.exp (μ p) ^ 2 by
    rw [← Real.exp_nat_mul]; norm_num]
  have h1 : Real.exp (μ p) ^ 2 ≠ 0 := by positivity
  have h2 : ‖v‖ ^ 2 ≠ 0 := by positivity
  field_simp

lemma norm_polarDir_sq {p v : Ed d} (hv : v ≠ 0) :
    ‖polarDir μ p v‖ ^ 2 = Real.exp (-(2 * μ p)) := by
  have h := conformalEnergy_polarDir (μ := μ) (p := p) hv
  simp only [conformalEnergy] at h
  rw [Real.exp_neg]
  have h0 : Real.exp (2 * μ p) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  linarith [h]

/-- **Polar map along a geodesic.** If `E(p, w)` is in the band and the trajectory of `(p, w)`
stays in `closedBall 0 R` on `[0, s]`, `s > 0`, then `expPolar p (s w) = x_w(s)`. -/
theorem expPolar_smul {p w : Ed d} (hE : conformalEnergy μ (p, w) ∈ Icc (3 / 4 : ℝ) (5 / 4))
    {s : ℝ} (hs : 0 < s) (hball : ∀ u ∈ Icc 0 s, ‖(φ u (p, w)).1‖ ≤ R) :
    expPolar hμ hR p (s • w) = (φ s (p, w)).1 := by
  have hE0 : 0 < conformalEnergy μ (p, w) := by linarith [hE.1]
  set e := Real.sqrt (conformalEnergy μ (p, w))
  have he : 0 < e := Real.sqrt_pos.2 hE0
  have he2 : e ^ 2 = conformalEnergy μ (p, w) := Real.sq_sqrt hE0.le
  have hw : w ≠ 0 := by
    rintro rfl; simp [conformalEnergy] at hE0
  have hN : polarRadius μ p w = e := by
    rw [polarRadius]
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos (Real.exp_pos _)
      (norm_pos_iff.2 hw))).2 ?_ |>.symm
    rw [conformalEnergy, show Real.exp (2 * μ p) = Real.exp (μ p) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
    ring
  have hNs : polarRadius μ p (s • w) = s * e := by
    rw [polarRadius, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← hN, polarRadius]; ring
  have hdir : polarDir μ p (s • w) = e⁻¹ • w := by
    rw [polarDir, hNs, smul_smul]
    congr 1; field_simp
  -- rescale `(p, w)` by `r = e⁻¹` to the unit shell
  have hr : 0 < e⁻¹ := inv_pos.2 he
  have hrE : (e⁻¹) ^ 2 * conformalEnergy μ (p, w) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [inv_pow, he2, inv_mul_cancel₀ hE0.ne']; norm_num
  have hball' : ∀ u ∈ Icc 0 (s * e), ‖(φ (e⁻¹ * u) (p, w)).1‖ ≤ R := fun u hu =>
    hball _ ⟨mul_nonneg hr.le hu.1, by
      rw [inv_mul_le_iff₀ he]; linarith [hu.2, mul_comm s e]⟩
  have h := flow_smul_eq hμ hR (q := (p, w)) hE hr hrE hball' (s * e)
    ⟨(mul_pos hs he).le, le_rfl⟩
  rw [expPolar, hNs, hdir]
  have : e⁻¹ * (s * e) = s := by field_simp
  simp only at h
  rw [h, this]

/-! ## C3: the Gauss lemma in polar form -/

lemma hasFDerivAt_polarRadius (p : Ed d) {v : Ed d} (hv : v ≠ 0) :
    HasFDerivAt (polarRadius μ p) (fderiv ℝ (polarRadius μ p) v) v :=
  ((differentiableAt_id.norm ℝ hv).const_mul (Real.exp (μ p))).hasFDerivAt

lemma differentiableAt_polarDir (p : Ed d) {v : Ed d} (hv : v ≠ 0) :
    DifferentiableAt ℝ (polarDir μ p) v :=
  ((hasFDerivAt_polarRadius (μ := μ) p hv).differentiableAt.inv (polarRadius_pos hv).ne').smul
    differentiableAt_id

/-- The direction moves orthogonally to itself: `⟨v/N(v), D(v/N)(v) b⟩ = 0`. -/
lemma inner_polarDir_fderiv {p v : Ed d} (hv : v ≠ 0) (b : Ed d) :
    ⟪polarDir μ p v, fderiv ℝ (polarDir μ p) v b⟫ = 0 := by
  have hd := (differentiableAt_polarDir (μ := μ) p hv).hasFDerivAt.norm_sq
  have hconst :
      (fun w => ‖polarDir μ p w‖ ^ 2) =ᶠ[𝓝 v] fun _ => Real.exp (-(2 * μ p)) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact norm_polarDir_sq hw
  have h0 := (hd.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const _ v)
  have := congrArg (fun A : Ed d →L[ℝ] ℝ => A b) h0
  simp only [zero_apply] at this
  have h2 : (2 : ℝ) * ⟪polarDir μ p v, fderiv ℝ (polarDir μ p) v b⟫ = 0 := by
    rw [← this]; simp [innerSL_apply_apply]
  linarith

lemma hasFDerivAt_expPolar (p : Ed d) {v : Ed d} (hv : v ≠ 0) :
    HasFDerivAt (expPolar hμ hR p)
      ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).comp
        ((fderiv ℝ (fun z : Phase d × ℝ => φ z.2 z.1)
          ((p, polarDir μ p v), polarRadius μ p v)).comp
          (((0 : Ed d →L[ℝ] Ed d).prod (fderiv ℝ (polarDir μ p) v)).prod
            (fderiv ℝ (polarRadius μ p) v)))) v := by
  have hι : HasFDerivAt (fun w : Ed d => (((p, polarDir μ p w) : Phase d), polarRadius μ p w))
      (((0 : Ed d →L[ℝ] Ed d).prod (fderiv ℝ (polarDir μ p) v)).prod
        (fderiv ℝ (polarRadius μ p) v)) v :=
    ((hasFDerivAt_const p v).prodMk (differentiableAt_polarDir (μ := μ) p hv).hasFDerivAt).prodMk
      (hasFDerivAt_polarRadius (μ := μ) p hv)
  exact (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp v
    ((hasFDerivAt_jointFlow hμ hR _).comp v hι)

/-- **Gauss lemma, polar form (C3).** Along the polar geodesic of `v ≠ 0` (inside the ball),
`e^{2μ(x)} ⟨D expPolar(v) b, ẋ⟩ = D N(v) b`. -/
theorem expPolar_fderiv_inner {p v : Ed d} (hv : v ≠ 0)
    (hball : ∀ t ∈ Icc 0 (polarRadius μ p v), ‖(φ t (p, polarDir μ p v)).1‖ ≤ R)
    (b : Ed d) :
    Real.exp (2 * μ (expPolar hμ hR p v)) *
        ⟪fderiv ℝ (expPolar hμ hR p) v b, expPolarVel hμ hR p v⟫ =
      fderiv ℝ (polarRadius μ p) v b := by
  set N := polarRadius μ p v
  set θ := polarDir μ p v
  set q : Phase d := (p, θ)
  have hE1 : conformalEnergy μ q = 1 := conformalEnergy_polarDir hv
  have hEb : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4) := by rw [hE1]; norm_num
  have hN0 : 0 ≤ N := (polarRadius_pos hv).le
  have hD := (hasFDerivAt_expPolar hμ hR p hv).fderiv
  rw [hD]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.coe_fst']
  rw [jointFlow_fderiv_apply]
  have hEN : conformalEnergy μ (φ N q) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [conformalGeodesicFlow_energy]; exact hEb
  rw [cutoffField_eq_factor_smul, cutoffFactor_eq_one hR (hball N ⟨hN0, le_rfl⟩) hEN, one_smul]
  simp only [Prod.fst_add, Prod.smul_fst]
  have hG := gauss_lemma hμ hR (b := fderiv ℝ (polarDir μ p) v b) hEb hball N ⟨hN0, le_rfl⟩
  rw [inner_polarDir_fderiv hv, mul_zero, mul_zero] at hG
  have hEN1 : Real.exp (2 * μ (φ N q).1) * ‖(φ N q).2‖ ^ 2 = 1 := by
    have := conformalGeodesicFlow_energy hμ hR q N
    rw [hE1] at this; simpa [conformalEnergy] using this
  rw [expPolar, expPolarVel, inner_add_left, inner_smul_left]
  simp only [conj_trivial, conformalSpray, real_inner_self_eq_norm_sq]
  rw [mul_add, hG, zero_add, mul_left_comm, hEN1, mul_one]

/-- **The polar radius is a calibration where it is differentiable (C3).** If `D expPolar(v)` is
onto and `u ∘ expPolar = N` near `v`, then `‖Du(x)‖ ≤ e^{μ(x)}` at `x = expPolar p v`. -/
theorem norm_fderiv_le_of_polar {p v : Ed d} (hv : v ≠ 0)
    (hball : ∀ t ∈ Icc 0 (polarRadius μ p v), ‖(φ t (p, polarDir μ p v)).1‖ ≤ R)
    (hsurj : Function.Surjective (fderiv ℝ (expPolar hμ hR p) v)) {u : Ed d → ℝ}
    (hu : DifferentiableAt ℝ u (expPolar hμ hR p v))
    (hcomp : u ∘ expPolar hμ hR p =ᶠ[𝓝 v] polarRadius μ p) :
    ‖fderiv ℝ u (expPolar hμ hR p v)‖ ≤ Real.exp (μ (expPolar hμ hR p v)) := by
  set x := expPolar hμ hR p v
  set V := expPolarVel hμ hR p v
  have hchain : fderiv ℝ (u ∘ expPolar hμ hR p) v =
      (fderiv ℝ u x).comp (fderiv ℝ (expPolar hμ hR p) v) :=
    fderiv_comp v hu (hasFDerivAt_expPolar hμ hR p hv).differentiableAt
  rw [hcomp.fderiv_eq] at hchain
  have hV : ‖V‖ = Real.exp (-μ x) := by
    have h := ConformalMukhometov3D.norm_flow_snd hμ hR (p, polarDir μ p v) (polarRadius μ p v)
    rw [conformalEnergy_polarDir hv, Real.sqrt_one, one_mul] at h
    exact h
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun a => ?_
  obtain ⟨b, rfl⟩ := hsurj a
  have h1 : fderiv ℝ u x (fderiv ℝ (expPolar hμ hR p) v b) =
      Real.exp (2 * μ x) * ⟪fderiv ℝ (expPolar hμ hR p) v b, V⟫ := by
    rw [expPolar_fderiv_inner hμ hR hv hball b, hchain, ContinuousLinearMap.comp_apply]
  rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (2 * μ x) * |⟪fderiv ℝ (expPolar hμ hR p) v b, V⟫|
      ≤ Real.exp (2 * μ x) * (‖fderiv ℝ (expPolar hμ hR p) v b‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.exp_pos _).le
    _ = Real.exp (μ x) * ‖fderiv ℝ (expPolar hμ hR p) v b‖ := by
        rw [hV, mul_comm (‖_‖), ← mul_assoc, ← Real.exp_add]; ring_nf

end Polar

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
