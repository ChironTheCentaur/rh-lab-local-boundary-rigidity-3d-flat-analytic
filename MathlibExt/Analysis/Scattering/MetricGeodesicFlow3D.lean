/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/-!
# Geodesic Flow of a General Smooth Metric in 3D, in Hamiltonian Form (AH66H, rung G1)

For a smooth **cometric** `G : ℝ^d → End(ℝ^d)` (the inverse `g⁻¹` of a Riemannian metric `g`;
symmetric and positive definite at every point, no conformal or diagonal structure assumed),
the geodesic flow of `g` is the Hamiltonian flow on the cotangent phase space
`(x, ξ) ∈ ℝ^d × ℝ^d` of

  `H(x, ξ) = ½ ⟨ξ, G(x) ξ⟩`,  `ẋ = ∂_ξ H = G(x) ξ`,  `ξ̇ = -∂_x H`.

The file is stated for every `d`, with `d = 3` the case of interest for boundary rigidity.

## Main results
* Generic Hamiltonian layer, for any smooth `H : ℝ^d × ℝ^d → ℝ`:
  `hamField H = (∂_ξ H, -∂_x H)` and `fderiv_hamField_smul_eq_zero`: `dH · (c • X_H) = 0`.
* `hamFlow`: a global flow built with `odeGlobalFlow` from the cut-off field
  `χ(x) ψ(H) • X_H`, with `χ = 1` on `closedBall 0 R` and `ψ = 1` on `[3/8, 5/8]`, for any smooth
  `H` that is coercive in `ξ` over the ball (`IsCoerciveOn`). Energy is conserved for all times
  (`hamFlow_ham`), Hamilton's equations hold in the ball on the band (`hamFlow_hasDerivAt_field`),
  solutions of Hamilton's equations in the ball are the flow (`hamFlow_eq_of_hamilton`), and the
  flow is `C^n` jointly in `(q, t)` for every `n` (`hamFlow_contDiff`).
* Metric layer: `IsCometric G` (smooth, symmetric, positive definite), `metricHam G`,
  `isCoerciveOn_metricHam` (from compactness), `momGrad_metricHam` (`∂_ξ H = G ξ`), and
  `metricFlow`, with `metricFlow_velocity` (`ẋ = G(x) ξ` in the ball on the band),
  `metricFlow_unitSpeed` (`⟨ẋ, ξ⟩ = 1` on the shell `H = 1/2`) and
  `metricFlow_unitSpeed_metric` (`⟨ẋ, g ẋ⟩ = 1` for any `g` with `g ∘ G = id`).
* `metricFlow_flat`: for `G = I` the flow is the straight line `(x + t ξ, ξ)`.
* **Conformal bridge** `toMomentum_conformalGeodesicFlow`: for `G = e^{-2μ} I`, the momentum map
  `(x, v) ↦ (x, e^{2μ(x)} v)` conjugates the conformal geodesic flow of #1005 (AH66G) to
  `metricFlow`, for ALL times and ALL initial data (cut-offs included). So the general flow
  extends the conformal one exactly, and every conformal result transfers.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-! ## Generic Hamiltonian vector field -/

/-- Momentum gradient `∂_ξ H(q)`, as a vector. -/
noncomputable def momGrad (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))

/-- Position gradient `∂_x H(q)`, as a vector. -/
noncomputable def posGrad (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))

/-- Hamiltonian vector field `X_H = (∂_ξ H, -∂_x H)`. -/
noncomputable def hamField (H : Phase d → ℝ) (q : Phase d) : Phase d :=
  (momGrad H q, -posGrad H q)

lemma inner_momGrad (H : Phase d → ℝ) (q : Phase d) (b : Ed d) :
    ⟪momGrad H q, b⟫ = fderiv ℝ H q (0, b) := by
  simp [momGrad, InnerProductSpace.toDual_symm_apply]

lemma inner_posGrad (H : Phase d → ℝ) (q : Phase d) (a : Ed d) :
    ⟪posGrad H q, a⟫ = fderiv ℝ H q (a, 0) := by
  simp [posGrad, InnerProductSpace.toDual_symm_apply]

/-- **Energy identity:** `dH · (c • X_H) = 0` for every Hamiltonian and every scalar `c`. -/
theorem fderiv_hamField_smul_eq_zero (H : Phase d → ℝ) (q : Phase d) (c : ℝ) :
    fderiv ℝ H q (c • hamField H q) = 0 := by
  have hsplit : c • hamField H q =
      c • (momGrad H q, (0 : Ed d)) - c • ((0 : Ed d), posGrad H q) := by
    ext <;> simp [hamField]
  rw [hsplit, map_sub, map_smul, map_smul, ← inner_posGrad, ← inner_momGrad, real_inner_comm]
  simp

lemma contDiff_momGrad {n : WithTop ℕ∞} {H : Phase d → ℝ} (hH : ContDiff ℝ (n + 1) H) :
    ContDiff ℝ n (momGrad H) :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm.contDiff.comp
    ((hH.fderiv_right le_rfl).clm_comp contDiff_const)

lemma contDiff_posGrad {n : WithTop ℕ∞} {H : Phase d → ℝ} (hH : ContDiff ℝ (n + 1) H) :
    ContDiff ℝ n (posGrad H) :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm.contDiff.comp
    ((hH.fderiv_right le_rfl).clm_comp contDiff_const)

lemma contDiff_hamField {n : WithTop ℕ∞} {H : Phase d → ℝ} (hH : ContDiff ℝ (n + 1) H) :
    ContDiff ℝ n (hamField H) :=
  (contDiff_momGrad hH).prodMk (contDiff_posGrad hH).neg

/-! ## Cut-off field and global flow -/

/-- Energy cut-off for `H`: `1` on `[3/8, 5/8]`, `0` outside `(1/4, 3/4)` (the conformal band
`[3/4, 5/4]` of `E = 2H`). -/
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma hamBump_eq_one {h : ℝ} (hh : h ∈ Icc (3 / 8 : ℝ) (5 / 8)) : hamBump h = 1 :=
  hamBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]; simp only [hamBump]
    constructor <;> linarith [hh.1, hh.2])

/-- `H` is coercive in `ξ` over the enlarged ball: bounded energy forces bounded momentum. -/
def IsCoerciveOn (H : Phase d → ℝ) (R : ℝ) : Prop :=
  ∃ C : ℝ, ∀ q : Phase d, ‖q.1‖ ≤ R + 1 → H q ≤ 3 / 4 → ‖q.2‖ ≤ C

/-- The cut-off Hamiltonian field `χ(x) ψ(H) • X_H`. -/
noncomputable def hamCutoffField (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q

lemma hamCutoffField_eq_field (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) {q : Phase d}
    (hq : ‖q.1‖ ≤ R) (hH : H q ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    hamCutoffField H hR q = hamField H q := by
  have hχ : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  simp [hamCutoffField, hχ, hamBump_eq_one hH]

lemma hamCutoffField_eq_zero_of_large {H : Phase d → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : IsCoerciveOn H R) : ∃ R' : ℝ, ∀ q : Phase d, R' ≤ ‖q‖ → hamCutoffField H hR q = 0 := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨max (R + 1) (C + 1), fun q hq => ?_⟩
  rw [Prod.norm_def, le_max_iff] at hq
  by_cases hx : R + 1 ≤ ‖q.1‖
  · have : spaceBump hR q.1 = 0 :=
      (spaceBump hR).zero_of_le_dist (by simpa [spaceBump, dist_zero_right] using hx)
    simp [hamCutoffField, this]
  · have hx' : ‖q.1‖ < R + 1 := lt_of_not_ge hx
    have hv : C + 1 ≤ ‖q.2‖ := by
      rcases hq with hq | hq
      · exact absurd ((le_max_left _ _).trans hq) (not_le.mpr hx')
      · exact (le_max_right _ _).trans hq
    have hH : 3 / 4 < H q := by
      by_contra h
      have := hC q hx'.le (le_of_not_gt h)
      linarith
    have : hamBump (H q) = 0 :=
      hamBump.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; simp only [hamBump]; linarith)
    simp [hamCutoffField, this]

lemma contDiff_hamCutoffField {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ}
    (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (hamCutoffField H hR) := by
  have hH' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) H := by simpa using hH
  unfold hamCutoffField
  exact (((spaceBump hR).contDiff.comp contDiff_fst).mul
    (hamBump.contDiff.comp hH)).smul (contDiff_hamField hH')

lemma isBoundedContDiff_hamCutoffField {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {R : ℝ} (hR : 0 < R) (hc : IsCoerciveOn H R) (n : ℕ) :
    IsBoundedContDiff n (hamCutoffField H hR) := by
  obtain ⟨R', hR'⟩ := hamCutoffField_eq_zero_of_large hR hc
  exact isBoundedContDiff_of_compact_support (contDiff_hamCutoffField hH hR) hR' n

lemma hamCutoffField_bounds {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ}
    (hR : 0 < R) (hc : IsCoerciveOn H R) :
    ∃ M K : ℝ≥0, (∀ q, ‖hamCutoffField H hR q‖ ≤ M) ∧ LipschitzWith K (hamCutoffField H hR) :=
  isBoundedContDiff_bounds le_rfl (isBoundedContDiff_hamCutoffField hH hR hc 1)

/-- **The global Hamiltonian flow** of `H`, cut off outside `closedBall 0 R` and away from the
band `H ∈ [3/8, 5/8]`. -/
noncomputable def hamFlow {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
    (hc : IsCoerciveOn H R) (t : ℝ) (q : Phase d) : Phase d :=
  odeGlobalFlow (hamCutoffField_bounds hH hR hc).choose_spec.choose_spec.1
    (hamCutoffField_bounds hH hR hc).choose_spec.choose_spec.2 t q

section Flow

variable {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
  (hc : IsCoerciveOn H R)

theorem hamFlow_zero (q : Phase d) : hamFlow hH hR hc 0 q = q :=
  odeGlobalFlow_zero _ _ q

theorem hamFlow_hasDerivAt (q : Phase d) (t : ℝ) :
    HasDerivAt (fun s => hamFlow hH hR hc s q) (hamCutoffField H hR (hamFlow hH hR hc t q)) t :=
  odeGlobalFlow_hasDerivAt _ _ q t

/-- Exact group law `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem hamFlow_add (s t : ℝ) (q : Phase d) :
    hamFlow hH hR hc (s + t) q = hamFlow hH hR hc s (hamFlow hH hR hc t q) :=
  odeGlobalFlow_add _ _ s t q

/-- Every global solution of the cut-off equation is the flow. -/
theorem hamFlow_unique {q : Phase d} {γ : ℝ → Phase d} (h0 : γ 0 = q)
    (hd : ∀ t, HasDerivAt γ (hamCutoffField H hR (γ t)) t) :
    ∀ t, γ t = hamFlow hH hR hc t q :=
  odeGlobalFlow_unique _ _ h0 hd

/-- **Energy conservation**, for all times and all initial data. -/
theorem hamFlow_ham (q : Phase d) (t : ℝ) : H (hamFlow hH hR hc t q) = H q := by
  have hdiff : Differentiable ℝ H := hH.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => H (hamFlow hH hR hc s q)) 0 s := fun s => by
    have h := (hdiff _).hasFDerivAt.comp_hasDerivAt s (hamFlow_hasDerivAt hH hR hc q s)
    rwa [hamCutoffField, fderiv_hamField_smul_eq_zero] at h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [hamFlow_zero] using hconst

/-- **Hamilton's equations** in the ball, on the band `H ∈ [3/8, 5/8]`. -/
theorem hamFlow_hasDerivAt_field {q : Phase d} (hq : H q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(hamFlow hH hR hc t q).1‖ ≤ R) :
    HasDerivAt (fun s => hamFlow hH hR hc s q) (hamField H (hamFlow hH hR hc t q)) t := by
  have hE : H (hamFlow hH hR hc t q) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hamFlow_ham hH hR hc]; exact hq
  have hd := hamFlow_hasDerivAt hH hR hc q t
  rwa [hamCutoffField_eq_field H hR ht hE] at hd

/-- **Uniqueness:** a solution of Hamilton's equations on `[0, T]` that starts on the band and
stays in `closedBall 0 R` coincides with the flow there. -/
theorem hamFlow_eq_of_hamilton {q : Phase d} (hq : H q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} {γ : ℝ → Phase d} (hγ0 : γ 0 = q)
    (hγ : ∀ s ∈ Icc 0 T, ‖(γ s).1‖ ≤ R ∧ HasDerivAt γ (hamField H (γ s)) s) :
    ∀ s ∈ Icc 0 T, γ s = hamFlow hH hR hc s q := by
  have hdiff : Differentiable ℝ H := hH.differentiable (by simp)
  have hcont : ContinuousOn γ (Icc 0 T) := fun s hs => (hγ s hs).2.continuousAt.continuousWithinAt
  have hEγ : ∀ s ∈ Icc 0 T, H (γ s) = H q := by
    have hc' := constant_of_has_deriv_right_zero (f := fun s => H (γ s))
      (hH.continuous.comp_continuousOn hcont) (fun s hs => by
        have h := (hdiff _).hasFDerivAt.comp_hasDerivAt s (hγ s (Ico_subset_Icc_self hs)).2
        have h0 := fderiv_hamField_smul_eq_zero H (γ s) 1
        rw [one_smul] at h0
        rw [h0] at h
        exact h.hasDerivWithinAt)
    intro s hs; rw [hc' s hs, hγ0]
  have hKflow := (hamCutoffField_bounds hH hR hc).choose_spec.choose_spec.2
  refine fun s hs => ODE_solution_unique_of_mem_Icc_right (v := fun _ => hamCutoffField H hR)
    (s := fun _ => univ) (fun _ _ => hKflow.lipschitzOnWith) hcont (fun s hs => ?_)
    (fun _ _ => mem_univ _)
    (fun s _ => (hamFlow_hasDerivAt hH hR hc q s).continuousAt.continuousWithinAt)
    (fun s _ => (hamFlow_hasDerivAt hH hR hc q s).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by rw [hγ0, hamFlow_zero]) hs
  have hs' := Ico_subset_Icc_self hs
  rw [hamCutoffField_eq_field H hR (hγ s hs').1 (by rw [hEγ s hs']; exact hq)]
  exact (hγ s hs').2.hasDerivWithinAt

/-- **Smooth dependence:** the flow is `C^n` jointly in `(q, t)`, for every `n`. -/
theorem hamFlow_contDiff (n : ℕ) :
    ContDiff ℝ n (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (odeGlobalFlow_contDiff 1 le_rfl (isBoundedContDiff_hamCutoffField hH hR hc 1) _ _).of_le
      (by simp)
  · exact odeGlobalFlow_contDiff n hn (isBoundedContDiff_hamCutoffField hH hR hc n) _ _

end Flow

/-! ## The metric Hamiltonian `½ ⟨ξ, G(x) ξ⟩` -/

/-- A smooth cometric field: `G x` is the inverse metric at `x`; symmetric and positive
definite at every point. No conformal, diagonal or flatness structure. -/
structure IsCometric (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

/-- The geodesic Hamiltonian `H(x, ξ) = ½ ⟨ξ, G(x) ξ⟩`. -/
noncomputable def metricHam (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫

lemma contDiff_metricHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (metricHam G) :=
  contDiff_const.mul (contDiff_snd.inner ℝ ((hG.comp contDiff_fst).clm_apply contDiff_snd))

/-- **Coercivity from compactness:** a continuous positive definite field is uniformly positive
on a compact ball, so bounded energy forces bounded momentum. -/
theorem isCoerciveOn_metricHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (R : ℝ) :
    IsCoerciveOn (metricHam G) R := by
  set K : Set (Ed d × Ed d) := closedBall (0 : Ed d) (R + 1) ×ˢ sphere (0 : Ed d) 1
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hf : Continuous (fun p : Ed d × Ed d => ⟪p.2, G p.1 p.2⟫) :=
    continuous_snd.inner ((hG.smooth.continuous.comp continuous_fst).clm_apply continuous_snd)
  by_cases hne : K.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hne hf.continuousOn
    set m := ⟪p₀.2, G p₀.1 p₀.2⟫
    have hm : 0 < m := hG.pos _ _ (by
      intro h; have := hp₀.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; norm_num at this)
    refine ⟨max 1 (3 / (2 * m)), fun q hx hH => ?_⟩
    by_cases hξ : q.2 = 0
    · simp [hξ]
    have hn : 0 < ‖q.2‖ := norm_pos_iff.mpr hξ
    set u : Ed d := ‖q.2‖⁻¹ • q.2
    have hu : (q.1, u) ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hx, by
      simp [u, norm_smul, hn.ne']⟩
    have hmu : m ≤ ⟪u, G q.1 u⟫ := hmin hu
    have hscale : ⟪q.2, G q.1 q.2⟫ = ‖q.2‖ ^ 2 * ⟪u, G q.1 u⟫ := by
      have : q.2 = ‖q.2‖ • u := by simp [u, smul_smul, hn.ne']
      conv_lhs => rw [this]
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have hH' : ‖q.2‖ ^ 2 * m ≤ 3 / 2 := by
      have : ‖q.2‖ ^ 2 * m ≤ ⟪q.2, G q.1 q.2⟫ := by
        rw [hscale]; exact mul_le_mul_of_nonneg_left hmu (by positivity)
      unfold metricHam at hH; linarith
    by_cases h1 : ‖q.2‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  · refine ⟨0, fun q hx _ => ?_⟩
    by_contra hξ
    have hn : 0 < ‖q.2‖ := not_le.mp hξ
    exact hne ⟨(q.1, ‖q.2‖⁻¹ • q.2), by simpa [mem_closedBall, dist_zero_right] using hx, by
      simp [norm_smul, hn.ne']⟩

/-- **Velocity is `G ξ`:** `∂_ξ H(x, ξ) = G(x) ξ` for a symmetric field. -/
theorem momGrad_metricHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (q : Phase d) :
    momGrad (metricHam G) q = G q.1 q.2 := by
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_momGrad]
  have hline : HasDerivAt (fun s : ℝ => q + s • ((0 : Ed d), b)) ((0 : Ed d), b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), b)).const_add q
  have h1 := ((contDiff_metricHam hG.smooth).differentiable (by simp) q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • ((0 : Ed d), b) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  have hpoly : (fun s : ℝ => metricHam G (q + s • ((0 : Ed d), b))) = fun s =>
      1 / 2 * ⟪q.2, G q.1 q.2⟫ + s * ⟪G q.1 q.2, b⟫ + s ^ 2 * (1 / 2 * ⟪b, G q.1 b⟫) := by
    funext s
    have e1 := real_inner_comm (G q.1 q.2) b
    have e2 := hG.symm q.1 q.2 b
    simp only [metricHam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
      add_zero, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [e1, ← e2]; ring
  have h2 : HasDerivAt (fun s : ℝ => metricHam G (q + s • ((0 : Ed d), b))) ⟪G q.1 q.2, b⟫ 0 := by
    rw [hpoly]
    have := (((hasDerivAt_id (0 : ℝ)).mul_const ⟪G q.1 q.2, b⟫).const_add
      (1 / 2 * ⟪q.2, G q.1 q.2⟫)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (1 / 2 * ⟪b, G q.1 b⟫))
    convert this using 1
    · funext s; simp
    · simp
  simp only [zero_smul, add_zero] at h1
  exact h1.unique h2

/-! ## The metric geodesic flow -/

section Metric

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The geodesic flow of the metric `g = G⁻¹`**, in Hamiltonian form on `(x, ξ)`. -/
noncomputable def metricFlow (t : ℝ) (q : Phase d) : Phase d :=
  hamFlow (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) t q

theorem metricFlow_zero (q : Phase d) : metricFlow hG hR 0 q = q := hamFlow_zero _ _ _ q

theorem metricFlow_add (s t : ℝ) (q : Phase d) :
    metricFlow hG hR (s + t) q = metricFlow hG hR s (metricFlow hG hR t q) :=
  hamFlow_add _ _ _ s t q

/-- **Energy conservation:** `½ ⟨ξ, G(x) ξ⟩` is constant along the flow, for all data. -/
theorem metricFlow_ham (q : Phase d) (t : ℝ) :
    metricHam G (metricFlow hG hR t q) = metricHam G q := hamFlow_ham _ _ _ q t

theorem metricFlow_contDiff (n : ℕ) :
    ContDiff ℝ n (fun p : Phase d × ℝ => metricFlow hG hR p.2 p.1) := hamFlow_contDiff _ _ _ n

/-- **Velocity equation:** in the ball, on the band, `ẋ = G(x) ξ`. -/
theorem metricFlow_velocity {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => (metricFlow hG hR s q).1)
      (G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2) t := by
  have hd := hamFlow_hasDerivAt_field _ hR (isCoerciveOn_metricHam hG R) hq ht
  have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd
  simp only [hamField, momGrad_metricHam hG] at this
  exact this

/-- **Momentum equation:** in the ball, on the band, `ξ̇ = -∂_x H`. -/
theorem metricFlow_momentum {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => (metricFlow hG hR s q).2)
      (-posGrad (metricHam G) (metricFlow hG hR t q)) t := by
  have hd := hamFlow_hasDerivAt_field _ hR (isCoerciveOn_metricHam hG R) hq ht
  exact (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd

/-- **Unit speed:** on the shell `H = 1/2`, `⟨ẋ, ξ⟩ = 1`. -/
theorem metricFlow_unitSpeed {q : Phase d} (hq : metricHam G q = 1 / 2) (t : ℝ) :
    ⟪G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2, (metricFlow hG hR t q).2⟫ = 1 := by
  have h := metricFlow_ham hG hR q t
  rw [hq] at h
  unfold metricHam at h
  rw [hG.symm]; linarith

/-- **Unit `g`-speed:** if `g(x) ∘ G(x) = id`, then `⟨ẋ, g(x) ẋ⟩ = 1` on the shell `H = 1/2`. -/
theorem metricFlow_unitSpeed_metric {g : Ed d → Ed d →L[ℝ] Ed d}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d)) {q : Phase d}
    (hq : metricHam G q = 1 / 2) (t : ℝ) :
    ⟪G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2,
      g (metricFlow hG hR t q).1 (G (metricFlow hG hR t q).1 (metricFlow hG hR t q).2)⟫ = 1 := by
  have h := congrArg (fun L : Ed d →L[ℝ] Ed d => L (metricFlow hG hR t q).2)
    (hgG (metricFlow hG hR t q).1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [h]; exact metricFlow_unitSpeed hG hR hq t

end Metric

/-! ## Witnesses -/

/-- The Euclidean cometric `G = I`. -/
noncomputable def flatCometric (d : ℕ) : Ed d → Ed d →L[ℝ] Ed d :=
  fun _ => ContinuousLinearMap.id ℝ (Ed d)

theorem isCometric_flat (d : ℕ) : IsCometric (flatCometric d) where
  smooth := contDiff_const
  symm := by simp [flatCometric]
  pos := fun _ u hu => by
    simp only [flatCometric, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hu) 2

lemma metricHam_flat (q : Phase d) : metricHam (flatCometric d) q = 1 / 2 * ‖q.2‖ ^ 2 := by
  simp [metricHam, flatCometric]

lemma posGrad_flat (q : Phase d) : posGrad (metricHam (flatCometric d)) q = 0 := by
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad, inner_zero_left]
  have hline : HasDerivAt (fun s : ℝ => q + s • (a, (0 : Ed d))) (a, (0 : Ed d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, (0 : Ed d))).const_add q
  have h1 := ((contDiff_metricHam (isCometric_flat d).smooth).differentiable (by simp)
    q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • (a, (0 : Ed d)) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  have hc : (fun s : ℝ => metricHam (flatCometric d) (q + s • (a, (0 : Ed d)))) =
      fun _ => 1 / 2 * ‖q.2‖ ^ 2 := by
    funext s; simp [metricHam_flat]
  simp only [Function.comp_def] at h1
  rw [hc] at h1
  simp only [zero_smul, add_zero] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- **Flat witness:** for `G = I` and `|ξ| = 1`, the flow is the straight line `(x + t ξ, ξ)` as
long as the line stays in `closedBall 0 R`. -/
theorem metricFlow_flat {R : ℝ} (hR : 0 < R) {x ξ : Ed d} (hξ : ‖ξ‖ = 1) {T : ℝ}
    (hline : ∀ s ∈ Icc 0 T, ‖x + s • ξ‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow (isCometric_flat d) hR s (x, ξ) = (x + s • ξ, ξ) := by
  have hq : metricHam (flatCometric d) (x, ξ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_flat]; simp only [hξ]; norm_num
  intro s hs
  refine (hamFlow_eq_of_hamilton _ hR _ hq (γ := fun s => (x + s • ξ, ξ)) (by simp)
    (fun s hs => ⟨hline s hs, ?_⟩) s hs).symm
  have hfield : hamField (metricHam (flatCometric d)) (x + s • ξ, ξ) = (ξ, 0) := by
    simp [hamField, momGrad_metricHam (isCometric_flat d), posGrad_flat, flatCometric]
  rw [hfield]
  exact ((hasDerivAt_id s).smul_const ξ |>.const_add x).prodMk (hasDerivAt_const s ξ)
    |>.congr_deriv (by simp)

/-! ## Conformal bridge: `G = e^{-2μ} I` recovers the conformal flow of AH66G -/

section Conformal

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)

/-- The conformal cometric `e^{-2μ(x)} I`, inverse of `e^{2μ} I`. -/
noncomputable def conformalCometric (μ : Ed d → ℝ) (x : Ed d) : Ed d →L[ℝ] Ed d :=
  Real.exp (-2 * μ x) • ContinuousLinearMap.id ℝ (Ed d)

include hμ in
theorem isCometric_conformal : IsCometric (conformalCometric μ) where
  smooth := ((contDiff_const.mul hμ).exp).smul contDiff_const
  symm := fun x u w => by
    simp [conformalCometric, real_inner_smul_left, real_inner_smul_right]
  pos := fun x u hu => by
    simp only [conformalCometric, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr hu) 2)

lemma metricHam_conformal (q : Phase d) :
    metricHam (conformalCometric μ) q = 1 / 2 * (Real.exp (-2 * μ q.1) * ‖q.2‖ ^ 2) := by
  simp [metricHam, conformalCometric, real_inner_smul_right]

include hμ in
/-- `∂_x H` for the conformal cometric: `-e^{-2μ} |ξ|² ∇μ`. -/
lemma posGrad_conformal (q : Phase d) :
    posGrad (metricHam (conformalCometric μ)) q =
      (-(Real.exp (-2 * μ q.1) * ‖q.2‖ ^ 2)) • gradient μ q.1 := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad, real_inner_smul_left, inner_gradient]
  have hline : HasDerivAt (fun s : ℝ => q + s • (a, (0 : Ed d))) (a, (0 : Ed d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, (0 : Ed d))).const_add q
  have h1 := ((contDiff_metricHam (isCometric_conformal hμ).smooth).differentiable (by simp)
    q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • (a, (0 : Ed d)) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  have hxl : HasDerivAt (fun s : ℝ => q.1 + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q.1
  have hμl : HasDerivAt (fun s : ℝ => μ (q.1 + s • a)) (fderiv ℝ μ q.1 a) 0 := by
    exact (hdiff q.1).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hxl (by simp)
  have h2 : HasDerivAt (fun s : ℝ => metricHam (conformalCometric μ) (q + s • (a, (0 : Ed d))))
      (1 / 2 * (Real.exp (-2 * μ q.1) * (-2 * fderiv ℝ μ q.1 a) * ‖q.2‖ ^ 2)) 0 := by
    have hfun : (fun s : ℝ => metricHam (conformalCometric μ) (q + s • (a, (0 : Ed d)))) =
        fun s => 1 / 2 * (Real.exp (-2 * μ (q.1 + s • a)) * ‖q.2‖ ^ 2) := by
      funext s; simp [metricHam_conformal]
    rw [hfun]
    have := ((((hμl.const_mul (-2)).exp).mul_const (‖q.2‖ ^ 2)).const_mul (1 / 2 : ℝ))
    simpa using this
  rw [h1.unique h2]; ring

/-- Velocity-to-momentum map `(x, v) ↦ (x, e^{2μ(x)} v)`. -/
noncomputable def toMomentum (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.1, Real.exp (2 * μ q.1) • q.2)

lemma exp_neg_two_mul_exp (m : ℝ) : Real.exp (-2 * m) * Real.exp (2 * m) = 1 := by
  rw [← Real.exp_add]; simp

lemma metricHam_toMomentum (p : Phase d) :
    metricHam (conformalCometric μ) (toMomentum μ p) = conformalEnergy μ p / 2 := by
  rw [metricHam_conformal]
  simp only [toMomentum, conformalEnergy, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h := exp_neg_two_mul_exp (μ p.1)
  calc 1 / 2 * (Real.exp (-2 * μ p.1) * (Real.exp (2 * μ p.1) * ‖p.2‖) ^ 2)
      = 1 / 2 * ((Real.exp (-2 * μ p.1) * Real.exp (2 * μ p.1)) *
          (Real.exp (2 * μ p.1) * ‖p.2‖ ^ 2)) := by ring
    _ = _ := by rw [h]; ring

lemma hamBump_half (e : ℝ) : hamBump (e / 2) = energyBump e := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  simp only [hamBump, energyBump, smul_eq_mul]
  congr 1 <;> ring

include hμ in
lemma hamField_toMomentum (p : Phase d) :
    hamField (metricHam (conformalCometric μ)) (toMomentum μ p) =
      (p.2, (Real.exp (2 * μ p.1) * ‖p.2‖ ^ 2) • gradient μ p.1) := by
  have h := exp_neg_two_mul_exp (μ p.1)
  simp only [hamField, momGrad_metricHam (isCometric_conformal hμ), posGrad_conformal hμ,
    toMomentum, conformalCometric, smul_apply, ContinuousLinearMap.id_apply,
    smul_smul, h, one_smul, neg_smul, neg_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  congr 2
  calc Real.exp (-2 * μ p.1) * (Real.exp (2 * μ p.1) * ‖p.2‖) ^ 2
      = (Real.exp (-2 * μ p.1) * Real.exp (2 * μ p.1)) * (Real.exp (2 * μ p.1) * ‖p.2‖ ^ 2) := by
        ring
    _ = _ := by rw [h, one_mul]

include hμ in
/-- The momentum map intertwines the two cut-off fields, everywhere on phase space. -/
lemma hamCutoffField_toMomentum {R : ℝ} (hR : 0 < R) (p : Phase d) :
    hamCutoffField (metricHam (conformalCometric μ)) hR (toMomentum μ p) =
      ((cutoffField μ hR p).1, Real.exp (2 * μ p.1) • (cutoffField μ hR p).2 +
        (Real.exp (2 * μ p.1) * (2 * fderiv ℝ μ p.1 (cutoffField μ hR p).1)) • p.2) := by
  rw [hamCutoffField, hamField_toMomentum hμ, metricHam_toMomentum, hamBump_half]
  simp only [toMomentum, cutoffField, conformalSpray, Prod.smul_fst, Prod.smul_snd, map_smul,
    smul_eq_mul]
  set c := spaceBump hR p.1 * energyBump (conformalEnergy μ p)
  ext1
  · rfl
  · simp only [smul_add, smul_smul]
    simp only [Prod.smul_snd]
    module

/-- **Conformal bridge.** For `G = e^{-2μ} I`, the momentum map `(x, v) ↦ (x, e^{2μ(x)} v)`
conjugates the conformal geodesic flow (AH66G, `conformalGeodesicFlow`) to `metricFlow`, for all
times and all initial data. -/
theorem toMomentum_conformalGeodesicFlow {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    toMomentum μ (conformalGeodesicFlow hμ hR t q) =
      metricFlow (isCometric_conformal hμ) hR t (toMomentum μ q) := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  refine hamFlow_unique _ hR _ (γ := fun s => toMomentum μ (conformalGeodesicFlow hμ hR s q))
    (by simp only [conformalGeodesicFlow_zero]) (fun s => ?_) t
  set γ := fun s => conformalGeodesicFlow hμ hR s q
  have hγ := conformalGeodesicFlow_hasDerivAt hμ hR q s
  have h1 : HasDerivAt (fun s => (γ s).1) (cutoffField μ hR (γ s)).1 s :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s hγ
  have h2 : HasDerivAt (fun s => (γ s).2) (cutoffField μ hR (γ s)).2 s :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s hγ
  have hμt : HasDerivAt (fun s => μ (γ s).1) (fderiv ℝ μ (γ s).1 (cutoffField μ hR (γ s)).1) s :=
    (hdiff _).hasFDerivAt.comp_hasDerivAt s h1
  have he := (hμt.const_mul 2).exp
  have hsm := he.smul h2
  rw [hamCutoffField_toMomentum hμ hR]
  exact h1.prodMk hsm

end Conformal

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
