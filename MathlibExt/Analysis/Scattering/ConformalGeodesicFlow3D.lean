/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/-!
# Geodesic Flow of a Smooth Conformal Metric in 3D (AH66G)

For a smooth conformal factor `μ : ℝ^d → ℝ` (stated for every `d`, with `d = 3` as the
case of interest for boundary rigidity), the metric `g = e^{2μ} I` has geodesic spray on
the phase space `(x, v) ∈ ℝ^d × ℝ^d`

  `ẋ = v,  v̇ = -2 ⟨∇μ(x), v⟩ v + |v|² ∇μ(x)`

and energy `E(x, v) = e^{2μ(x)} |v|²` (the squared `g`-length of `v`).

## Main results
* `conformalEnergy_deriv_spray_eq_zero`: `dE · (c • spray) = 0` pointwise, for every scalar `c`.
* `conformalGeodesicFlow`: a global flow on `ℝ^d × ℝ^d`, built with `odeGlobalFlow` from the
  cut-off field `W = χ(x) ψ(E) • spray`, where `χ` is a smooth bump equal to `1` on the closed
  ball of radius `R` and `ψ` a smooth bump equal to `1` near the energy level `1`.
  `W` is smooth with compact support, so NO bound on the derivatives of `μ` is assumed:
  only `ContDiff ℝ ⊤ μ`.
* `conformalGeodesicFlow_energy`: energy is conserved for all times and all initial data.
* `conformalGeodesicFlow_isGeodesic`: on the unit shell `E = 1`, while `|x| ≤ R`, the flow solves
  the geodesic equation of `g`, with unit `g`-speed.
* `conformalGeodesicFlow_eq_of_isGeodesic`: conversely, every solution of the geodesic equation
  on `[0, T]` starting on the unit shell and staying in the ball IS the flow (uniqueness).
* `conformalGeodesicFlow_contDiff`: the flow is `C^n` jointly in `(x, v, t)` for every `n`.
* Witnesses: for `μ = 0` the flow is the straight line `(x + t v, v)` while it stays in the
  ball (`conformalGeodesicFlow_flat`); for `μ(x) = x₀` in 3D the unit-speed geodesic through
  the origin in direction `e₁` has acceleration `e₀ ≠ 0` (`conformalGeodesicFlow_curved`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

variable {d : ℕ}

/-- Euclidean space `ℝ^d`. -/
abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Phase space `ℝ^d × ℝ^d` of positions and velocities. -/
abbrev Phase (d : ℕ) : Type := Ed d × Ed d

/-- Geodesic spray of the conformal metric `e^{2μ} I`. -/
noncomputable def conformalSpray (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.2, (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1)

/-- Energy `E(x, v) = e^{2μ(x)} |v|²`, the squared `g`-length of `v` at `x`. -/
noncomputable def conformalEnergy (μ : Ed d → ℝ) (q : Phase d) : ℝ :=
  Real.exp (2 * μ q.1) * ‖q.2‖ ^ 2

lemma inner_gradient (μ : Ed d → ℝ) (x v : Ed d) : ⟪gradient μ x, v⟫ = fderiv ℝ μ x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma gradient_apply (μ : Ed d → ℝ) (x : Ed d) (i : Fin d) :
    gradient μ x i = fderiv ℝ μ x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient, EuclideanSpace.inner_single_right]; simp

lemma contDiff_gradient {n : WithTop ℕ∞} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (n + 1) μ) :
    ContDiff ℝ n (gradient μ) := by
  rw [contDiff_euclidean]
  intro i
  simp_rw [gradient_apply]
  exact (hμ.fderiv_right le_rfl).clm_apply contDiff_const

lemma contDiff_conformalSpray {n : WithTop ℕ∞} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (n + 1) μ) :
    ContDiff ℝ n (conformalSpray μ) := by
  have hf : ContDiff ℝ n (fun q : Phase d => fderiv ℝ μ q.1) :=
    (hμ.fderiv_right le_rfl).comp contDiff_fst
  have hg : ContDiff ℝ n (fun q : Phase d => gradient μ q.1) :=
    (contDiff_gradient hμ).comp contDiff_fst
  refine contDiff_snd.prodMk ?_
  refine (((contDiff_const.mul (hf.clm_apply contDiff_snd))).smul contDiff_snd).add ?_
  exact (contDiff_snd.norm_sq ℝ).smul hg

lemma contDiff_conformalEnergy {n : WithTop ℕ∞} {μ : Ed d → ℝ} (hμ : ContDiff ℝ n μ) :
    ContDiff ℝ n (conformalEnergy μ) :=
  ((contDiff_const.mul (hμ.comp contDiff_fst)).exp).mul (contDiff_snd.norm_sq ℝ)

/-- Derivative of the energy along any differentiable phase-space curve. -/
lemma hasDerivAt_conformalEnergy_comp {μ : Ed d → ℝ} (hμ : Differentiable ℝ μ)
    {γ : ℝ → Phase d} {w : Phase d} {t : ℝ} (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun s => conformalEnergy μ (γ s))
      (Real.exp (2 * μ (γ t).1) * (2 * fderiv ℝ μ (γ t).1 w.1) * ‖(γ t).2‖ ^ 2 +
        Real.exp (2 * μ (γ t).1) * (2 * ⟪(γ t).2, w.2⟫)) t := by
  have h1 : HasDerivAt (fun s => (γ s).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun s => (γ s).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hγ
  have hμt : HasDerivAt (fun s => μ (γ s).1) (fderiv ℝ μ (γ t).1 w.1) t :=
    (hμ (γ t).1).hasFDerivAt.comp_hasDerivAt t h1
  have he := ((hμt.const_mul 2).exp)
  have hn := h2.norm_sq
  exact (he.mul hn).congr_deriv (by ring)

/-- **Energy is conserved by every scalar multiple of the spray:** `dE · (c • spray) = 0`. -/
theorem conformalEnergy_deriv_spray_eq_zero (μ : Ed d → ℝ) (q : Phase d) (c : ℝ) :
    Real.exp (2 * μ q.1) * (2 * fderiv ℝ μ q.1 (c • conformalSpray μ q).1) * ‖q.2‖ ^ 2 +
      Real.exp (2 * μ q.1) * (2 * ⟪q.2, (c • conformalSpray μ q).2⟫) = 0 := by
  simp only [conformalSpray, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
    inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm, inner_gradient]
  ring

/-! ## The cut-off field and its global flow -/

/-- Spatial cut-off: `1` on `closedBall 0 R`, `0` outside `ball 0 (R + 1)`. -/
noncomputable def spaceBump {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩

/-- Energy cut-off: `1` on `[3/4, 5/4]`, `0` outside `(1/2, 3/2)`. -/
noncomputable def energyBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The cut-off geodesic field `W = χ(x) ψ(E(x, v)) • spray`. -/
noncomputable def cutoffField (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * energyBump (conformalEnergy μ q)) • conformalSpray μ q

lemma energyBump_one : energyBump (1 : ℝ) = 1 :=
  energyBump.one_of_mem_closedBall (by simp [energyBump])

lemma cutoffField_eq_spray {μ : Ed d → ℝ} {R : ℝ} (hR : 0 < R) {q : Phase d}
    (hq : ‖q.1‖ ≤ R) (hE : conformalEnergy μ q = 1) :
    cutoffField μ hR q = conformalSpray μ q := by
  have hχ : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  simp [cutoffField, hχ, hE, energyBump_one]

lemma cutoffField_eq_zero_of_large {μ : Ed d → ℝ} (hμ : Continuous μ) {R : ℝ} (hR : 0 < R) :
    ∃ R' : ℝ, ∀ q : Phase d, R' ≤ ‖q‖ → cutoffField μ hR q = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Ed d) (R + 1)).exists_bound_of_continuousOn
    hμ.continuousOn
  set B : ℝ := 2 * Real.exp (2 * C) + 1
  refine ⟨max (R + 1) B, fun q hq => ?_⟩
  rw [Prod.norm_def, le_max_iff] at hq
  by_cases hx : R + 1 ≤ ‖q.1‖
  · have : spaceBump hR q.1 = 0 :=
      (spaceBump hR).zero_of_le_dist (by simpa [spaceBump, dist_zero_right] using hx)
    simp [cutoffField, this]
  · push Not at hx
    have hv : B ≤ ‖q.2‖ := by
      rcases hq with hq | hq
      · exact absurd ((le_max_left _ _).trans hq) (not_le.mpr hx)
      · exact (le_max_right _ _).trans hq
    have hB1 : 1 ≤ B := by have := Real.exp_pos (2 * C); linarith
    have hμC : -C ≤ μ q.1 := by
      have := hC q.1 (by simpa [mem_closedBall, dist_zero_right] using hx.le)
      rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (μ q.1)]
    have hv2 : B ≤ ‖q.2‖ ^ 2 := by nlinarith
    have hE : 2 ≤ conformalEnergy μ q := by
      have h1 : Real.exp (-2 * C) ≤ Real.exp (2 * μ q.1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-2 * C) * Real.exp (2 * C) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : 0 < Real.exp (-2 * C) := Real.exp_pos _
      unfold conformalEnergy
      nlinarith [mul_le_mul h1 hv2 (by positivity) (Real.exp_pos _).le]
    have : energyBump (conformalEnergy μ q) = 0 :=
      energyBump.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; simp [energyBump]; linarith)
    simp [cutoffField, this]

lemma contDiff_cutoffField {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffField μ hR) := by
  have hμ' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) μ := by
    simpa using hμ
  unfold cutoffField
  exact (((spaceBump hR).contDiff.comp contDiff_fst).mul
    (energyBump.contDiff.comp (contDiff_conformalEnergy hμ))).smul (contDiff_conformalSpray hμ')

/-- The cut-off field has globally bounded derivatives of every order. -/
lemma isBoundedContDiff_cutoffField {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) (n : ℕ) : IsBoundedContDiff n (cutoffField μ hR) := by
  obtain ⟨R', hR'⟩ := cutoffField_eq_zero_of_large (d := d) hμ.continuous hR
  exact isBoundedContDiff_of_compact_support (contDiff_cutoffField hμ hR) hR' n

lemma cutoffField_bounds {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R) :
    ∃ M K : ℝ≥0, (∀ q, ‖cutoffField μ hR q‖ ≤ M) ∧ LipschitzWith K (cutoffField μ hR) :=
  isBoundedContDiff_bounds le_rfl (isBoundedContDiff_cutoffField hμ hR 1)

/-- **The global geodesic flow** of `e^{2μ} I`, cut off outside `closedBall 0 R` and away
from the unit shell. -/
noncomputable def conformalGeodesicFlow {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  odeGlobalFlow (cutoffField_bounds hμ hR).choose_spec.choose_spec.1
    (cutoffField_bounds hμ hR).choose_spec.choose_spec.2 t q

section Flow

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

theorem conformalGeodesicFlow_zero (q : Phase d) : conformalGeodesicFlow hμ hR 0 q = q :=
  odeGlobalFlow_zero _ _ q

theorem conformalGeodesicFlow_hasDerivAt (q : Phase d) (t : ℝ) :
    HasDerivAt (fun s => conformalGeodesicFlow hμ hR s q)
      (cutoffField μ hR (conformalGeodesicFlow hμ hR t q)) t :=
  odeGlobalFlow_hasDerivAt _ _ q t

/-- Exact group law `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem conformalGeodesicFlow_add (s t : ℝ) (q : Phase d) :
    conformalGeodesicFlow hμ hR (s + t) q =
      conformalGeodesicFlow hμ hR s (conformalGeodesicFlow hμ hR t q) :=
  odeGlobalFlow_add _ _ s t q

/-- **Energy conservation**, for all times and all initial data. -/
theorem conformalGeodesicFlow_energy (q : Phase d) (t : ℝ) :
    conformalEnergy μ (conformalGeodesicFlow hμ hR t q) = conformalEnergy μ q := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hd : ∀ s, HasDerivAt (fun s => conformalEnergy μ (conformalGeodesicFlow hμ hR s q)) 0 s :=
    fun s => by
      have h := hasDerivAt_conformalEnergy_comp hdiff (conformalGeodesicFlow_hasDerivAt hμ hR q s)
      rwa [cutoffField, conformalEnergy_deriv_spray_eq_zero] at h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [conformalGeodesicFlow_zero] using hconst

/-- **Geodesic equation on the unit shell:** if `E(q) = 1` and `|x(t)| ≤ R`, the flow solves
`ẋ = v, v̇ = -2⟨∇μ, v⟩ v + |v|² ∇μ` at time `t`, with unit `g`-speed `e^{2μ(x)} |ẋ|² = 1`. -/
theorem conformalGeodesicFlow_isGeodesic {q : Phase d} (hq : conformalEnergy μ q = 1) {t : ℝ}
    (ht : ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => conformalGeodesicFlow hμ hR s q)
      (conformalSpray μ (conformalGeodesicFlow hμ hR t q)) t ∧
    HasDerivAt (fun s => (conformalGeodesicFlow hμ hR s q).1)
      (conformalGeodesicFlow hμ hR t q).2 t ∧
    HasDerivAt (fun s => (conformalGeodesicFlow hμ hR s q).2)
      ((-2 * fderiv ℝ μ (conformalGeodesicFlow hμ hR t q).1 (conformalGeodesicFlow hμ hR t q).2) •
          (conformalGeodesicFlow hμ hR t q).2 +
        (‖(conformalGeodesicFlow hμ hR t q).2‖ ^ 2) •
          gradient μ (conformalGeodesicFlow hμ hR t q).1) t ∧
    Real.exp (2 * μ (conformalGeodesicFlow hμ hR t q).1) *
      ‖(conformalGeodesicFlow hμ hR t q).2‖ ^ 2 = 1 := by
  have hE : conformalEnergy μ (conformalGeodesicFlow hμ hR t q) = 1 := by
    rw [conformalGeodesicFlow_energy, hq]
  have hd := conformalGeodesicFlow_hasDerivAt hμ hR q t
  rw [cutoffField_eq_spray hR ht hE] at hd
  refine ⟨hd, ?_, ?_, hE⟩
  · exact (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd
  · exact (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd

/-- **Uniqueness:** a solution of the geodesic equation on `[0, T]` that starts on the unit shell
and stays in `closedBall 0 R` coincides with the flow there. -/
theorem conformalGeodesicFlow_eq_of_isGeodesic {q : Phase d} (hq : conformalEnergy μ q = 1)
    {T : ℝ} {γ : ℝ → Phase d} (hγ0 : γ 0 = q)
    (hγ : ∀ s ∈ Icc 0 T, ‖(γ s).1‖ ≤ R ∧ HasDerivAt γ (conformalSpray μ (γ s)) s) :
    ∀ s ∈ Icc 0 T, γ s = conformalGeodesicFlow hμ hR s q := by
  have hdiff : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hcont : ContinuousOn γ (Icc 0 T) := fun s hs => (hγ s hs).2.continuousAt.continuousWithinAt
  have hEγ : ∀ s ∈ Icc 0 T, conformalEnergy μ (γ s) = 1 := by
    have hc := constant_of_has_deriv_right_zero (f := fun s => conformalEnergy μ (γ s))
      ((contDiff_conformalEnergy hμ).continuous.comp_continuousOn hcont) (fun s hs => by
        have h := hasDerivAt_conformalEnergy_comp hdiff (hγ s (Ico_subset_Icc_self hs)).2
        have h0 := conformalEnergy_deriv_spray_eq_zero μ (γ s) 1
        rw [one_smul] at h0
        rw [h0] at h
        exact h.hasDerivWithinAt)
    intro s hs; rw [hc s hs, hγ0, hq]
  obtain ⟨_, K, _, hK⟩ := cutoffField_bounds hμ hR
  have hKflow := (cutoffField_bounds hμ hR).choose_spec.choose_spec.2
  refine fun s hs => ODE_solution_unique_of_mem_Icc_right (v := fun _ => cutoffField μ hR)
    (s := fun _ => univ) (fun _ _ => hKflow.lipschitzOnWith) hcont (fun s hs => ?_)
    (fun _ _ => mem_univ _)
    (fun s _ => (conformalGeodesicFlow_hasDerivAt hμ hR q s).continuousAt.continuousWithinAt)
    (fun s _ => (conformalGeodesicFlow_hasDerivAt hμ hR q s).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by rw [hγ0, conformalGeodesicFlow_zero]) hs
  have hs' := Ico_subset_Icc_self hs
  rw [cutoffField_eq_spray hR (hγ s hs').1 (hEγ s hs')]
  exact (hγ s hs').2.hasDerivWithinAt

/-- **Smooth dependence:** the flow is `C^n` jointly in `(x, v, t)`, for every `n`. -/
theorem conformalGeodesicFlow_contDiff (n : ℕ) :
    ContDiff ℝ n (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (odeGlobalFlow_contDiff 1 le_rfl (isBoundedContDiff_cutoffField hμ hR 1) _ _).of_le
      (by simp)
  · exact odeGlobalFlow_contDiff n hn (isBoundedContDiff_cutoffField hμ hR n) _ _

end Flow

/-! ## Witnesses -/

lemma contDiff_zero_fun : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Ed d => (0 : ℝ)) := contDiff_const

/-- **Flat witness:** for `μ = 0` and `|v| = 1`, the flow is the straight line `(x + t v, v)` as
long as the line stays in `closedBall 0 R`. -/
theorem conformalGeodesicFlow_flat {R : ℝ} (hR : 0 < R) {x v : Ed d} (hv : ‖v‖ = 1) {T : ℝ}
    (hline : ∀ s ∈ Icc 0 T, ‖x + s • v‖ ≤ R) :
    ∀ s ∈ Icc 0 T,
      conformalGeodesicFlow (d := d) contDiff_zero_fun hR s (x, v) = (x + s • v, v) := by
  have hq : conformalEnergy (fun _ : Ed d => (0 : ℝ)) (x, v) = 1 := by
    simp [conformalEnergy, hv]
  intro s hs
  refine (conformalGeodesicFlow_eq_of_isGeodesic contDiff_zero_fun hR hq
    (γ := fun s => (x + s • v, v))
    (by simp) (fun s hs => ⟨hline s hs, ?_⟩) s hs).symm
  have hspray : conformalSpray (fun _ : Ed d => (0 : ℝ)) (x + s • v, v) = (v, 0) := by
    simp [conformalSpray, gradient]
  rw [hspray]
  exact ((hasDerivAt_id s).smul_const v |>.const_add x).prodMk (hasDerivAt_const s v)
    |>.congr_deriv (by simp)

/-- The linear conformal factor `μ(x) = x₀` on `ℝ³`. -/
noncomputable def linearFactor : Ed 3 → ℝ := fun x => x 0

lemma contDiff_linearFactor : ContDiff ℝ (⊤ : ℕ∞) linearFactor :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

/-- **Curved witness:** for `g = e^{2 x₀} I` on `ℝ³`, the unit-speed geodesic through the origin
with direction `e₁` has acceleration `e₀ ≠ 0` at time `0`, so it is not a straight line. -/
theorem conformalGeodesicFlow_curved {R : ℝ} (hR : 0 < R) :
    let q : Phase 3 := (0, EuclideanSpace.single 1 1)
    conformalEnergy linearFactor q = 1 ∧
    HasDerivAt (fun s => (conformalGeodesicFlow contDiff_linearFactor hR s q).2)
      (EuclideanSpace.single 0 1) 0 ∧ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
  intro q
  have hq : conformalEnergy linearFactor q = 1 := by
    simp [q, conformalEnergy, linearFactor]
  refine ⟨hq, ?_, by simp⟩
  have h0 : ‖(conformalGeodesicFlow contDiff_linearFactor hR 0 q).1‖ ≤ R := by
    rw [conformalGeodesicFlow_zero]; simpa [q] using hR.le
  have h := (conformalGeodesicFlow_isGeodesic contDiff_linearFactor hR hq h0).2.2.1
  rw [conformalGeodesicFlow_zero] at h
  have hf : fderiv ℝ linearFactor = fun _ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := by
    funext y; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
  have hg : gradient linearFactor (0 : Ed 3) = EuclideanSpace.single 0 1 := by
    ext i; rw [gradient_apply, hf]; fin_cases i <;> simp
  convert h using 1
  simp [q, hf, hg]

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
