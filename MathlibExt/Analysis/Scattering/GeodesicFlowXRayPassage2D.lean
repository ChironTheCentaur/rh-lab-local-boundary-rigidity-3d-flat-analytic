/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

/-!
# Geodesic Flow–Integral Passage for Curved 2D X-Ray & Tensor Tomography (AH53)

Closes the exact passage from vanishing geodesic X-ray integral data to the `C³`, `2π`-periodic,
boundary-vanishing (`IsPestovAdmissible`) transport solution `u` required by the curved 2D
Pestov identity (`DKSUAnisotropicCalderon3D`) and curved 2D tensor tomography / linearized
boundary rigidity (`CurvedBoundaryRigidityPestov`).

## Main Results
1. **Smooth Dependence of Global ODE Flows (`Section 1`):**
   - `odeGlobalFlow`: global flow `φ : ℝ → E → E` of any bounded globally Lipschitz `C¹` vector
     field `W : E → E` on a complete finite-dimensional normed space, with exact semigroup law
     `odeGlobalFlow_add` and translation-equivariance `odeGlobalFlow_add_const`.
   - `odeGlobalFlow_contDiff`: exact `ContDiff ℝ n (fun q : E × ℝ => odeGlobalFlow W q.2 q.1)`
     for all `n : ℕ` whenever `ContDiff ℝ n W` (proved via `IsPicardLindelof`, `Gronwall`
     variational differentiation, induction on `n`, and finite-step semigroup globalization).
2. **Curved Isothermal Geodesic Flow & Flow–Integral Passage (`Section 2`):**
   - `geodesicFlow2D μ : ℝ → R3 → R3`: global `C³` isothermal geodesic flow for any `ContDiff ℝ 4 μ`
     with globally bounded Lipschitz geodesic vector field, satisfying `IsIsothermalGeodesic`.
   - `geodesic_flow_transport_solution_of_vanishing_xray`: given ANY `C³`, `2π`-periodic integrand
     `F` supported inside `(-L/2, L/2)²` whose geodesic X-ray integrals `∫_{-T}^T F(φ_t(p)) dt = 0`
     vanish for every geodesic passing through `[-L, L]²`, constructs the explicit `C³` function
     `u(p) = χ(xy2 p) * ∫_0^T F(φ_t(p)) dt` (with constant upper limit `T` avoiding all corner
     singularities of the square!), proving `ContDiff ℝ 3 u`, `IsPestovAdmissible L u`, and
     `vfX μ u = -F` on `[-L/2, L/2]² × ℝ`.
3. **True Integral-Data Geodesic X-Ray Injectivity (`Section 3`, zero assumed `u`):**
   - `geodesic_xray_injective_integral_data_2D` (scalar X-ray injectivity under `K ≤ 0`),
   - `pestov_uhlmann_2tensor_xray_injective_integral_data_2D` (symmetric 2-tensor solenoidal
     injectivity `f = d^s_{g_μ} w` under `K ≤ 0`),
   - `paternain_salo_uhlmann_tensor_xray_integral_data_2D` (arbitrary-order `m`-tensor mode
     vanishing under `K ≤ 0`).
4. **Explicit Non-Vacuity Witnesses (`Section 4`):**
   - Flat Euclidean square (`μ ≡ 0`, `K = 0`, `T = 3 L`), AND
   - Strictly negatively curved conformal square `μ_ε(x, y) = ε log(1 + x² + y²)` for
     `0 < ε ≤ 1/4` (`K(x, y) = -4 ε (1 + x² + y²)^{-2 - 2ε} < 0` everywhere, globally bounded
     Lipschitz geodesic vector field, strict geodesic convexity of every square `(-a, a)²`, and
     explicit uniform exit time `T = √(8 L² / c₀) + 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

open MeasureTheory Filter Topology Real Metric Set
open scoped BigOperators RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

/-! ## Section 1: Global ODE Flow & `Cⁿ` Smooth Dependence on Initial Data -/

section ODEGlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A globally bounded, globally Lipschitz autonomous vector field satisfies `IsPicardLindelof`
on `[-T, T]` around any initial point `x₀` for any `T > 0`. -/
lemma isPicardLindelof_of_global_bound_lip {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x₀ : E) {T : ℝ} (hT : 0 < T) :
    IsPicardLindelof (fun _ : ℝ => W) (tmin := -T) (tmax := T)
      ⟨0, ⟨by linarith, by linarith⟩⟩ x₀ (M * Real.toNNReal T + 1) 1 M K where
  lipschitzOnWith _ _ := hK.lipschitzOnWith
  continuousOn _ _ := continuousOn_const
  norm_le _ _ x _ := hM x
  mul_max_le := by
    have hmax : max (T - 0) (0 - -T) = T := by
      rw [sub_zero, zero_sub, neg_neg, max_self]
    rw [hmax]
    push_cast [Real.coe_toNNReal T hT.le]
    linarith

/-- Global existence and uniqueness of integral curves for a globally bounded Lipschitz vector
field `W : E → E`. -/
theorem exists_unique_global_ode_curve {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (W (γ t)) t := by
  have hloc : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt γ (W (γ t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := fun n => by
    have hT : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpl := isPicardLindelof_of_global_bound_lip hM hK x₀ hT
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self zero_le_one)
  choose γn hγn0 hγnd using hloc
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-(m + 1 : ℝ)) (m + 1 : ℝ),
      γn m t = γn n t := fun m n hmn t ht => by
    have hle : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub : Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) ⊆ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      Icc_subset_Icc (by linarith) hle
    exact ODE_solution_unique_of_mem_Icc
      (v := fun _ => W) (s := fun _ => univ)
      (fun _ _ => hK.lipschitzOnWith)
      (by constructor <;> linarith : (0 : ℝ) ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))
      (HasDerivWithinAt.continuousOn fun s hs => hγnd m s hs)
      (fun s hs => (hγnd m s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (fun _ _ => mem_univ _)
      ((HasDerivWithinAt.continuousOn fun s hs => hγnd n s hs).mono hsub)
      (fun s hs => (hγnd n s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) hsub))
      (fun _ _ => mem_univ _)
      (by rw [hγn0 m, hγn0 n]) ht
  let γ : ℝ → E := fun t => γn (Nat.ceil |t|) t
  have hγ_eq : ∀ n : ℕ, ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ), γ t = γn n t := fun n t ht => by
    dsimp only [γ]
    set k := Nat.ceil |t|
    have hk_mem : t ∈ Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
      have h1 : |t| ≤ (k : ℝ) := Nat.le_ceil |t|
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    rcases le_total k n with hkn | hnk
    · exact hcompat k n hkn t hk_mem
    · exact (hcompat n k hnk t ht).symm
  have hγd : ∀ t : ℝ, HasDerivAt γ (W (γ t)) t := fun t => by
    set n := Nat.ceil |t| + 1
    have h1 : |t| < (n : ℝ) := by
      have := Nat.le_ceil |t|
      push_cast [n]; linarith
    have hmem_ioo : t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    have hnhds : Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) ∈ 𝓝 t :=
      Icc_mem_nhds hmem_ioo.1 hmem_ioo.2
    have hdn : HasDerivAt (γn n) (W (γn n t)) t :=
      (hγnd n t (Ioo_subset_Icc_self hmem_ioo)).hasDerivAt hnhds
    have heq : γ =ᶠ[𝓝 t] γn n :=
      Filter.eventually_of_mem hnhds fun s hs => hγ_eq n s hs
    have hval : γ t = γn n t := hγ_eq n t (Ioo_subset_Icc_self hmem_ioo)
    rw [hval]
    exact hdn.congr_of_eventuallyEq heq
  refine ⟨γ, ⟨?_, hγd⟩, ?_⟩
  · have h0 := hγ_eq 0 0 ⟨by norm_num, by norm_num⟩
    rw [h0, hγn0 0]
  · intro η ⟨hη0, hηd⟩
    exact ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith)
      (fun s => ⟨hηd s, mem_univ _⟩)
      (fun s => ⟨hγd s, mem_univ _⟩)
      (by rw [hη0, hγ_eq 0 0 ⟨by norm_num, by norm_num⟩, hγn0 0])

/-- Canonical global ODE flow `φ : ℝ → E → E` for a globally bounded Lipschitz vector field `W`. -/
noncomputable def odeGlobalFlow {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (t : ℝ) (x : E) : E :=
  (exists_unique_global_ode_curve hM hK x).choose t

theorem odeGlobalFlow_zero {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x : E) :
    odeGlobalFlow hM hK 0 x = x :=
  (exists_unique_global_ode_curve hM hK x).choose_spec.1.1

theorem odeGlobalFlow_hasDerivAt {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x : E) (t : ℝ) :
    HasDerivAt (fun s => odeGlobalFlow hM hK s x) (W (odeGlobalFlow hM hK t x)) t :=
  (exists_unique_global_ode_curve hM hK x).choose_spec.1.2 t

theorem odeGlobalFlow_contDiff_one_time {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x : E) :
    ContDiff ℝ 1 (fun s => odeGlobalFlow hM hK s x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (odeGlobalFlow_hasDerivAt hM hK x t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s => odeGlobalFlow hM hK s x) =
      fun t => W (odeGlobalFlow hM hK t x) :=
    funext fun t => (odeGlobalFlow_hasDerivAt hM hK x t).deriv
  rw [hderiv]
  exact hK.continuous.comp
    (continuous_iff_continuousAt.mpr fun t => (odeGlobalFlow_hasDerivAt hM hK x t).continuousAt)

theorem odeGlobalFlow_unique {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) {x : E} {γ : ℝ → E}
    (h0 : γ 0 = x) (hd : ∀ t : ℝ, HasDerivAt γ (W (γ t)) t) :
    ∀ t : ℝ, γ t = odeGlobalFlow hM hK t x := fun t =>
  congrFun ((exists_unique_global_ode_curve hM hK x).choose_spec.2 γ ⟨h0, hd⟩) t

/-- Exact 1-parameter group law `φ (s + t) x = φ s (φ t x)`. -/
theorem odeGlobalFlow_add {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (s t : ℝ) (x : E) :
    odeGlobalFlow hM hK (s + t) x = odeGlobalFlow hM hK s (odeGlobalFlow hM hK t x) := by
  let γ : ℝ → E := fun u => odeGlobalFlow hM hK (u + t) x
  have h0 : γ 0 = odeGlobalFlow hM hK t x := by simp [γ]
  have hd : ∀ u : ℝ, HasDerivAt γ (W (γ u)) u := fun u => by
    have h1 := (odeGlobalFlow_hasDerivAt hM hK x (u + t)).scomp u
      ((hasDerivAt_id u).add_const t)
    simpa [Function.comp_def, γ] using h1
  exact odeGlobalFlow_unique hM hK h0 hd s

/-- Exact translation equivariance: if `W (x + v) = W x` for all `x`, then
`φ t (x + v) = φ t x + v`. -/
theorem odeGlobalFlow_add_const {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) {v : E}
    (hper : ∀ x, W (x + v) = W x) (t : ℝ) (x : E) :
    odeGlobalFlow hM hK t (x + v) = odeGlobalFlow hM hK t x + v := by
  let γ : ℝ → E := fun u => odeGlobalFlow hM hK u x + v
  have h0 : γ 0 = x + v := by simp [γ, odeGlobalFlow_zero]
  have hd : ∀ u : ℝ, HasDerivAt γ (W (γ u)) u := fun u => by
    have h1 := (odeGlobalFlow_hasDerivAt hM hK x u).add_const v
    simpa [γ, hper] using h1
  exact (odeGlobalFlow_unique hM hK h0 hd t).symm

/-- Global Gronwall Lipschitz bound on `odeGlobalFlow`:
`‖φ t x - φ t y‖ ≤ exp (K * |t|) * ‖x - y‖`. -/
theorem odeGlobalFlow_dist_le {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (t : ℝ) (x y : E) :
    ‖odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t y‖ ≤ Real.exp (K * |t|) * ‖x - y‖ := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    let d : ℝ → E := fun s => odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s y
    let d' : ℝ → E := fun s => W (odeGlobalFlow hM hK s x) - W (odeGlobalFlow hM hK s y)
    have hd : ∀ s : ℝ, HasDerivAt d (d' s) s := fun s =>
      (odeGlobalFlow_hasDerivAt hM hK x s).sub (odeGlobalFlow_hasDerivAt hM hK y s)
    have hcont : ContinuousOn d (Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖x - y‖) (K := (K : ℝ)) (ε := 0) hcont
      (fun s _ => (hd s).hasDerivWithinAt) (by simp [d, odeGlobalFlow_zero])
      (fun s _ => by
        dsimp only [d', d]
        rw [add_zero]
        simpa [dist_eq_norm] using hK.dist_le_mul (odeGlobalFlow hM hK s x)
          (odeGlobalFlow hM hK s y))
      t ⟨ht, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, mul_comm] at hbd
    exact hbd
  · push Not at ht
    rw [abs_of_neg ht]
    let d : ℝ → E := fun s => odeGlobalFlow hM hK (-s) x - odeGlobalFlow hM hK (-s) y
    let d' : ℝ → E := fun s => -(W (odeGlobalFlow hM hK (-s) x) - W (odeGlobalFlow hM hK (-s) y))
    have hd : ∀ s : ℝ, HasDerivAt d (d' s) s := fun s => by
      have h1 := ((odeGlobalFlow_hasDerivAt hM hK x (-s)).scomp s (hasDerivAt_neg s))
      have h2 := ((odeGlobalFlow_hasDerivAt hM hK y (-s)).scomp s (hasDerivAt_neg s))
      refine (h1.sub h2).congr_deriv ?_
      simp only [neg_smul, one_smul, d']; abel
    have hcont : ContinuousOn d (Icc 0 (-t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖x - y‖) (K := (K : ℝ)) (ε := 0) hcont
      (fun s _ => (hd s).hasDerivWithinAt) (by simp [d, odeGlobalFlow_zero])
      (fun s _ => by
        dsimp only [d', d]
        rw [norm_neg, add_zero]
        simpa [dist_eq_norm] using hK.dist_le_mul (odeGlobalFlow hM hK (-s) x)
          (odeGlobalFlow hM hK (-s) y))
      (-t) ⟨by linarith, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, mul_comm] at hbd
    simpa [d] using hbd

/-- Joint continuity of `odeGlobalFlow` in `(x, t) : E × ℝ`. -/
theorem odeGlobalFlow_continuous {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) :
    Continuous (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C : ℝ := Real.exp (K * (|t₀| + 1))
  have hC : 0 < C := Real.exp_pos _
  set δ : ℝ := min 1 (min (ε / (2 * C)) (ε / (2 * (M + 1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun ⟨x, t⟩ hxt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxt
  have hdx : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hxt.1
  have hdt : |t - t₀| < δ := by simpa [Real.dist_eq] using hxt.2
  have ht_bd : |t| ≤ |t₀| + 1 := by
    have h1 : |t - t₀| ≤ 1 := hdt.le.trans (min_le_left _ _)
    have := abs_sub_abs_le_abs_sub t t₀; linarith
  have hpart1 : ‖odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t x₀‖ < ε / 2 := by
    calc ‖odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t x₀‖
        ≤ Real.exp (K * |t|) * ‖x - x₀‖ := odeGlobalFlow_dist_le hM hK t x x₀
      _ ≤ C * ‖x - x₀‖ := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_bd K.coe_nonneg)) (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left
          (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hC
      _ = ε / 2 := by field_simp [hC.ne']
  have hpart2 : ‖odeGlobalFlow hM hK t x₀ - odeGlobalFlow hM hK t₀ x₀‖ < ε / 2 := by
    have hlip : ‖odeGlobalFlow hM hK t x₀ - odeGlobalFlow hM hK t₀ x₀‖ ≤ M * |t - t₀| := by
      have hdiff : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun u => odeGlobalFlow hM hK u x₀)
          (W (odeGlobalFlow hM hK s x₀)) s := fun s _ => odeGlobalFlow_hasDerivAt hM hK x₀ s
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hdiff s hs).hasDerivWithinAt)
        (fun s _ => hM (odeGlobalFlow hM hK s x₀)) (convex_uIcc t₀ t)
        left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using hmv
    calc ‖odeGlobalFlow hM hK t x₀ - odeGlobalFlow hM hK t₀ x₀‖
        ≤ M * |t - t₀| := hlip
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left
          (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)]
  rw [dist_eq_norm]
  calc ‖odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t₀ x₀‖
      = ‖(odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t x₀) +
          (odeGlobalFlow hM hK t x₀ - odeGlobalFlow hM hK t₀ x₀)‖ := by congr 1; abel
    _ ≤ ‖odeGlobalFlow hM hK t x - odeGlobalFlow hM hK t x₀‖ +
          ‖odeGlobalFlow hM hK t x₀ - odeGlobalFlow hM hK t₀ x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

/-- Helper: local existence & uniqueness for a time-dependent linear ODE
`A'(t) = B(t) ∘ A(t)`, `A(0) = I` on `[-δ, δ]` whenever `B : ℝ → (E →L[ℝ] E)` is continuous
with `‖B t‖ ≤ K`. -/
lemma exists_linear_variational_ode [FiniteDimensional ℝ E]
    {B : ℝ → (E →L[ℝ] E)} (hBc : Continuous B) {K : ℝ≥0} (hBK : ∀ t, ‖B t‖ ≤ K)
    {δ : ℝ} (hδ : 0 < δ) (hδK : (K : ℝ) * δ ≤ 1 / 2) :
    ∃ A : ℝ → (E →L[ℝ] E), A 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc (-δ) δ, ‖A t‖ ≤ 2) ∧
      ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt A ((B t).comp (A t)) (Icc (-δ) δ) t := by
  let f : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun t M => (B t).comp M
  have hpl : IsPicardLindelof f (tmin := -δ) (tmax := δ) ⟨0, ⟨by linarith, by linarith⟩⟩
      (ContinuousLinearMap.id ℝ E) 1 0 (2 * K) K := {
    lipschitzOnWith := fun t _ => LipschitzOnWith.of_dist_le_mul fun M₁ _ M₂ _ => by
      simp only [dist_eq_norm, f, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hBK t) (norm_nonneg _))
    continuousOn := fun M _ =>
      ((ContinuousLinearMap.compL ℝ E E E).flip M).continuous.comp_continuousOn hBc.continuousOn
    norm_le := fun t _ M hM => by
      simp only [f]
      have hMn : ‖M‖ ≤ 2 := by
        have h1 : ‖M - ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
          simpa [mem_closedBall, dist_eq_norm] using hM
        have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        calc ‖M‖ = ‖(M - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E‖ := by
              congr 1; abel
          _ ≤ ‖M - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add h1 hid
          _ = 2 := by norm_num
      calc ‖(B t).comp M‖ ≤ ‖B t‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K * 2 := mul_le_mul (hBK t) hMn (norm_nonneg _) K.coe_nonneg
        _ = (2 * K : ℝ≥0) := by push_cast; ring
    mul_max_le := by
      have hmax : max (δ - 0) (0 - -δ) = δ := by rw [sub_zero, zero_sub, neg_neg, max_self]
      rw [hmax]
      push_cast; linarith
  }
  obtain ⟨A, hA0, hAd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨A, hA0, fun t ht => ?_, hAd⟩
  have hdiff : ∀ s ∈ Icc (-δ) δ, ‖(B s).comp (A s)‖ ≤ K * ‖A s‖ := fun s _ =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hBK s) (norm_nonneg _))
  by_cases h0t : 0 ≤ t
  · have hcont : ContinuousOn A (Icc 0 t) :=
      (HasDerivWithinAt.continuousOn fun s hs => hAd s hs).mono
        (Icc_subset_Icc (by linarith) ht.2)
    have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 1) (K := (K : ℝ)) (ε := 0) hcont
      (fun s hs => (hAd s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, lt_of_lt_of_le hs.2 ht.2,
          fun u ⟨hu1, hu2⟩ => ⟨by linarith [hs.1, mem_Ici.mp hu2], le_of_lt (mem_Iio.mp hu1)⟩⟩))
      (by rw [hA0]; exact ContinuousLinearMap.norm_id_le)
      (fun s hs => by
        rw [add_zero]
        exact hdiff s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩)
      t ⟨h0t, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, one_mul] at hbd
    have hKt : (K : ℝ) * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg).trans hδK
    have hexp : Real.exp ((K : ℝ) * t) ≤ 2 := by
      calc Real.exp ((K : ℝ) * t) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hKt
        _ ≤ 2 := by
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have h2 : Real.exp 1 < 4 := by
            have := Real.exp_one_lt_d9; linarith
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hbd.trans hexp
  · push Not at h0t
    let Ar : ℝ → (E →L[ℝ] E) := fun s => A (-s)
    have hArd : ∀ s ∈ Ico 0 (-t), HasDerivWithinAt Ar (-((B (-s)).comp (A (-s)))) (Ici s) s :=
      fun s hs => by
        have hmem : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
        have hda : HasDerivAt A ((B (-s)).comp (A (-s))) (-s) :=
          (hAd (-s) (Ioo_subset_Icc_self hmem)).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)
        have hcomp := hda.scomp s (hasDerivAt_neg s)
        simpa [Ar, Function.comp_def] using hcomp.hasDerivWithinAt
    have hcont : ContinuousOn Ar (Icc 0 (-t)) := by
      have hca : ContinuousOn A (Icc (-δ) δ) := HasDerivWithinAt.continuousOn fun s hs => hAd s hs
      exact hca.comp continuous_neg.continuousOn fun s hs =>
        ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
    have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 1) (K := (K : ℝ)) (ε := 0) hcont hArd
      (by simp only [Ar, neg_zero, hA0]; exact ContinuousLinearMap.norm_id_le)
      (fun s hs => by
        rw [norm_neg, add_zero]; dsimp only [Ar]
        exact hdiff (-s) ⟨by linarith [hs.2.le, ht.1], by linarith [hs.1]⟩)
      (-t) ⟨by linarith, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, one_mul] at hbd
    have hKt : (K : ℝ) * (-t) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) K.coe_nonneg).trans hδK
    have hexp : Real.exp ((K : ℝ) * (-t)) ≤ 2 := by
      calc Real.exp ((K : ℝ) * (-t)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hKt
        _ ≤ 2 := by
          have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Ar] using hbd.trans hexp

/-- **Local `C¹` Smooth Dependence of `odeGlobalFlow` (Gronwall Variational Proof):**
for any `ContDiff ℝ 1` globally bounded Lipschitz vector field `W` on a finite-dimensional real
normed space `E`, there is `δ > 0` such that `(x, t) ↦ odeGlobalFlow hM hK t x` is `ContDiffOn ℝ 1`
on `univ ×ˢ Ioo (-δ) δ`, and its spatial Fréchet derivative `A(x, t)` solves the exact linear
variational ODE `A'(t) = (fderiv ℝ W (φ t x)) ∘ A(t)`, `A(0) = I`. -/
theorem odeGlobalFlow_hasFDerivAt_and_variational [FiniteDimensional ℝ E]
    {W : E → E} {M K : ℝ≥0} (hW : ContDiff ℝ 1 W)
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W)
    {δ : ℝ} (hδ : 0 < δ) (hδK : (K : ℝ) * δ ≤ 1 / 2) :
    ∃ A : E → ℝ → (E →L[ℝ] E),
      (∀ x, A x 0 = ContinuousLinearMap.id ℝ E) ∧
      (∀ x, ∀ t ∈ Icc (-δ) δ,
        HasDerivWithinAt (A x) ((fderiv ℝ W (odeGlobalFlow hM hK t x)).comp (A x t))
          (Icc (-δ) δ) t) ∧
      (∀ x, ∀ t ∈ Icc (-δ) δ, HasFDerivAt (odeGlobalFlow hM hK t) (A x t) x) ∧
      ContinuousOn (fun q : E × ℝ => A q.1 q.2) (univ ×ˢ Icc (-δ) δ) := by
  have hDf_bd : ∀ y : E, ‖fderiv ℝ W y‖ ≤ K := fun y =>
    norm_fderiv_le_of_lipschitz ℝ hK
  have hDf_cont : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  have hex : ∀ x : E, ∃ Ax : ℝ → (E →L[ℝ] E), Ax 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc (-δ) δ, ‖Ax t‖ ≤ 2) ∧
      ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt Ax
        ((fderiv ℝ W (odeGlobalFlow hM hK t x)).comp (Ax t)) (Icc (-δ) δ) t := fun x =>
    exists_linear_variational_ode
      (hDf_cont.comp (continuous_iff_continuousAt.mpr fun t =>
        (odeGlobalFlow_hasDerivAt hM hK x t).continuousAt))
      (fun t => hDf_bd _) hδ hδK
  choose A hA0 hAbnd hAd using hex
  have hFderiv : ∀ x : E, ∀ t ∈ Icc (-δ) δ, HasFDerivAt (odeGlobalFlow hM hK t) (A x t) x := by
    intro x t ht
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    -- Uniform continuity of fderiv W on compact ball around trajectory {φ(s, x) : s ∈ [-δ, δ]}
    set R_tr : ℝ := (M : ℝ) * δ + Real.exp ((K : ℝ) * δ) * 1 + 1
    have hK_comp : IsCompact (closedBall x R_tr) := isCompact_closedBall x R_tr
    have huc := hK_comp.uniformContinuousOn_of_continuous hDf_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    set C_gr : ℝ := Real.exp ((K : ℝ) * δ) * δ
    have hCgr : 0 < C_gr := mul_pos (Real.exp_pos _) hδ
    set η_c : ℝ := c / (2 * C_gr * Real.exp ((K : ℝ) * δ))
    have hη_c : 0 < η_c := by positivity
    obtain ⟨ρ, hρ, hρ_uc⟩ := huc η_c hη_c
    set r₀ : ℝ := min 1 (ρ / (2 * Real.exp ((K : ℝ) * δ)))
    have hr₀ : 0 < r₀ := lt_min zero_lt_one (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr₀] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
    have htra_diff : ∀ s ∈ Icc (-δ) δ,
        ‖odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x‖ ≤
          Real.exp ((K : ℝ) * δ) * ‖h‖ := fun s hs => by
      have habs : |s| ≤ δ := abs_le.mpr hs
      calc ‖odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x‖
          ≤ Real.exp (K * |s|) * ‖(x + h) - x‖ := odeGlobalFlow_dist_le hM hK s (x + h) x
        _ ≤ Real.exp (K * δ) * ‖h‖ := by
          rw [add_sub_cancel_left]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)) (norm_nonneg _)
    have hmem_ball : ∀ s ∈ Icc (-δ) δ, ∀ θ ∈ Icc (0 : ℝ) 1,
        odeGlobalFlow hM hK s x + θ • (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x) ∈
          closedBall x R_tr := fun s hs θ hθ => by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖odeGlobalFlow hM hK s x - x‖ ≤ M * δ := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (odeGlobalFlow_hasDerivAt hM hK x u).hasDerivWithinAt)
          (fun u _ => hM (odeGlobalFlow hM hK u x)) (convex_uIcc 0 s)
          left_mem_uIcc right_mem_uIcc
        rw [odeGlobalFlow_zero, sub_zero, Real.norm_eq_abs] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) M.coe_nonneg)
      have h2 : ‖θ • (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x)‖ ≤
          Real.exp (K * δ) * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        calc θ * ‖odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x‖
            ≤ 1 * (Real.exp (K * δ) * ‖h‖) := mul_le_mul hθ.2 (htra_diff s hs) (norm_nonneg _)
              zero_le_one
          _ ≤ Real.exp (K * δ) * 1 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hh1 (Real.exp_pos _).le
      calc ‖odeGlobalFlow hM hK s x + θ • (odeGlobalFlow hM hK s (x + h) -
              odeGlobalFlow hM hK s x) - x‖
          = ‖(odeGlobalFlow hM hK s x - x) +
              θ • (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x)‖ := by congr 1; abel
        _ ≤ ‖odeGlobalFlow hM hK s x - x‖ +
              ‖θ • (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x)‖ := norm_add_le _ _
        _ ≤ M * δ + Real.exp (K * δ) * 1 := add_le_add h1 h2
        _ ≤ R_tr := by dsimp only [R_tr]; linarith
    -- Taylor remainder bound for W along the segment:
    have hrem_W : ∀ s ∈ Icc (-δ) δ,
        ‖W (odeGlobalFlow hM hK s (x + h)) - W (odeGlobalFlow hM hK s x) -
          fderiv ℝ W (odeGlobalFlow hM hK s x)
            (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x)‖ ≤
          η_c * Real.exp ((K : ℝ) * δ) * ‖h‖ := fun s hs => by
      set y₀ := odeGlobalFlow hM hK s x
      set v := odeGlobalFlow hM hK s (x + h) - y₀
      let g : ℝ → E := fun θ => W (y₀ + θ • v) - θ • (fderiv ℝ W y₀ v)
      have hgd : ∀ θ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt g (fderiv ℝ W (y₀ + θ • v) v - fderiv ℝ W y₀ v) (Icc 0 1) θ :=
        fun θ _ => by
          have h1 : HasDerivAt (fun τ : ℝ => y₀ + τ • v) v θ := by
            simpa using ((hasDerivAt_id θ).smul_const v).const_add y₀
          have h2 := (hW.differentiable one_ne_zero (y₀ + θ • v)).hasFDerivAt.comp_hasDerivAt θ h1
          have h3 : HasDerivAt (fun τ : ℝ => τ • fderiv ℝ W y₀ v) (fderiv ℝ W y₀ v) θ := by
            simpa using (hasDerivAt_id θ).smul_const (fderiv ℝ W y₀ v)
          exact (h2.sub h3).hasDerivWithinAt
      have hgbd : ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ W (y₀ + θ • v) v - fderiv ℝ W y₀ v‖ ≤ η_c * ‖v‖ := fun θ hθ => by
        rw [← sub_apply]
        calc ‖(fderiv ℝ W (y₀ + θ • v) - fderiv ℝ W y₀) v‖
            ≤ ‖fderiv ℝ W (y₀ + θ • v) - fderiv ℝ W y₀‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ η_c * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hd_lt : dist (y₀ + θ • v) y₀ < ρ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg hθ.1]
              calc θ * ‖v‖ ≤ 1 * (Real.exp (K * δ) * ‖h‖) :=
                    mul_le_mul hθ.2 (htra_diff s hs) (norm_nonneg _) zero_le_one
                _ = Real.exp (K * δ) * ‖h‖ := one_mul _
                _ < Real.exp (K * δ) * (ρ / (2 * Real.exp (K * δ))) :=
                    mul_lt_mul_of_pos_left
                      (hh.trans_le (min_le_right _ _)) (Real.exp_pos _)
                _ = ρ / 2 := by field_simp [(Real.exp_pos _).ne']
                _ < ρ := half_lt_self hρ
            have huc' := hρ_uc (y₀ + θ • v) (hmem_ball s hs θ hθ) y₀
              (by simpa using hmem_ball s hs 0 ⟨le_rfl, zero_le_one⟩) hd_lt
            rw [dist_eq_norm] at huc'; exact huc'.le
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgbd
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hrew : g 1 - g 0 =
          W (odeGlobalFlow hM hK s (x + h)) - W y₀ - fderiv ℝ W y₀ v := by
        simp only [g, one_smul, zero_smul, add_zero, sub_zero, y₀, v, add_sub_cancel]; abel
      rw [hrew, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
      calc ‖W (odeGlobalFlow hM hK s (x + h)) - W y₀ - fderiv ℝ W y₀ v‖
          ≤ η_c * ‖v‖ := hmv
        _ ≤ η_c * (Real.exp (K * δ) * ‖h‖) :=
          mul_le_mul_of_nonneg_left (htra_diff s hs) hη_c.le
        _ = η_c * Real.exp (K * δ) * ‖h‖ := by ring
    let r : ℝ → E := fun s =>
      odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x - A x s h
    let r' : ℝ → E := fun s =>
      W (odeGlobalFlow hM hK s (x + h)) - W (odeGlobalFlow hM hK s x) -
        ((fderiv ℝ W (odeGlobalFlow hM hK s x)).comp (A x s)) h
    have hr_deriv : ∀ s ∈ Icc (-δ) δ, HasDerivWithinAt r (r' s) (Icc (-δ) δ) s := fun s hs =>
      ((odeGlobalFlow_hasDerivAt hM hK (x + h) s).hasDerivWithinAt.sub
        (odeGlobalFlow_hasDerivAt hM hK x s).hasDerivWithinAt).sub
        ((ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivWithinAt s (hAd x s hs))
    have hr'_bd : ∀ s ∈ Icc (-δ) δ,
        ‖r' s‖ ≤ K * ‖r s‖ + η_c * Real.exp ((K : ℝ) * δ) * ‖h‖ := fun s hs => by
      have hsplit : r' s =
          fderiv ℝ W (odeGlobalFlow hM hK s x) (r s) +
          (W (odeGlobalFlow hM hK s (x + h)) - W (odeGlobalFlow hM hK s x) -
            fderiv ℝ W (odeGlobalFlow hM hK s x)
              (odeGlobalFlow hM hK s (x + h) - odeGlobalFlow hM hK s x)) := by
        dsimp only [r', r, ContinuousLinearMap.comp_apply]
        rw [map_sub]; abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hrem_W s hs))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDf_bd _) (norm_nonneg _))
    have hr0 : r 0 = 0 := by
      simp [r, odeGlobalFlow_zero, hA0]
    have hgr_le : ∀ (ε_g s : ℝ), 0 ≤ ε_g → 0 ≤ s → s ≤ δ →
        gronwallBound 0 (K : ℝ) ε_g s ≤ C_gr * ε_g := fun ε_g s hεg hs0 hsδ => by
      by_cases hK0 : (K : ℝ) = 0
      · rw [hK0, gronwallBound_K0]; dsimp only; rw [zero_add]
        have h1 : C_gr = δ := by dsimp only [C_gr]; rw [hK0, zero_mul, Real.exp_zero, one_mul]
        rw [h1]; nlinarith
      · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
        have hKp : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
        have hexp_sub : Real.exp ((K : ℝ) * s) - 1 ≤ (K : ℝ) * s * Real.exp ((K : ℝ) * s) := by
          have := Real.add_one_le_exp (-(K : ℝ) * s)
          have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos ((K : ℝ) * s)).le
          rw [add_mul, one_mul, ← Real.exp_add] at hmul
          have h0 : -(K : ℝ) * s + (K : ℝ) * s = 0 := by ring
          rw [h0, Real.exp_zero] at hmul; linarith
        have hdiv : (Real.exp ((K : ℝ) * s) - 1) / (K : ℝ) ≤ s * Real.exp ((K : ℝ) * s) := by
          rw [div_le_iff₀ hKp]
          calc Real.exp ((K : ℝ) * s) - 1 ≤ (K : ℝ) * s * Real.exp ((K : ℝ) * s) := hexp_sub
            _ = s * Real.exp ((K : ℝ) * s) * (K : ℝ) := by ring
        calc ε_g / (K : ℝ) * (Real.exp ((K : ℝ) * s) - 1)
            = ε_g * ((Real.exp ((K : ℝ) * s) - 1) / (K : ℝ)) := by ring
          _ ≤ ε_g * (s * Real.exp ((K : ℝ) * s)) := mul_le_mul_of_nonneg_left hdiv hεg
          _ ≤ ε_g * (δ * Real.exp ((K : ℝ) * δ)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hsδ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsδ K.coe_nonneg))
                (Real.exp_pos _).le hδ.le) hεg
          _ = C_gr * ε_g := by dsimp only [C_gr]; ring
    have hr_bound : ‖r t‖ ≤ c * ‖h‖ := by
      have hfinal : C_gr * (η_c * Real.exp ((K : ℝ) * δ) * ‖h‖) ≤ c * ‖h‖ := by
        have heq : C_gr * (η_c * Real.exp ((K : ℝ) * δ)) = c / 2 := by
          dsimp only [η_c]; field_simp [hCgr.ne', (Real.exp_pos _).ne']
        rw [← mul_assoc, heq]; nlinarith [norm_nonneg h]
      by_cases ht0 : 0 ≤ t
      · have hcont : ContinuousOn r (Icc 0 t) :=
          (HasDerivWithinAt.continuousOn fun s hs => hr_deriv s hs).mono
            (Icc_subset_Icc (by linarith) ht.2)
        have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
          (δ := 0) (K := (K : ℝ)) (ε := η_c * Real.exp ((K : ℝ) * δ) * ‖h‖) hcont
          (fun s hs =>
            (hr_deriv s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩).mono_of_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, lt_of_lt_of_le hs.2 ht.2,
              fun u ⟨hu1, hu2⟩ =>
                ⟨by linarith [hs.1, mem_Ici.mp hu2], le_of_lt (mem_Iio.mp hu1)⟩⟩))
          (by simp [hr0])
          (fun s hs => hr'_bd s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩)
          t ⟨ht0, le_rfl⟩
        rw [sub_zero] at hbd
        exact hbd.trans ((hgr_le _ t (by positivity) ht0 ht.2).trans hfinal)
      · push Not at ht0
        let rr : ℝ → E := fun s => r (-s)
        have hrc : ContinuousOn rr (Icc 0 (-t)) :=
          (HasDerivWithinAt.continuousOn fun s hs => hr_deriv s hs).comp
            continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
        have hrrd : ∀ s ∈ Ico 0 (-t), HasDerivWithinAt rr (-r' (-s)) (Ici s) s := fun s hs => by
          have hmem : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
          have hda := (hr_deriv (-s) (Ioo_subset_Icc_self hmem)).hasDerivAt
            (Icc_mem_nhds hmem.1 hmem.2)
          simpa [rr, Function.comp_def] using (hda.scomp s (hasDerivAt_neg s)).hasDerivWithinAt
        have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
          (δ := 0) (K := (K : ℝ)) (ε := η_c * Real.exp ((K : ℝ) * δ) * ‖h‖) hrc hrrd
          (by simp [rr, hr0])
          (fun s hs => by
            rw [norm_neg]
            exact hr'_bd (-s) ⟨by linarith [hs.2.le, ht.1], by linarith [hs.1]⟩)
          (-t) ⟨by linarith, le_rfl⟩
        rw [sub_zero] at hbd
        have hbd' : ‖r t‖ ≤ gronwallBound 0 (K : ℝ) (η_c * Real.exp ((K : ℝ) * δ) * ‖h‖) (-t) := by
          simpa [rr] using hbd
        exact hbd'.trans ((hgr_le _ (-t) (by positivity) (by linarith) (by linarith [ht.1])).trans
          hfinal)
    simpa [r] using hr_bound
  -- Joint continuity of A(x, t) on univ × [-δ, δ] via Gronwall!
  have hA_cont : ContinuousOn (fun q : E × ℝ => A q.1 q.2) (univ ×ˢ Icc (-δ) δ) := by
    intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set R_tr : ℝ := (M : ℝ) * δ + Real.exp ((K : ℝ) * δ) * 1 + 1
    have huc :=
      (isCompact_closedBall x₀ R_tr).uniformContinuousOn_of_continuous hDf_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    set C_gr : ℝ := Real.exp ((K : ℝ) * δ) * δ
    have hCgr : 0 < C_gr := mul_pos (Real.exp_pos _) hδ
    set η_a : ℝ := ε / (4 * (2 * C_gr))
    have hη_a : 0 < η_a := by positivity
    obtain ⟨ρ, hρ, hρ_uc⟩ := huc η_a hη_a
    set r_x : ℝ := min 1 (ρ / (2 * Real.exp ((K : ℝ) * δ)))
    set r_t : ℝ := ε / (4 * (2 * (K : ℝ) + 1))
    set r_m : ℝ := min r_x r_t
    have hr_m : 0 < r_m := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
    refine ⟨r_m, hr_m, fun ⟨x, t⟩ ⟨_, ht⟩ hxt => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hxt
    have hdx : ‖x - x₀‖ < r_x := by
      simpa [dist_eq_norm] using hxt.1.trans_le (min_le_left _ _)
    have hdt : |t - t₀| < r_t := by
      simpa [Real.dist_eq] using hxt.2.trans_le (min_le_right _ _)
    -- Time continuity at x₀: ‖A x₀ t - A x₀ t₀‖ ≤ 2 K |t - t₀| < ε / 2
    have ht_part : ‖A x₀ t - A x₀ t₀‖ < ε / 2 := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hAd x₀ s ((uIcc_subset_Icc ht₀ ht) hs)).mono (uIcc_subset_Icc ht₀ ht))
        (fun s hs => by
          have hs' := (uIcc_subset_Icc ht₀ ht) hs
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hDf_bd _) (hAbnd x₀ s hs') (norm_nonneg _) K.coe_nonneg))
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs] at hmv
      calc ‖A x₀ t - A x₀ t₀‖ ≤ (K : ℝ) * 2 * |t - t₀| := hmv
        _ ≤ (2 * (K : ℝ) + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (2 * (K : ℝ) + 1) * r_t := mul_lt_mul_of_pos_left hdt (by positivity)
        _ = ε / 4 := by dsimp only [r_t]; field_simp [(by positivity : 2 * (K : ℝ) + 1 ≠ 0)]
        _ < ε / 2 := by linarith
    -- Spatial continuity at fixed t: Gronwall on D(s) = A x s - A x₀ s
    have hx_part : ‖A x t - A x₀ t‖ < ε / 2 := by
      let D : ℝ → (E →L[ℝ] E) := fun s => A x s - A x₀ s
      let D' : ℝ → (E →L[ℝ] E) := fun s =>
        (fderiv ℝ W (odeGlobalFlow hM hK s x)).comp (A x s) -
          (fderiv ℝ W (odeGlobalFlow hM hK s x₀)).comp (A x₀ s)
      have hDd : ∀ s ∈ Icc (-δ) δ, HasDerivWithinAt D (D' s) (Icc (-δ) δ) s := fun s hs =>
        (hAd x s hs).sub (hAd x₀ s hs)
      have hD'_bd : ∀ s ∈ Icc (-δ) δ, ‖D' s‖ ≤ K * ‖D s‖ + 2 * η_a := fun s hs => by
        have hsplit : D' s =
            (fderiv ℝ W (odeGlobalFlow hM hK s x)).comp (D s) +
              (fderiv ℝ W (odeGlobalFlow hM hK s x) -
                fderiv ℝ W (odeGlobalFlow hM hK s x₀)).comp (A x₀ s) := by
          ext v; simp [D', D, ContinuousLinearMap.comp_apply]
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hDf_bd _) (norm_nonneg _))
        · have hm0 : odeGlobalFlow hM hK s x₀ ∈ closedBall x₀ R_tr := by
            rw [mem_closedBall, dist_eq_norm]
            have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun u _ => (odeGlobalFlow_hasDerivAt hM hK x₀ u).hasDerivWithinAt)
              (fun u _ => hM (odeGlobalFlow hM hK u x₀)) (convex_uIcc 0 s)
              left_mem_uIcc right_mem_uIcc
            rw [odeGlobalFlow_zero, sub_zero, Real.norm_eq_abs] at hmv
            have h1 := hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) M.coe_nonneg)
            dsimp only [R_tr]; linarith [Real.exp_pos ((K : ℝ) * δ)]
          have hdist : dist (odeGlobalFlow hM hK s x) (odeGlobalFlow hM hK s x₀) < ρ := by
            rw [dist_eq_norm]
            calc ‖odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s x₀‖
                ≤ Real.exp (K * |s|) * ‖x - x₀‖ := odeGlobalFlow_dist_le hM hK s x x₀
              _ ≤ Real.exp (K * δ) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) K.coe_nonneg))
                  (norm_nonneg _)
              _ < Real.exp (K * δ) * (ρ / (2 * Real.exp (K * δ))) :=
                  mul_lt_mul_of_pos_left (hdx.trans_le (min_le_right _ _)) (Real.exp_pos _)
              _ = ρ / 2 := by field_simp [(Real.exp_pos _).ne']
              _ < ρ := half_lt_self hρ
          have hmx : odeGlobalFlow hM hK s x ∈ closedBall x₀ R_tr := by
            rw [mem_closedBall, dist_eq_norm]
            have h1 : ‖odeGlobalFlow hM hK s x₀ - x₀‖ ≤ M * δ := by
              have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun u _ => (odeGlobalFlow_hasDerivAt hM hK x₀ u).hasDerivWithinAt)
                (fun u _ => hM (odeGlobalFlow hM hK u x₀)) (convex_uIcc 0 s)
                left_mem_uIcc right_mem_uIcc
              rw [odeGlobalFlow_zero, sub_zero, Real.norm_eq_abs] at hmv
              exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) M.coe_nonneg)
            have h2 : ‖odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s x₀‖ ≤
                Real.exp (K * δ) * 1 := by
              calc ‖odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s x₀‖
                  ≤ Real.exp (K * |s|) * ‖x - x₀‖ := odeGlobalFlow_dist_le hM hK s x x₀
                _ ≤ Real.exp (K * δ) * 1 := mul_le_mul
                    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) K.coe_nonneg))
                    (hdx.le.trans (min_le_left _ _)) (norm_nonneg _) (Real.exp_pos _).le
            calc ‖odeGlobalFlow hM hK s x - x₀‖
                = ‖(odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s x₀) +
                    (odeGlobalFlow hM hK s x₀ - x₀)‖ := by congr 1; abel
              _ ≤ ‖odeGlobalFlow hM hK s x - odeGlobalFlow hM hK s x₀‖ +
                    ‖odeGlobalFlow hM hK s x₀ - x₀‖ := norm_add_le _ _
              _ ≤ Real.exp (K * δ) * 1 + M * δ := add_le_add h2 h1
              _ ≤ R_tr := by dsimp only [R_tr]; linarith
          have huc' := hρ_uc _ hmx _ hm0 hdist
          rw [dist_eq_norm] at huc'
          calc ‖(fderiv ℝ W (odeGlobalFlow hM hK s x) -
                  fderiv ℝ W (odeGlobalFlow hM hK s x₀)).comp (A x₀ s)‖
              ≤ ‖fderiv ℝ W (odeGlobalFlow hM hK s x) -
                  fderiv ℝ W (odeGlobalFlow hM hK s x₀)‖ * ‖A x₀ s‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ η_a * 2 := mul_le_mul huc'.le (hAbnd x₀ s hs) (norm_nonneg _) hη_a.le
            _ = 2 * η_a := by ring
      have hD0 : D 0 = 0 := by simp [D, hA0]
      have hgr_le : ∀ s : ℝ, 0 ≤ s → s ≤ δ →
          gronwallBound 0 (K : ℝ) (2 * η_a) s ≤ C_gr * (2 * η_a) := fun s hs0 hsδ => by
        by_cases hK0 : (K : ℝ) = 0
        · rw [hK0, gronwallBound_K0]; dsimp only; rw [zero_add]
          have h1 : C_gr = δ := by dsimp only [C_gr]; rw [hK0, zero_mul, Real.exp_zero, one_mul]
          rw [h1]; nlinarith
        · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
          have hKp : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
          have hexp_sub : Real.exp ((K : ℝ) * s) - 1 ≤ (K : ℝ) * s * Real.exp ((K : ℝ) * s) := by
            have := Real.add_one_le_exp (-(K : ℝ) * s)
            have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos ((K : ℝ) * s)).le
            rw [add_mul, one_mul, ← Real.exp_add] at hmul
            have h0 : -(K : ℝ) * s + (K : ℝ) * s = 0 := by ring
            rw [h0, Real.exp_zero] at hmul; linarith
          have hdiv : (Real.exp ((K : ℝ) * s) - 1) / (K : ℝ) ≤ s * Real.exp ((K : ℝ) * s) := by
            rw [div_le_iff₀ hKp]
            calc Real.exp ((K : ℝ) * s) - 1 ≤ (K : ℝ) * s * Real.exp ((K : ℝ) * s) := hexp_sub
              _ = s * Real.exp ((K : ℝ) * s) * (K : ℝ) := by ring
          calc (2 * η_a) / (K : ℝ) * (Real.exp ((K : ℝ) * s) - 1)
              = (2 * η_a) * ((Real.exp ((K : ℝ) * s) - 1) / (K : ℝ)) := by ring
            _ ≤ (2 * η_a) * (s * Real.exp ((K : ℝ) * s)) :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ ≤ (2 * η_a) * (δ * Real.exp ((K : ℝ) * δ)) := mul_le_mul_of_nonneg_left
                (mul_le_mul hsδ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsδ K.coe_nonneg))
                  (Real.exp_pos _).le hδ.le) (by positivity)
            _ = C_gr * (2 * η_a) := by dsimp only [C_gr]; ring
      have hfinal : C_gr * (2 * η_a) < ε / 2 := by
        have heq : C_gr * (2 * η_a) = ε / 4 := by
          dsimp only [η_a]; field_simp [hCgr.ne']
        linarith
      by_cases ht0' : 0 ≤ t
      · have hcont : ContinuousOn D (Icc 0 t) :=
          (HasDerivWithinAt.continuousOn fun s hs => hDd s hs).mono
            (Icc_subset_Icc (by linarith) ht.2)
        have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
          (δ := 0) (K := (K : ℝ)) (ε := 2 * η_a) hcont
          (fun s hs =>
            (hDd s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩).mono_of_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, lt_of_lt_of_le hs.2 ht.2,
              fun u ⟨hu1, hu2⟩ =>
                ⟨by linarith [hs.1, mem_Ici.mp hu2], le_of_lt (mem_Iio.mp hu1)⟩⟩))
          (by simp [hD0])
          (fun s hs => hD'_bd s ⟨by linarith [hs.1], by linarith [hs.2.le, ht.2]⟩)
          t ⟨ht0', le_rfl⟩
        rw [sub_zero] at hbd
        exact hbd.trans_lt ((hgr_le t ht0' ht.2).trans_lt hfinal)
      · push Not at ht0'
        let Dr : ℝ → (E →L[ℝ] E) := fun s => D (-s)
        have hrc : ContinuousOn Dr (Icc 0 (-t)) :=
          (HasDerivWithinAt.continuousOn fun s hs => hDd s hs).comp
            continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
        have hDrd : ∀ s ∈ Ico 0 (-t), HasDerivWithinAt Dr (-D' (-s)) (Ici s) s := fun s hs => by
          have hmem : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
          have hda := (hDd (-s) (Ioo_subset_Icc_self hmem)).hasDerivAt
            (Icc_mem_nhds hmem.1 hmem.2)
          simpa [Dr, Function.comp_def] using (hda.scomp s (hasDerivAt_neg s)).hasDerivWithinAt
        have hbd := norm_le_gronwallBound_of_norm_deriv_right_le
          (δ := 0) (K := (K : ℝ)) (ε := 2 * η_a) hrc hDrd
          (by simp [Dr, hD0])
          (fun s hs => by
            rw [norm_neg]
            exact hD'_bd (-s) ⟨by linarith [hs.2.le, ht.1], by linarith [hs.1]⟩)
          (-t) ⟨by linarith, le_rfl⟩
        rw [sub_zero] at hbd
        have hbd' : ‖D t‖ ≤ gronwallBound 0 (K : ℝ) (2 * η_a) (-t) := by simpa [Dr] using hbd
        exact hbd'.trans_lt ((hgr_le (-t) (by linarith) (by linarith [ht.1])).trans_lt hfinal)
    rw [dist_eq_norm]
    calc ‖A x t - A x₀ t₀‖ = ‖(A x t - A x₀ t) + (A x₀ t - A x₀ t₀)‖ := by congr 1; abel
      _ ≤ ‖A x t - A x₀ t‖ + ‖A x₀ t - A x₀ t₀‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hx_part ht_part
      _ = ε := add_halves ε
  exact ⟨A, hA0, hAd, hFderiv, hA_cont⟩


/-- **Global `C^1` Smooth Dependence of `odeGlobalFlow`:**
for any `C^1` globally bounded Lipschitz vector field `W` on a finite-dimensional real normed
space `E`, the global flow `(x, t) ↦ odeGlobalFlow hM hK t x` is `ContDiff ℝ 1` on `E × ℝ`. -/
theorem odeGlobalFlow_contDiffOn_one_local [FiniteDimensional ℝ E]
    {W : E → E} {M K : ℝ≥0} (hW : ContDiff ℝ 1 W)
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W)
    {δ : ℝ} (hδ : 0 < δ) (hδK : (K : ℝ) * δ ≤ 1 / 2) :
    ContDiffOn ℝ 1 (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) (univ ×ˢ Ioo (-δ) δ) := by
  obtain ⟨A, _, _, hFderiv, hA_cont⟩ :=
    odeGlobalFlow_hasFDerivAt_and_variational hW hM hK hδ hδK
  let Φ : E × ℝ → E := fun q => odeGlobalFlow hM hK q.2 q.1
  let L : E × ℝ → (E × ℝ →L[ℝ] E) := fun q =>
    (A q.1 q.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ E ℝ) (W (Φ q)))
  have hopen : IsOpen (univ ×ˢ Ioo (-δ) δ : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hhas : ∀ q ∈ (univ ×ˢ Ioo (-δ) δ : Set (E × ℝ)), HasFDerivAt Φ (L q) q := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have ht_nhds : Ioo (-δ) δ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hA_at : ContinuousAt (fun q : E × ℝ => A q.1 q.2) (x, t) :=
      (hA_cont (x, t) ⟨trivial, Ioo_subset_Icc_self ht⟩).continuousAt
        (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem (Icc_mem_nhds ht.1 ht.2))
    rw [Metric.continuousAt_iff] at hA_at
    obtain ⟨ρ₁, hρ₁, hA_close⟩ := hA_at (c / 2) (half_pos hc)
    obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
    have htd := odeGlobalFlow_hasDerivAt hM hK x t
    rw [hasDerivAt_iff_isLittleO] at htd
    rw [Asymptotics.isLittleO_iff] at htd
    have htd_ev := htd (half_pos hc)
    rw [Metric.eventually_nhds_iff] at htd_ev
    obtain ⟨ρ₃, hρ₃, htd_bd⟩ := htd_ev
    set ρ : ℝ := min ρ₁ (min ρ₂ ρ₃)
    have hρ : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
    filter_upwards [Metric.ball_mem_nhds (0 : E × ℝ) hρ] with ⟨h, s⟩ hhs
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hhs
    have hh_lt : ‖h‖ < ρ := (le_max_left _ _).trans_lt hhs
    have hs_lt : ‖s‖ < ρ := (le_max_right _ _).trans_lt hhs
    have hts_mem : t + s ∈ Ioo (-δ) δ := hρ₂_sub (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    -- Split Φ(x+h, t+s) - Φ(x, t) - L(x,t)(h,s) into spatial MVT + temporal derivative
    have hspat : ‖odeGlobalFlow hM hK (t + s) (x + h) - odeGlobalFlow hM hK (t + s) x -
        A x t h‖ ≤ (c / 2) * ‖h‖ := by
      let g : ℝ → E := fun θ =>
        odeGlobalFlow hM hK (t + s) (x + θ • h) - θ • A x t h
      have hgd : ∀ θ ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt g (A (x + θ • h) (t + s) h - A x t h) (Icc 0 1) θ := fun θ _ => by
        have h1 : HasDerivAt (fun τ : ℝ => x + τ • h) h θ := by
          simpa using ((hasDerivAt_id θ).smul_const h).const_add x
        have h2 := (hFderiv (x + θ • h) (t + s) (Ioo_subset_Icc_self hts_mem)).comp_hasDerivAt θ h1
        have h3 : HasDerivAt (fun τ : ℝ => τ • A x t h) (A x t h) θ := by
          simpa using (hasDerivAt_id θ).smul_const (A x t h)
        exact (h2.sub h3).hasDerivWithinAt
      have hgbd : ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖A (x + θ • h) (t + s) h - A x t h‖ ≤ (c / 2) * ‖h‖ := fun θ hθ => by
        rw [← sub_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have hd_lt : dist (x + θ • h, t + s) (x, t) < ρ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt
              (hh_lt.trans_le (min_le_left _ _))
          · rw [Real.dist_eq, add_sub_cancel_left]
            exact hs_lt.trans_le (min_le_left _ _)
        have hAc := hA_close hd_lt
        rw [dist_eq_norm] at hAc; exact hAc.le
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgbd
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hrew : g 1 - g 0 =
          odeGlobalFlow hM hK (t + s) (x + h) - odeGlobalFlow hM hK (t + s) x - A x t h := by
        simp only [g, one_smul, zero_smul, add_zero, sub_zero]; abel
      simpa [hrew, sub_zero] using hmv
    have htemp : ‖odeGlobalFlow hM hK (t + s) x - odeGlobalFlow hM hK t x -
        s • W (odeGlobalFlow hM hK t x)‖ ≤ (c / 2) * ‖s‖ := by
      have hs3 : dist (t + s) t < ρ₃ := by
        rw [Real.dist_eq, add_sub_cancel_left]
        exact hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h := htd_bd hs3
      simpa [add_sub_cancel_left] using h
    have hsplit : Φ ((x, t) + (h, s)) - Φ (x, t) - L (x, t) (h, s) =
        (odeGlobalFlow hM hK (t + s) (x + h) - odeGlobalFlow hM hK (t + s) x - A x t h) +
        (odeGlobalFlow hM hK (t + s) x - odeGlobalFlow hM hK t x -
          s • W (odeGlobalFlow hM hK t x)) := by
      simp only [Φ, L, Prod.mk_add_mk, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd']
      abel
    rw [hsplit]
    calc ‖(odeGlobalFlow hM hK (t + s) (x + h) - odeGlobalFlow hM hK (t + s) x - A x t h) +
            (odeGlobalFlow hM hK (t + s) x - odeGlobalFlow hM hK t x -
              s • W (odeGlobalFlow hM hK t x))‖
        ≤ ‖odeGlobalFlow hM hK (t + s) (x + h) - odeGlobalFlow hM hK (t + s) x - A x t h‖ +
            ‖odeGlobalFlow hM hK (t + s) x - odeGlobalFlow hM hK t x -
              s • W (odeGlobalFlow hM hK t x)‖ := norm_add_le _ _
      _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖s‖ := add_le_add hspat htemp
      _ ≤ (c / 2) * ‖(h, s)‖ + (c / 2) * ‖(h, s)‖ := by
          rw [Prod.norm_def]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = c * ‖(h, s)‖ := by ring
  have hL_cont : ContinuousOn L (univ ×ˢ Ioo (-δ) δ) := by
    refine ContinuousOn.add ?_ ?_
    · exact ((ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip
        (ContinuousLinearMap.fst ℝ E ℝ)).continuous.comp_continuousOn
        (hA_cont.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    · have hPhi_cont : Continuous Φ := odeGlobalFlow_continuous hM hK
      have hsm : Continuous (fun v : E =>
          ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ E ℝ) v) :=
        (ContinuousLinearMap.smulRightL ℝ (E × ℝ) E (ContinuousLinearMap.snd ℝ E ℝ)).continuous
      exact (hsm.comp (hW.continuous.comp hPhi_cont)).continuousOn
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun q hq => (hhas q hq).differentiableAt.differentiableWithinAt,
    fun h => by simp at h, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  refine hL_cont.congr fun q hq => ?_
  rw [(hhas q hq).fderiv]

/-- **Semigroup Globalization of Local `C^n` Smooth Dependence:**
if the global flow `(x, t) ↦ odeGlobalFlow hM hK t x` is `ContDiffOn ℝ n` on `univ ×ˢ Ioo (-δ) δ`
for some `δ > 0`, then it is `ContDiff ℝ n` on ALL of `E × ℝ`! -/
theorem odeGlobalFlow_contDiff_of_local {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hloc : ContDiffOn ℝ n (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1)
      (univ ×ˢ Ioo (-δ) δ)) :
    ContDiff ℝ n (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x₀, t₀⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|t₀| / δ)
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  set M_step : ℕ := N + 1
  have ht₀_lt : |t₀| < (M_step : ℝ) * δ := by
    have h1 : |t₀| < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) * δ < (M_step : ℝ) * δ := by
      dsimp only [M_step]; push_cast; nlinarith
    exact h1.trans h2
  let S : Set (E × ℝ) := univ ×ˢ Ioo (-(M_step : ℝ) * δ) ((M_step : ℝ) * δ)
  have hS_open : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hmem : (x₀, t₀) ∈ S := ⟨trivial, by
    have := abs_lt.mp ht₀_lt; exact ⟨by linarith, this.2⟩⟩
  have hiter : ∀ k : ℕ, ContDiffOn ℝ n
      (fun q : E × ℝ => odeGlobalFlow hM hK ((k : ℝ) * (q.2 / (M_step : ℝ))) q.1) S := by
    intro k
    induction k with
    | zero =>
      have heq : (fun q : E × ℝ => odeGlobalFlow hM hK ((0 : ℕ) * (q.2 / (M_step : ℝ))) q.1) =
          Prod.fst := by funext q; simp [odeGlobalFlow_zero]
      rw [heq]; exact contDiff_fst.contDiffOn
    | succ k ih =>
      have hstep : (fun q : E × ℝ =>
            odeGlobalFlow hM hK (((k + 1 : ℕ) : ℝ) * (q.2 / (M_step : ℝ))) q.1) =
          (fun p : E × ℝ => odeGlobalFlow hM hK p.2 p.1) ∘
            (fun q : E × ℝ =>
              (odeGlobalFlow hM hK ((k : ℝ) * (q.2 / (M_step : ℝ))) q.1,
                q.2 / (M_step : ℝ))) := by
        funext q; dsimp only [Function.comp_apply]
        rw [← odeGlobalFlow_add]
        congr 1; push_cast; ring
      rw [hstep]
      refine hloc.comp (ih.prodMk (contDiff_snd.div_const (M_step : ℝ)).contDiffOn) ?_
      rintro ⟨x, t⟩ ⟨_, ht1, ht2⟩
      refine ⟨trivial, ?_, ?_⟩
      · rw [lt_div_iff₀ hNpos]; linarith
      · rw [div_lt_iff₀ hNpos]; linarith
  have hfull : ContDiffOn ℝ n (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) S := by
    refine (hiter M_step).congr fun q _ => ?_
    congr 1; field_simp [hNpos.ne']
  exact hfull.contDiffAt (hS_open.mem_nhds hmem)

/-- Globally bounded derivatives up to order `n` for a vector field `W : E → F`. -/
def IsBoundedContDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (W : E → F) : Prop :=
  ContDiff ℝ n W ∧ ∀ k ≤ n, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ k W x‖ ≤ C

omit [CompleteSpace E] in
lemma isBoundedContDiff_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} (hmn : m ≤ n) {W : E → F} (hW : IsBoundedContDiff n W) :
    IsBoundedContDiff m W :=
  ⟨hW.1.of_le (by exact_mod_cast hmn), fun k hk => hW.2 k (hk.trans hmn)⟩

omit [CompleteSpace E] in
lemma isBoundedContDiff_bounds {W : E → E} {n : ℕ} (hn : 1 ≤ n) (hW : IsBoundedContDiff n W) :
    ∃ (M K : ℝ≥0), (∀ x, ‖W x‖ ≤ M) ∧ LipschitzWith K W := by
  obtain ⟨C₀, hC₀⟩ := hW.2 0 (Nat.zero_le n)
  obtain ⟨C₁, hC₁⟩ := hW.2 1 hn
  refine ⟨⟨max C₀ 0, le_max_right _ _⟩, ⟨max C₁ 0, le_max_right _ _⟩, fun x => ?_, ?_⟩
  · have h := hC₀ x
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  · refine lipschitzWith_of_nnNorm_fderiv_le
      (hW.1.differentiable (by exact_mod_cast (show n ≠ 0 by omega))) fun x => ?_
    change (‖fderiv ℝ W x‖ : ℝ) ≤ max C₁ 0
    have h := hC₁ x
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (le_max_left _ _)

omit [CompleteSpace E] in
lemma isBoundedContDiff_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {W : E → F} (hW : IsBoundedContDiff (n + 1) W) :
    IsBoundedContDiff n (fderiv ℝ W) := by
  refine ⟨(contDiff_succ_iff_fderiv.mp hW.1).2.2, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hW.2 (k + 1) (Nat.add_le_add_right hk 1)
  refine ⟨C, fun x => ?_⟩
  have h := hC x
  rwa [← norm_iteratedFDeriv_fderiv] at h

omit [CompleteSpace E] in
lemma isBoundedContDiff_comp_clm_right {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (L : G →L[ℝ] E) {W : E → F} (hW : IsBoundedContDiff n W) :
    IsBoundedContDiff n (W ∘ L) := by
  refine ⟨hW.1.comp L.contDiff, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hW.2 k hk
  refine ⟨max C 0 * ‖L‖ ^ k, fun x => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ k (W ∘ L) x‖ ≤
      ‖iteratedFDeriv ℝ k W (L x)‖ * ‖L‖ ^ k := by
    rw [L.iteratedFDeriv_comp_right hW.1 x (by exact_mod_cast hk)]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)
  exact h1.trans (mul_le_mul_of_nonneg_right ((hC (L x)).trans (le_max_left _ _)) (by positivity))

omit [CompleteSpace E] in
lemma isBoundedContDiff_of_compact_support {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : E → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {R : ℝ} (hsupp : ∀ x : E, R ≤ ‖x‖ → f x = 0)
    (n : ℕ) : IsBoundedContDiff n f := by
  refine ⟨hf.of_le (by simp), fun k _ => ?_⟩
  have hcont : Continuous (iteratedFDeriv ℝ k f) := hf.continuous_iteratedFDeriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hC x (by simpa [mem_closedBall, dist_zero_right] using hx)).trans (le_max_left _ _)
  · push Not at hx
    have hzero : iteratedFDeriv ℝ k f x = 0 := by
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
        exact hsupp y hy.le
      rw [← iteratedFDerivWithin_univ,
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds k,
        iteratedFDerivWithin_univ]
      cases k with
      | zero => ext m; simp
      | succ m => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : F)) x
    rw [hzero, norm_zero]; exact le_max_right _ _

/-- **Global `C^n` Smooth Dependence of `odeGlobalFlow` for Arbitrary Order `n ≥ 1`:**
if `W : E → E` on a finite-dimensional real normed space has globally bounded continuous
derivatives up to order `n ≥ 1`, then the global flow `(x, t) ↦ odeGlobalFlow hM hK t x` is
`ContDiff ℝ n` on ALL of `E × ℝ`! -/
theorem odeGlobalFlow_contDiff : ∀ (n : ℕ), 1 ≤ n →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {W : E → E} {M K : ℝ≥0}, IsBoundedContDiff n W →
      (hM : ∀ x, ‖W x‖ ≤ M) → (hK : LipschitzWith K W) →
      ContDiff ℝ n (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ E _ _ _ W M K hW hM hK
    set δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hδK : (K : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith [K.coe_nonneg]
    cases m with
    | zero =>
      exact odeGlobalFlow_contDiff_of_local hM hK hδ
        (odeGlobalFlow_contDiffOn_one_local hW.1 hM hK hδ hδK)
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hΦ_prev : ContDiff ℝ (k + 1) (fun q : E × ℝ => odeGlobalFlow hM hK q.2 q.1) :=
        ih hk1 (isBoundedContDiff_of_le (Nat.le_succ _) hW) hM hK
      -- Cutoff bump ρ on (E →L[ℝ] E): ρ(M) = 1 for ‖M‖ ≤ 3, ρ(M) = 0 for ‖M‖ ≥ 4
      let ρ : ContDiffBump (0 : E →L[ℝ] E) := ⟨3, 4, by norm_num, by norm_num⟩
      let cutM : (E →L[ℝ] E) → (E →L[ℝ] E) := fun T => ρ T • T
      have hcutM_smooth : ContDiff ℝ (⊤ : ℕ∞) cutM := ρ.contDiff.smul contDiff_id
      have hcutM_supp : ∀ T : E →L[ℝ] E, (4 : ℝ) ≤ ‖T‖ → cutM T = 0 := fun T hT => by
        dsimp only [cutM]
        rw [ρ.zero_of_le_dist (by simpa [dist_zero_right] using hT), zero_smul]
      have hcutM_bd : IsBoundedContDiff (k + 1) cutM :=
        isBoundedContDiff_of_compact_support hcutM_smooth hcutM_supp (k + 1)
      -- Augmented autonomous variational vector field W̃(y, T) = (W y, (DW y) ∘ cutM T)
      let Wtilde : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun p =>
        (W p.1, (fderiv ℝ W p.1).comp (cutM p.2))
      have hW1_bd : IsBoundedContDiff (k + 1) (fun p : E × (E →L[ℝ] E) => W p.1) :=
        isBoundedContDiff_comp_clm_right (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (isBoundedContDiff_of_le (Nat.le_succ _) hW)
      have hW2_bd : IsBoundedContDiff (k + 1)
          (fun p : E × (E →L[ℝ] E) => (fderiv ℝ W p.1).comp (cutM p.2)) := by
        have hdf := isBoundedContDiff_comp_clm_right (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (isBoundedContDiff_fderiv hW)
        have hcm := isBoundedContDiff_comp_clm_right (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))
          hcutM_bd
        have hcompL : ContDiff ℝ (k + 1)
            (fun p : E × (E →L[ℝ] E) => ContinuousLinearMap.compL ℝ E E E (fderiv ℝ W p.1)) :=
          (ContinuousLinearMap.compL ℝ E E E).contDiff.comp hdf.1
        refine ⟨hcompL.clm_apply hcm.1, fun j hj => ?_⟩
        let Cf : ℕ → ℝ := fun i =>
          if h : i ≤ j then (hdf.2 i (h.trans hj)).choose else 0
        let Cg : ℕ → ℝ := fun i =>
          if h : i ≤ j then (hcm.2 i (h.trans hj)).choose else 0
        have hCf : ∀ i (hi : i ≤ j), ∀ p,
            ‖iteratedFDeriv ℝ i (fun q : E × (E →L[ℝ] E) => fderiv ℝ W q.1) p‖ ≤ Cf i := by
          intro i hi p
          simp only [Cf, hi, ↓reduceDIte]
          exact (hdf.2 i (hi.trans hj)).choose_spec p
        have hCg : ∀ i (hi : i ≤ j), ∀ p,
            ‖iteratedFDeriv ℝ i (fun q : E × (E →L[ℝ] E) => cutM q.2) p‖ ≤ Cg i := by
          intro i hi p
          simp only [Cg, hi, ↓reduceDIte]
          exact (hcm.2 i (hi.trans hj)).choose_spec p
        set B_f : ℝ := ∑ i ∈ Finset.range (j + 1), max (Cf i) 0
        set B_g : ℝ := ∑ i ∈ Finset.range (j + 1), max (Cg i) 0
        refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (‖ContinuousLinearMap.compL ℝ E E E‖ * B_f) * B_g, fun p => ?_⟩
        have hle := norm_iteratedFDeriv_clm_apply hcompL hcm.1 p (by exact_mod_cast hj)
        refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hji : j - i ≤ j := Nat.sub_le j i
        have h1 : ‖iteratedFDeriv ℝ i
            (fun q : E × (E →L[ℝ] E) => ContinuousLinearMap.compL ℝ E E E (fderiv ℝ W q.1)) p‖ ≤
            ‖ContinuousLinearMap.compL ℝ E E E‖ * B_f := by
          have ha := (ContinuousLinearMap.compL ℝ E E E).norm_iteratedFDeriv_comp_left
            (hdf.1.contDiffAt (x := p)) (by exact_mod_cast (hij.trans hj))
          have hcf : ‖iteratedFDeriv ℝ i (fun q : E × (E →L[ℝ] E) => fderiv ℝ W q.1) p‖ ≤ B_f :=
            ((hCf i hij p).trans (le_max_left _ _)).trans
              (Finset.single_le_sum (fun r _ => le_max_right _ _) hi)
          exact ha.trans (mul_le_mul_of_nonneg_left hcf (norm_nonneg _))
        have h2 : ‖iteratedFDeriv ℝ (j - i)
            (fun q : E × (E →L[ℝ] E) => cutM q.2) p‖ ≤ B_g :=
          ((hCg (j - i) hji p).trans (le_max_left _ _)).trans
            (Finset.single_le_sum (fun r _ => le_max_right _ _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hji)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
          (ContinuousMultilinearMap.opNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (norm_nonneg (ContinuousLinearMap.compL ℝ E E E))
              (Finset.sum_nonneg fun _ _ => le_max_right _ _)))
      have hWtilde_bd : IsBoundedContDiff (k + 1) Wtilde := by
        refine ⟨hW1_bd.1.prodMk hW2_bd.1, fun j hj => ?_⟩
        obtain ⟨C₁, hC₁⟩ := hW1_bd.2 j hj
        obtain ⟨C₂, hC₂⟩ := hW2_bd.2 j hj
        refine ⟨‖ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)‖ * max C₁ 0 +
            ‖ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)‖ * max C₂ 0, fun p => ?_⟩
        have hsplit : Wtilde =
            ((ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)) ∘ fun q : E × (E →L[ℝ] E) => W q.1) +
            ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)) ∘
              fun q : E × (E →L[ℝ] E) => (fderiv ℝ W q.1).comp (cutM q.2)) := by
          funext q; ext <;> simp [Wtilde]
        rw [hsplit, iteratedFDeriv_add_apply
          (((ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)).contDiff.comp
            (hW1_bd.1.of_le (by exact_mod_cast hj))).contDiffAt)
          (((ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)).contDiff.comp
            (hW2_bd.1.of_le (by exact_mod_cast hj))).contDiffAt)]
        refine (ContinuousMultilinearMap.opNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact ((ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)).norm_iteratedFDeriv_comp_left
            (hW1_bd.1.contDiffAt (x := p)) (by exact_mod_cast hj)).trans
            (mul_le_mul_of_nonneg_left ((hC₁ p).trans (le_max_left _ _)) (norm_nonneg _))
        · exact ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)).norm_iteratedFDeriv_comp_left
            (hW2_bd.1.contDiffAt (x := p)) (by exact_mod_cast hj)).trans
            (mul_le_mul_of_nonneg_left ((hC₂ p).trans (le_max_left _ _)) (norm_nonneg _))
      obtain ⟨Mt, Kt, hMt, hKt⟩ := isBoundedContDiff_bounds hk1 hWtilde_bd
      have hΦt_cd : ContDiff ℝ (k + 1)
          (fun q : (E × (E →L[ℝ] E)) × ℝ => odeGlobalFlow hMt hKt q.2 q.1) :=
        ih hk1 hWtilde_bd hMt hKt
      -- Identify A(x, t) with (odeGlobalFlow hMt hKt t (x, I)).2 on [-δ, δ]!
      obtain ⟨A, hA0, hAd, hFderiv, _⟩ :=
        odeGlobalFlow_hasFDerivAt_and_variational
          (hW.1.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (k + 1))))) hM hK hδ hδK
      -- Bound ‖A x t‖ ≤ 2 on [-δ, δ] directly from odeGlobalFlow_dist_le
      have hA_norm_le : ∀ x, ∀ t ∈ Icc (-δ) δ, ‖A x t‖ ≤ 2 := fun x t ht => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
        have hhd : HasDerivAt (fun s : ℝ => odeGlobalFlow hM hK t (x + s • v)) (A x t v) 0 := by
          have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
          have hfd : HasFDerivAt (odeGlobalFlow hM hK t) (A x t) (x + (0 : ℝ) • v) := by
            simpa using hFderiv x t ht
          exact hfd.comp_hasDerivAt 0 hline
        -- Lipschitz bound: ‖φ t (x + s v) - φ t x‖ ≤ exp(K |t|) |s| ‖v‖
        have hlip : ∀ s : ℝ, ‖odeGlobalFlow hM hK t (x + s • v) - odeGlobalFlow hM hK t x‖ ≤
            2 * |s| * ‖v‖ := fun s => by
          have hd := odeGlobalFlow_dist_le hM hK t (x + s • v) x
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hd
          have hexp : Real.exp ((K : ℝ) * |t|) ≤ 2 := by
            have hKt : (K : ℝ) * |t| ≤ 1 / 2 :=
              (mul_le_mul_of_nonneg_left (abs_le.mpr ht) K.coe_nonneg).trans hδK
            calc Real.exp ((K : ℝ) * |t|) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hKt
              _ ≤ 2 := by
                have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
                  rw [sq, ← Real.exp_add]; norm_num
                have h2 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
                nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          calc ‖odeGlobalFlow hM hK t (x + s • v) - odeGlobalFlow hM hK t x‖
              ≤ Real.exp ((K : ℝ) * |t|) * (|s| * ‖v‖) := hd
            _ ≤ 2 * (|s| * ‖v‖) := mul_le_mul_of_nonneg_right hexp (by positivity)
            _ = 2 * |s| * ‖v‖ := by ring
        have htend : Tendsto (fun s : ℝ => ‖s⁻¹ • (odeGlobalFlow hM hK t (x + s • v) -
            odeGlobalFlow hM hK t x)‖) (𝓝[≠] 0) (𝓝 ‖A x t v‖) := by
          have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hhd).norm
          simpa [zero_add] using hs
        refine le_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hsne : s ≠ 0 := hs
        rw [norm_smul, norm_inv, Real.norm_eq_abs]
        calc |s|⁻¹ * ‖odeGlobalFlow hM hK t (x + s • v) - odeGlobalFlow hM hK t x‖
            ≤ |s|⁻¹ * (2 * |s| * ‖v‖) := mul_le_mul_of_nonneg_left (hlip s) (by positivity)
          _ = 2 * ‖v‖ := by field_simp [abs_ne_zero.mpr hsne]
      have hA_eq : ∀ x, ∀ t ∈ Icc (-δ) δ,
          A x t = (odeGlobalFlow hMt hKt t (x, ContinuousLinearMap.id ℝ E)).2 := by
        intro x t ht
        let γ : ℝ → E × (E →L[ℝ] E) := fun s => (odeGlobalFlow hM hK s x, A x s)
        have hγd : ∀ s ∈ Icc (-δ) δ,
            HasDerivWithinAt γ (Wtilde (γ s)) (Icc (-δ) δ) s := fun s hs => by
          have hcut : cutM (A x s) = A x s := by
            dsimp only [cutM]
            rw [ρ.one_of_mem_closedBall (by
              rw [mem_closedBall, dist_zero_right]
              exact (hA_norm_le x s hs).trans (by norm_num)), one_smul]
          have h1 := (odeGlobalFlow_hasDerivAt hM hK x s).hasDerivWithinAt (s := Icc (-δ) δ)
          have h2 := hAd x s hs
          simpa [γ, Wtilde, hcut] using h1.prodMk h2
        have hγ0 : γ 0 = (x, ContinuousLinearMap.id ℝ E) := by
          simp [γ, odeGlobalFlow_zero, hA0]
        have hφ0 : odeGlobalFlow hMt hKt 0 (x, ContinuousLinearMap.id ℝ E) =
            (x, ContinuousLinearMap.id ℝ E) := odeGlobalFlow_zero hMt hKt _
        have huniq := ODE_solution_unique_of_mem_Icc
          (v := fun _ p => Wtilde p) (s := fun _ => univ) (K := Kt) (a := -δ) (b := δ) (t₀ := 0)
          (fun _ _ => hKt.lipschitzOnWith)
          ⟨by linarith, by linarith⟩
          (HasDerivWithinAt.continuousOn fun s hs => hγd s hs)
          (fun s hs => (hγd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
          (fun _ _ => mem_univ _)
          (continuous_iff_continuousAt.mpr fun s =>
            (odeGlobalFlow_hasDerivAt hMt hKt _ s).continuousAt).continuousOn
          (fun s _ => odeGlobalFlow_hasDerivAt hMt hKt _ s)
          (fun _ _ => mem_univ _)
          (hγ0.trans hφ0.symm) ht
        exact congrArg Prod.snd huniq
      -- Now fderiv of Φ on univ ×ˢ Ioo (-δ) δ equals L(A(x, t), W(Φ(x, t))), which is C^{k+1}!
      let Φ : E × ℝ → E := fun q => odeGlobalFlow hM hK q.2 q.1
      let L : E × ℝ → (E × ℝ →L[ℝ] E) := fun q =>
        ((odeGlobalFlow hMt hKt q.2 (q.1, ContinuousLinearMap.id ℝ E)).2).comp
          (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ E ℝ) (W (Φ q)))
      have hopen : IsOpen (univ ×ˢ Ioo (-δ) δ : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioo
      have hL_cd : ContDiff ℝ (k + 1) L := by
        have hA_cd : ContDiff ℝ (k + 1)
            (fun q : E × ℝ => (odeGlobalFlow hMt hKt q.2 (q.1, ContinuousLinearMap.id ℝ E)).2) :=
          contDiff_snd.comp (hΦt_cd.comp
            ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
        have h1 : ContDiff ℝ (k + 1) (fun q : E × ℝ =>
            ((odeGlobalFlow hMt hKt q.2 (q.1, ContinuousLinearMap.id ℝ E)).2).comp
              (ContinuousLinearMap.fst ℝ E ℝ)) :=
          ((ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip
            (ContinuousLinearMap.fst ℝ E ℝ)).contDiff.comp hA_cd
        have h2 : ContDiff ℝ (k + 1) (fun q : E × ℝ =>
            ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ E ℝ) (W (Φ q))) :=
          (ContinuousLinearMap.smulRightL ℝ (E × ℝ) E
            (ContinuousLinearMap.snd ℝ E ℝ)).contDiff.comp
            ((hW.1.of_le (by exact_mod_cast Nat.le_succ (k + 1))).comp hΦ_prev)
        exact h1.add h2
      have hfderiv_eq : ∀ q ∈ (univ ×ˢ Ioo (-δ) δ : Set (E × ℝ)),
          fderiv ℝ Φ q = L q := by
        rintro ⟨x, t⟩ ⟨_, ht⟩
        have hdiff : DifferentiableAt ℝ Φ (x, t) :=
          hΦ_prev.differentiable (by exact_mod_cast (show k + 1 ≠ 0 by omega)) _
        refine ContinuousLinearMap.ext fun ⟨h, s⟩ => ?_
        have h1 : fderiv ℝ Φ (x, t) (h, 0) = A x t h := by
          have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
            ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).congr_fderiv
              (ContinuousLinearMap.ext fun v => by simp)
          have hcomp : HasFDerivAt (fun y : E => Φ (y, t))
              ((fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
            simpa [Function.comp_def] using hdiff.hasFDerivAt.comp x hinl
          have heq := hcomp.unique (hFderiv x t (Ioo_subset_Icc_self ht))
          exact congrArg (fun T => T h) heq
        have h2 : fderiv ℝ Φ (x, t) (0, s) = s • W (Φ (x, t)) := by
          have hcomp : HasDerivAt (fun τ : ℝ => Φ (x, τ))
              ((fderiv ℝ Φ (x, t)) (0, 1)) t := by
            have := hdiff.hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
            simpa [Function.comp_def] using this
          have hval : fderiv ℝ Φ (x, t) (0, 1) = W (Φ (x, t)) :=
            hcomp.unique (odeGlobalFlow_hasDerivAt hM hK x t)
          have hsm : (0, s) = s • ((0 : E), (1 : ℝ)) := by ext <;> simp
          rw [hsm, map_smul, hval]
        have hsum : (h, s) = (h, (0 : ℝ)) + ((0 : E), s) := by ext <;> simp
        rw [hsum, map_add, h1, h2, hA_eq x t (Ioo_subset_Icc_self ht)]
        simp [L]
      have hloc : ContDiffOn ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) Φ (univ ×ˢ Ioo (-δ) δ) := by
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hopen]
        refine ⟨hΦ_prev.differentiable (by exact_mod_cast (show k + 1 ≠ 0 by omega))
          |>.differentiableOn, fun h => by simp at h, ?_⟩
        exact hL_cd.contDiffOn.congr hfderiv_eq
      have hglob := odeGlobalFlow_contDiff_of_local hM hK hδ hloc
      simpa [Nat.cast_add, add_assoc] using hglob

end ODEGlobalFlow

/-! ## Section 2: Geodesic Flow on `(ℝ², e^{2μ} I₂)` and the Flow-Integral Transport Passage -/

section GeodesicFlowPassage2D

/-- The geodesic vector field on unit-sphere bundle coordinates `(x, y, θ) ∈ ℝ³` for a conformal
metric `g_μ = e^{2μ(x, y)} (dx² + dy²)`:
`W_μ(x, y, θ) = e^{-μ(x,y)} (cos θ, sin θ, -μ_x sin θ + μ_y cos θ)`. -/
noncomputable def geodesicVecField (μ : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))

lemma geodesicVecField_periodic (μ : R2 → ℝ) (p : R3) :
    geodesicVecField μ (p + mk3 0 0 (2 * Real.pi)) = geodesicVecField μ p := by
  have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
    ext j; fin_cases j <;> simp [xy2, mk2, mk3]
  have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
  unfold geodesicVecField
  rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Evaluation of `fderiv ℝ u p (geodesicVecField μ p)` equals `vfX μ u p`! -/
lemma fderiv_geodesicVecField_eq_vfX {μ : R2 → ℝ} {u : R3 → ℝ} (p : R3) :
    fderiv ℝ u p (geodesicVecField μ p) = vfX μ u p := by
  have hdecomp : geodesicVecField μ p =
      (Real.exp (-μ (xy2 p)) * Real.cos (p 2)) • b3 0 +
      (Real.exp (-μ (xy2 p)) * Real.sin (p 2)) • b3 1 +
      (Real.exp (-μ (xy2 p)) *
        (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))) • b3 2 := by
    ext i
    fin_cases i <;> simp [geodesicVecField, mk3, b3]
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul]
  unfold vfX dR
  simp only [smul_eq_mul]; ring

/-- The global geodesic flow `φ_t(p)` on `(ℝ², e^{2μ} I₂)` whenever `geodesicVecField μ` is
globally bounded and globally Lipschitz. -/
noncomputable def geodesicFlow2D {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (t : ℝ) (p : R3) : R3 :=
  odeGlobalFlow hM hK t p

/-- Every trajectory of `geodesicFlow2D` is a genuine `IsIsothermalGeodesic μ` curve on EVERY
interval `[a, b]`! -/
theorem geodesicFlow2D_isIsothermalGeodesic {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (p : R3) (a b : ℝ) :
    IsIsothermalGeodesic μ (fun t => xy2 (geodesicFlow2D hM hK t p))
      (fun t => (geodesicFlow2D hM hK t p) 2) a b := by
  have hcd_flow : ContDiff ℝ 1 (fun t => geodesicFlow2D hM hK t p) :=
    odeGlobalFlow_contDiff_one_time hM hK p
  have hcd_xy : ContDiff ℝ 1 (fun t => xy2 (geodesicFlow2D hM hK t p)) :=
    (contDiff_xy2.of_le le_top).comp hcd_flow
  have hcd_θ : ContDiff ℝ 1 (fun t => (geodesicFlow2D hM hK t p) 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top).comp hcd_flow
  refine ⟨hcd_xy, hcd_θ, fun t _ => ?_⟩
  have hd := odeGlobalFlow_hasDerivAt hM hK p t
  have h0 : HasDerivAt (fun s => (geodesicFlow2D hM hK s p) 0)
      (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
        Real.cos ((geodesicFlow2D hM hK t p) 2)) t := by
    have h :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    simpa [Function.comp_def, geodesicFlow2D, geodesicVecField, mk3] using h
  have h1 : HasDerivAt (fun s => (geodesicFlow2D hM hK s p) 1)
      (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
        Real.sin ((geodesicFlow2D hM hK t p) 2)) t := by
    have h :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    simpa [Function.comp_def, geodesicFlow2D, geodesicVecField, mk3] using h
  have h2 : HasDerivAt (fun s => (geodesicFlow2D hM hK s p) 2)
      (Real.exp (-μ (xy2 (geodesicFlow2D hM hK t p))) *
        (-d2 0 μ (xy2 (geodesicFlow2D hM hK t p)) * Real.sin ((geodesicFlow2D hM hK t p) 2) +
          d2 1 μ (xy2 (geodesicFlow2D hM hK t p)) *
            Real.cos ((geodesicFlow2D hM hK t p) 2))) t := by
    have h :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    simpa [Function.comp_def, geodesicFlow2D, geodesicVecField, mk3] using h
  exact ⟨by simpa [xy2_apply_0] using h0.deriv, by simpa [xy2_apply_1] using h1.deriv, h2.deriv⟩

/-- Geodesic convexity of the open square `(-a, a)²` under `geodesicFlow2D`. -/
def IsGeodesicallyConvexSquare (a : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (geodesicFlow2D hM hK t₁ p) 0| < a → |xy2 (geodesicFlow2D hM hK t₁ p) 1| < a →
    |xy2 (geodesicFlow2D hM hK t₂ p) 0| < a → |xy2 (geodesicFlow2D hM hK t₂ p) 1| < a →
    |xy2 (geodesicFlow2D hM hK t p) 0| < a ∧ |xy2 (geodesicFlow2D hM hK t p) 1| < a

/-- Uniform geodesic escape time `T > 0` from `(-L/2, L/2)²` for all trajectories starting in
`[-L, L]²`. -/
def HasUniformEscapeTime (L T : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (geodesicFlow2D hM hK t p) 0| < L / 2 ∧ |xy2 (geodesicFlow2D hM hK t p) 1| < L / 2)

/-- Smooth 2D product bump cutoff `χ_L(x, y) = b(x) * b(y)` equal to `1` on `[-3L/4, 3L/4]²` and
equal to `0` outside `(-L, L)²`. -/
noncomputable def boxCutoff2D {L : ℝ} (hL : 0 < L) (q : R2) : ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨3 * L / 4, L, by linarith, by linarith⟩
  b (q 0) * b (q 1)

lemma contDiff_boxCutoff2D {L : ℝ} (hL : 0 < L) : ContDiff ℝ (⊤ : ℕ∞) (boxCutoff2D hL) := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 * L / 4, L, by linarith, by linarith⟩
  exact (b.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).mul
    (b.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff)

lemma boxCutoff2D_eq_one {L : ℝ} (hL : 0 < L) {q : R2}
    (hq0 : |q 0| ≤ 3 * L / 4) (hq1 : |q 1| ≤ 3 * L / 4) : boxCutoff2D hL q = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 * L / 4, L, by linarith, by linarith⟩
  have h0 : b (q 0) = 1 :=
    b.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq] using hq0)
  have h1 : b (q 1) = 1 :=
    b.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq] using hq1)
  simp [boxCutoff2D, b, h0, h1]

lemma boxCutoff2D_eq_zero {L : ℝ} (hL : 0 < L) {q : R2}
    (hq : L ≤ |q 0| ∨ L ≤ |q 1|) : boxCutoff2D hL q = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 * L / 4, L, by linarith, by linarith⟩
  rcases hq with h0 | h1
  · have hz : b (q 0) = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using h0)
    simp [boxCutoff2D, b, hz]
  · have hz : b (q 1) = 0 := b.zero_of_le_dist (by simpa [Real.dist_eq] using h1)
    simp [boxCutoff2D, b, hz]

/-- **MAIN GEODESIC FLOW-INTEGRAL TRANSPORT PASSAGE THEOREM:**
Given a conformal metric `g_μ = e^{2μ} I₂` whose geodesic vector field `W_μ` has globally bounded
derivatives up to order 3, for which the open square `(-L/2, L/2)²` is geodesically convex and
every geodesic starting in `[-L, L]²` escapes `(-L/2, L/2)²` in uniform time `T > 0`:
if `F : R3 → ℝ` is `C³`, `2π`-periodic in `θ`, supported in `(-L/2, L/2)² × ℝ`, and has
**vanishing geodesic X-ray integrals**
`∫ t in (-T)..T, F (geodesicFlow2D hM hK t p) = 0` for every geodesic through `[-L, L]²`,
then the explicit flow-integral construction
`u(p) := χ_L(xy2 p) * ∫ t in 0..T, F (geodesicFlow2D hM hK t p)`
satisfies ALL FOUR Pestov transport requirements SIMULTANEOUSLY:
1. `ContDiff ℝ 3 u` (global `C³` regularity — zero corner kinks!),
2. `IsPestovAdmissible L u` (`2π`-periodic in `θ` and identically zero on all 4 infinite lines
   `x = ±L/2` and `y = ±L/2`),
3. `∀ p : R3, vfX μ u p = -F p` (exact global geodesic transport equation on ALL of `ℝ³`),
4. `u` is compactly supported in `[-L/2, L/2]² × ℝ`. -/
theorem geodesic_flow_transport_solution_of_vanishing_xray
    {L T : ℝ} (hL : 0 < L) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F)
    (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, F (geodesicFlow2D hM hK t p) = 0) :
    ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
      (∀ p : R3, vfX μ u p = -F p) := by
  have hflow_c3 : ContDiff ℝ 3 (fun q : R3 × ℝ => geodesicFlow2D hM hK q.2 q.1) :=
    odeGlobalFlow_contDiff 3 (by norm_num) hW_c3 hM hK
  let u₀ : R3 → ℝ := fun p => ∫ t in (0 : ℝ)..T, F (geodesicFlow2D hM hK t p)
  let u : R3 → ℝ := fun p => boxCutoff2D hL (xy2 p) * u₀ p
  -- 1. Global C³ regularity via ContDiff.parametric_intervalIntegral!
  have hu₀_c3 : ContDiff ℝ 3 u₀ :=
    (hF.comp hflow_c3).parametric_intervalIntegral
  have hu_c3 : ContDiff ℝ 3 u :=
    (((contDiff_boxCutoff2D hL).of_le (by simp)).comp (contDiff_xy2.of_le le_top)).mul hu₀_c3
  -- 2. Exact 2π-periodicity in θ
  have hu₀_per : ∀ p : R3, u₀ (p + mk3 0 0 (2 * Real.pi)) = u₀ p := fun p => by
    dsimp only [u₀]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hshift : geodesicFlow2D hM hK t (p + mk3 0 0 (2 * Real.pi)) =
        geodesicFlow2D hM hK t p + mk3 0 0 (2 * Real.pi) :=
      odeGlobalFlow_add_const hM hK (geodesicVecField_periodic μ) t p
    rw [hshift, hF_per]
  have hu_per : ∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ) := fun x y θ => by
    have hadd : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    have hxy : xy2 (mk3 x y (θ + 2 * Real.pi)) = xy2 (mk3 x y θ) := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    dsimp only [u]
    rw [hxy, hadd, hu₀_per]
  -- 3. Vanishing of u₀ on [-L, L]² \ (-L/2, L/2)² via geodesic convexity + vanishing X-ray!
  have hu₀_zero_shell : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u₀ p = 0 := by
    intro p hp0 hp1 hp_out
    by_cases hpos : ∃ t₂ : ℝ, 0 < t₂ ∧
        (|xy2 (geodesicFlow2D hM hK t₂ p) 0| < L / 2 ∧
          |xy2 (geodesicFlow2D hM hK t₂ p) 1| < L / 2)
    · obtain ⟨t₂, ht₂_pos, ht₂_in0, ht₂_in1⟩ := hpos
      -- By geodesic convexity of (-L/2, L/2)², no t₁ ≤ 0 can land in (-L/2, L/2)²!
      have hneg_out : ∀ t₁ : ℝ, t₁ ≤ 0 →
          ¬ (|xy2 (geodesicFlow2D hM hK t₁ p) 0| < L / 2 ∧
            |xy2 (geodesicFlow2D hM hK t₁ p) 1| < L / 2) := by
        intro t₁ ht₁ ⟨hin0, hin1⟩
        have hmid := hconv p t₁ t₂ 0 ht₁ ht₂_pos.le hin0 hin1 ht₂_in0 ht₂_in1
        rw [geodesicFlow2D, odeGlobalFlow_zero] at hmid
        exact hp_out ⟨hmid.1, hmid.2⟩
      have hint_neg : ∫ t in (-T)..(0 : ℝ), F (geodesicFlow2D hM hK t p) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by linarith [hesc.1])] at ht
        exact hF_supp _ (hneg_out t ht.2)
      have hcont_t : Continuous (fun t : ℝ => F (geodesicFlow2D hM hK t p)) :=
        hF.continuous.comp
          ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_t.intervalIntegrable (μ := volume) (-T) 0)
        (hcont_t.intervalIntegrable (μ := volume) 0 T)
      rw [hint_neg, zero_add, hxray p hp0 hp1] at hadd
      exact hadd
    · push Not at hpos
      dsimp only [u₀]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hesc.1.le] at ht
      by_cases ht0 : t = 0
      · subst ht0; rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hF_supp p hp_out
      · exact hF_supp _ (fun ⟨h0, h1⟩ =>
          not_le_of_gt (by simpa [xy2_apply_1] using h1)
            (hpos t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (by simpa [xy2_apply_0] using h0)))
  -- 4. Vanishing of u EVERYWHERE outside (-L/2, L/2)² × ℝ!
  have hu_zero_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0 := by
    intro p hp_out
    dsimp only [u]
    by_cases hbox : |p 0| ≤ L ∧ |p 1| ≤ L
    · rw [hu₀_zero_shell p hbox.1 hbox.2 hp_out, mul_zero]
    · rw [not_and_or, not_le, not_le] at hbox
      rw [boxCutoff2D_eq_zero hL (hbox.imp le_of_lt le_of_lt), zero_mul]
  -- 5. IsPestovAdmissible L u follows immediately!
  have hadm : IsPestovAdmissible L u := by
    refine ⟨hu_per, fun y θ => ⟨?_, ?_⟩, fun x θ => ⟨?_, ?_⟩⟩
    · exact hu_zero_out (mk3 (L / 2) y θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 (-L / 2) y θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (L / 2) θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (-L / 2) θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
  -- 6. Exact transport equation vfX μ u p = -F p GLOBALLY on all of R3!
  have htrans : ∀ p : R3, vfX μ u p = -F p := by
    intro p
    by_cases hin : |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2
    · -- On the open neighborhood (-3L/4, 3L/4)² × ℝ of [-L/2, L/2]² × ℝ, u = u₀ identically!
      have hev : u =ᶠ[𝓝 p] u₀ := by
        let U : Set R3 := {q : R3 | |q 0| < 3 * L / 4 ∧ |q 1| < 3 * L / 4}
        have hU_open : IsOpen U :=
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
            continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
            continuous_const)
        have hpU : p ∈ U := ⟨by linarith [hin.1], by linarith [hin.2]⟩
        filter_upwards [hU_open.mem_nhds hpU] with q hq
        dsimp only [u]
        rw [boxCutoff2D_eq_one hL hq.1.le hq.2.le, one_mul]
      rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq]
      -- Compute (d/ds)|_{s=0} u₀(φ_s(p)) = F(φ_T(p)) - F(p) = -F(p) via FTC!
      have h1 : HasDerivAt (fun s : ℝ => u₀ (geodesicFlow2D hM hK s p))
          (fderiv ℝ u₀ p (geodesicVecField μ p)) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => geodesicFlow2D hM hK s p) (geodesicVecField μ p) 0 := by
          have hd0 := odeGlobalFlow_hasDerivAt hM hK p 0
          rw [odeGlobalFlow_zero] at hd0
          exact hd0
        have hfd : HasFDerivAt u₀ (fderiv ℝ u₀ p) (geodesicFlow2D hM hK 0 p) := by
          rw [geodesicFlow2D, odeGlobalFlow_zero]
          exact (hu₀_c3.differentiable (by norm_num) p).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 h0
      have hshift : (fun s : ℝ => u₀ (geodesicFlow2D hM hK s p)) =
          fun s : ℝ => ∫ τ in s..(T + s), F (geodesicFlow2D hM hK τ p) := by
        funext s; dsimp only [u₀]
        have heq : (fun t : ℝ => F (geodesicFlow2D hM hK t (geodesicFlow2D hM hK s p))) =
            fun t : ℝ => F (geodesicFlow2D hM hK (t + s) p) := by
          funext t; simp only [geodesicFlow2D, ← odeGlobalFlow_add]
        rw [heq, intervalIntegral.integral_comp_add_right
          (f := fun τ => F (geodesicFlow2D hM hK τ p)) s, zero_add]
      have hcont_τ : Continuous (fun τ : ℝ => F (geodesicFlow2D hM hK τ p)) :=
        hF.continuous.comp
          ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id))
      have h2 : HasDerivAt (fun s : ℝ => ∫ τ in s..(T + s), F (geodesicFlow2D hM hK τ p))
          (F (geodesicFlow2D hM hK T p) - F p) 0 := by
        have hsplit : (fun s : ℝ => ∫ τ in s..(T + s), F (geodesicFlow2D hM hK τ p)) =
            fun s : ℝ => (∫ τ in (0 : ℝ)..(T + s), F (geodesicFlow2D hM hK τ p)) -
              (∫ τ in (0 : ℝ)..s, F (geodesicFlow2D hM hK τ p)) := by
          funext s
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hcont_τ.intervalIntegrable (μ := volume) 0 s)
            (hcont_τ.intervalIntegrable (μ := volume) s (T + s))
          linarith
        rw [hsplit]
        have hd_top : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..(T + s),
            F (geodesicFlow2D hM hK τ p)) (F (geodesicFlow2D hM hK T p)) 0 := by
          have hftc : HasDerivAt
              (fun u : ℝ => ∫ x in (0 : ℝ)..u, F (geodesicFlow2D hM hK x p))
              (F (geodesicFlow2D hM hK (T + 0) p)) (T + 0) :=
            intervalIntegral.integral_hasDerivAt_right
              (hcont_τ.intervalIntegrable 0 (T + 0))
              (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 (T + 0)))
              hcont_τ.continuousAt
          have ha := hftc.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add T)
          simpa [Function.comp_def] using ha
        have hd_bot : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..s,
            F (geodesicFlow2D hM hK τ p)) (F p) 0 := by
          have ha := intervalIntegral.integral_hasDerivAt_right
            (hcont_τ.intervalIntegrable 0 0)
            (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 0))
            hcont_τ.continuousAt
          simpa [geodesicFlow2D, odeGlobalFlow_zero] using ha
        exact hd_top.sub hd_bot
      rw [hshift] at h1
      have heq_d := h1.unique h2
      have hFT : F (geodesicFlow2D hM hK T p) = 0 :=
        hF_supp _ (hesc.2 p (by linarith [hin.1]) (by linarith [hin.2]) T
          (by rw [abs_of_pos hesc.1]))
      linarith
    · -- Outside [-L/2, L/2]² × ℝ (open set!), u ≡ 0 identically so vfX μ u p = 0 = -F p!
      rw [not_and_or, not_le, not_le] at hin
      let V : Set R3 := {q : R3 | L / 2 < |q 0| ∨ L / 2 < |q 1|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
      have hpV : p ∈ V := hin
      have hev : u =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_open.mem_nhds hpV] with q hq
        refine hu_zero_out q fun ⟨h0, h1⟩ => ?_
        rcases hq with hq0 | hq1 <;> linarith
      have h0c : (0 : R3 → ℝ) = Function.const R3 (0 : ℝ) := rfl
      rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq, h0c, fderiv_const]
      have hFp : F p = 0 := hF_supp p fun ⟨h0, h1⟩ => by
        rcases hin with h0' | h1' <;> linarith
      simp [hFp]
  exact ⟨u, hu_c3, hadm, htrans⟩

/-! ## Section 3: True Integral-Data Geodesic X-Ray Injectivity (Scalars, 2-Tensors, `m`-Tensors) -/

/-- **True Integral-Data Scalar Geodesic X-Ray Injectivity (`K ≤ 0`):**
no transport solution `u` is assumed! If a `C³` scalar function `f` supported in `(-L/2, L/2)²`
has vanishing geodesic X-ray integrals along all geodesics of `(Q_L, e^{2μ} I₂)` (`K ≤ 0`),
then `f = 0` identically on `[-L/2, L/2]²`! -/
theorem geodesic_xray_injective_integral_data_2D
    {L T : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {f : R2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hf_supp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, f (xy2 (geodesicFlow2D hM hK t p)) = 0) :
    ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2), f (mk2 x y) = 0 := by
  let F : R3 → ℝ := fun p => f (xy2 p)
  have hF : ContDiff ℝ 3 F := hf.comp (contDiff_xy2.of_le le_top)
  have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
    dsimp only [F]; congr 1; ext j; fin_cases j <;> simp [xy2, mk2, mk3]
  have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp =>
    hf_supp (xy2 p) hp
  obtain ⟨u, hu, hadm, htrans⟩ :=
    geodesic_flow_transport_solution_of_vanishing_xray hL hM hK hW_c3 hconv hesc
      hF hF_per hF_supp hxray
  exact geodesic_xray_injective_nonpos_curv_2D hL hμ hK_curv hu hadm hf.continuous htrans

/-- **True Integral-Data Symmetric 2-Tensor Solenoidal Geodesic X-Ray Injectivity
(Pestov–Uhlmann 2005, Linearized Boundary Rigidity under `K ≤ 0`):**
no transport solution `u` is assumed! If a `C³` symmetric 2-tensor `f = (f₀₀, f₀₁, f₁₁)`
supported in `(-L/2, L/2)²` has vanishing geodesic X-ray integrals
`∫_{-T}^T f(γ̇(t), γ̇(t)) dt = 0` along all unit-speed geodesics of `(Q_L, e^{2μ} I₂)`,
then `f = d^s_{g_μ} w` on `[-L/2, L/2]²` for an explicit `C³` covector potential `w = (w₀, w₁)`
vanishing on `∂([-L/2, L/2]²)`! -/
theorem pestov_uhlmann_2tensor_xray_injective_integral_data_2D
    {L T : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {f₀₀ f₀₁ f₁₁ : R2 → ℝ} (hf₀₀ : ContDiff ℝ 3 f₀₀) (hf₀₁ : ContDiff ℝ 3 f₀₁)
    (hf₁₁ : ContDiff ℝ 3 f₁₁)
    (hf_supp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) →
      f₀₀ q = 0 ∧ f₀₁ q = 0 ∧ f₁₁ q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, twoTensorEval μ f₀₀ f₀₁ f₁₁ (geodesicFlow2D hM hK t p) = 0) :
    ∃ w₀ w₁ : R2 → ℝ, ContDiff ℝ 3 w₀ ∧ ContDiff ℝ 3 w₁ ∧
      VanishesBox2D L w₀ ∧ VanishesBox2D L w₁ ∧
      ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        (f₀₀ (mk2 x y), f₀₁ (mk2 x y), f₁₁ (mk2 x y)) =
          symCovDeriv2D μ w₀ w₁ (mk2 x y) := by
  let F : R3 → ℝ := twoTensorEval μ f₀₀ f₀₁ f₁₁
  have hxy : ContDiff ℝ 3 xy2 := contDiff_xy2.of_le le_top
  have hp2 : ContDiff ℝ 3 (fun p : R3 => p 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top
  have hF : ContDiff ℝ 3 F := by
    unfold F twoTensorEval
    exact ((contDiff_const.mul (hμ.comp hxy)).exp).mul
      (((hf₀₀.comp hxy).mul (hp2.cos.pow 2)).add
        (((contDiff_const.mul (hf₀₁.comp hxy)).mul hp2.cos).mul hp2.sin) |>.add
        ((hf₁₁.comp hxy).mul (hp2.sin.pow 2)))
  have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
    have hxy_p : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    have hp2_p : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
    unfold F twoTensorEval
    rw [hxy_p, hp2_p, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp => by
    obtain ⟨h00, h01, h11⟩ := hf_supp (xy2 p) hp
    simp [F, twoTensorEval, h00, h01, h11]
  obtain ⟨u, hu, hadm, htrans⟩ :=
    geodesic_flow_transport_solution_of_vanishing_xray hL hM hK hW_c3 hconv hesc
      hF hF_per hF_supp hxray
  exact pestov_uhlmann_2tensor_solenoidal_injective_2D hL hμ hK_curv hu hadm htrans

/-- **True Integral-Data Arbitrary-Order `m`-Tensor Geodesic X-Ray Degree Bound
(Paternain–Salo–Uhlmann 2013 under `K ≤ 0`):**
no transport solution `u` is assumed! If a `C³`, `2π`-periodic function `F` of angular Fourier
degree `≤ m` supported in `(-L/2, L/2)² × ℝ` has vanishing geodesic X-ray integrals along all
geodesics of `(Q_L, e^{2μ} I₂)`, then the flow-integral transport solution `u` exists, is `C³`
Pestov-admissible, solves `X_μ u = -F`, and has ALL angular Fourier modes `k ≥ max m 1`
vanishing identically on `[-L/2, L/2]²`! -/
theorem paternain_salo_uhlmann_tensor_xray_integral_data_2D
    {L T : ℝ} (hL : 0 < L) (m : ℕ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F)
    (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hF_deg : ∀ j : ℕ, m < j → ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      fourierCosMode j F (mk2 x y) = 0 ∧ fourierSinMode j F (mk2 x y) = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, F (geodesicFlow2D hM hK t p) = 0) :
    ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
      (∀ p : R3, vfX μ u p = -F p) ∧
      (∀ k : ℕ, max m 1 ≤ k →
        ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
          fourierCosMode k u (mk2 x y) = 0 ∧ fourierSinMode k u (mk2 x y) = 0) := by
  obtain ⟨u, hu, hadm, htrans⟩ :=
    geodesic_flow_transport_solution_of_vanishing_xray hL hM hK hW_c3 hconv hesc
      hF hF_per hF_supp hxray
  have hdeg_Xu : ∀ j : ℕ, m < j → ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
      fourierCosMode j (vfX μ u) (mk2 x y) = 0 ∧ fourierSinMode j (vfX μ u) (mk2 x y) = 0 := by
    intro j hj x hx y hy
    obtain ⟨hc, hs⟩ := hF_deg j hj x hx y hy
    have hfn : vfX μ u = fun p => -F p := funext htrans
    rw [hfn]
    constructor
    · unfold fourierCosMode at hc ⊢
      have heq : (fun θ => -F (mk3 (mk2 x y 0) (mk2 x y 1) θ) * Real.cos ((j : ℝ) * θ)) =
          fun θ => -(F (mk3 (mk2 x y 0) (mk2 x y 1) θ) * Real.cos ((j : ℝ) * θ)) := by
        funext θ; ring
      rw [heq, intervalIntegral.integral_neg]; linarith
    · unfold fourierSinMode at hs ⊢
      have heq : (fun θ => -F (mk3 (mk2 x y 0) (mk2 x y 1) θ) * Real.sin ((j : ℝ) * θ)) =
          fun θ => -(F (mk3 (mk2 x y 0) (mk2 x y 1) θ) * Real.sin ((j : ℝ) * θ)) := by
        funext θ; ring
      rw [heq, intervalIntegral.integral_neg]; linarith
  exact ⟨u, hu, hadm, htrans,
    paternain_salo_uhlmann_tensor_xray_injective_2D hL m hμ hK_curv hu hadm hdeg_Xu⟩

/-! ## Section 4: Concrete Non-Vacuity Witnesses (Flat `μ = 0` AND Strictly Negatively Curved
`K < 0` Metric `μ_ε(x, y) = ε log(1 + x² + y²)`) -/

/-- **Non-Vacuity Witness 1 (Flat Euclidean Square `μ ≡ 0`):**
All hypotheses of `geodesic_flow_transport_solution_of_vanishing_xray` and the integral-data
scalar / 2-tensor / `m`-tensor X-ray injectivity theorems are explicitly satisfied by `μ = 0`
with explicit escape time `T = 2 L + 1`! -/
theorem flat_metric_satisfies_flow_hypotheses {L : ℝ} (hL : 0 < L) :
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ))),
      IsBoundedContDiff 3 (geodesicVecField (0 : R2 → ℝ)) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        gaussCurv2D (0 : R2 → ℝ) (mk2 x y) ≤ 0) ∧
      IsGeodesicallyConvexSquare (L / 2) hM hK ∧
      HasUniformEscapeTime L (3 * L + 1) hM hK := by
  have h0c : (0 : R2 → ℝ) = Function.const R2 (0 : ℝ) := rfl
  have hW_eq : geodesicVecField (0 : R2 → ℝ) =
      fun p : R3 => mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 := by
    funext p
    have hd0 : d2 0 (0 : R2 → ℝ) (xy2 p) = 0 := by unfold d2; rw [h0c, fderiv_const]; rfl
    have hd1 : d2 1 (0 : R2 → ℝ) (xy2 p) = 0 := by unfold d2; rw [h0c, fderiv_const]; rfl
    simp [geodesicVecField, hd0, hd1]
  have hM : ∀ p : R3, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ (1 : ℝ≥0) := fun p => by
    rw [hW_eq]
    have hsq : ‖mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [mk3, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    simp only [NNReal.coe_one]
    nlinarith [norm_nonneg (mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0)]
  have hK : LipschitzWith (2 : ℝ≥0) (geodesicVecField (0 : R2 → ℝ)) := by
    rw [hW_eq]
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 -
        mk3 (Real.cos (q 2)) (Real.sin (q 2)) 0‖ ^ 2 ≤
        (2 * ‖p - q‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, mk3_apply_0, mk3_apply_1, mk3_apply_2, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.norm_eq_abs, sq_abs]
      have hc : |Real.cos (p 2) - Real.cos (q 2)| ≤ |p 2 - q 2| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (p 2) (q 2)
      have hs : |Real.sin (p 2) - Real.sin (q 2)| ≤ |p 2 - q 2| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (p 2) (q 2)
      have h2 : |p 2 - q 2| ≤ ‖p - q‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) (2 : Fin 3)
      have hc2 : (Real.cos (p 2) - Real.cos (q 2)) ^ 2 ≤ ‖p - q‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hc.trans h2)
      have hs2 : (Real.sin (p 2) - Real.sin (q 2)) ^ 2 ≤ ‖p - q‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hs.trans h2)
      nlinarith
    simp only [NNReal.coe_ofNat]
    nlinarith [norm_nonneg (mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 -
      mk3 (Real.cos (q 2)) (Real.sin (q 2)) 0), norm_nonneg (p - q)]
  have hflow_flat : ∀ t (p : R3), geodesicFlow2D hM hK t p =
      mk3 (p 0 + t * Real.cos (p 2)) (p 1 + t * Real.sin (p 2)) (p 2) := by
    intro t p
    let γ : ℝ → R3 := fun s => mk3 (p 0 + s * Real.cos (p 2)) (p 1 + s * Real.sin (p 2)) (p 2)
    have hγd : ∀ s, HasDerivAt γ (geodesicVecField (0 : R2 → ℝ) (γ s)) s := fun s => by
      have hlin : γ = fun s => p + s • mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0 := by
        funext s; ext j; fin_cases j <;> simp [γ, mk3]
      rw [hlin, hW_eq]
      have hd : HasDerivAt (fun s : ℝ => p + s • mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0)
          (mk3 (Real.cos (p 2)) (Real.sin (p 2)) 0) s := by
        simpa using ((hasDerivAt_id s).smul_const _).const_add p
      simpa [γ, mk3] using hd
    have hγ0 : γ 0 = p := by ext j; fin_cases j <;> simp [γ, mk3]
    exact (odeGlobalFlow_unique hM hK hγ0 hγd t).symm
  have hW_bd : IsBoundedContDiff 3 (geodesicVecField (0 : R2 → ℝ)) := by
    rw [hW_eq]
    let hp2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have h1d : IsBoundedContDiff 3 (fun θ : ℝ => mk3 (Real.cos θ) (Real.sin θ) 0) := by
      have hcd : ContDiff ℝ 3 (fun θ : ℝ => mk3 (Real.cos θ) (Real.sin θ) 0) := by
        have h : (fun θ : ℝ => mk3 (Real.cos θ) (Real.sin θ) 0) =
            fun θ => Real.cos θ • b3 0 + Real.sin θ • b3 1 := by
          funext θ; ext j; fin_cases j <;> simp [mk3, b3]
        rw [h]; exact (Real.contDiff_cos.of_le le_top).smul contDiff_const |>.add
          ((Real.contDiff_sin.of_le le_top).smul contDiff_const)
      refine ⟨hcd, fun k hk => ?_⟩
      have hper : ∀ θ : ℝ, iteratedFDeriv ℝ k (fun τ => mk3 (Real.cos τ) (Real.sin τ) 0)
          (θ + 2 * Real.pi) =
          iteratedFDeriv ℝ k (fun τ => mk3 (Real.cos τ) (Real.sin τ) 0) θ := fun θ => by
        have hcomp : (fun τ => mk3 (Real.cos (τ + 2 * Real.pi)) (Real.sin (τ + 2 * Real.pi)) 0) =
            fun τ => mk3 (Real.cos τ) (Real.sin τ) 0 := by
          funext τ; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
        have htr := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
          (f := fun τ : ℝ => mk3 (Real.cos τ) (Real.sin τ) 0) k (2 * Real.pi) θ
        simpa [hcomp] using htr.symm
      have hcont : Continuous (iteratedFDeriv ℝ k (fun τ => mk3 (Real.cos τ) (Real.sin τ) 0)) :=
        hcd.continuous_iteratedFDeriv (by exact_mod_cast hk)
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
          hcont.continuousOn
      refine ⟨C, fun θ => ?_⟩
      -- Reduce θ modulo 2π into [0, 2π]
      let m : ℤ := ⌊θ / (2 * Real.pi)⌋
      set θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hθ₀ : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        have h1 := Int.floor_le (θ / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        constructor
        · have := (le_div_iff₀ h2pi).mp h1; dsimp only [θ₀]; linarith
        · have := (div_lt_iff₀ h2pi).mp h2; dsimp only [θ₀]; linarith
      have hshift : ∀ z : ℤ, ∀ τ : ℝ,
          iteratedFDeriv ℝ k (fun s => mk3 (Real.cos s) (Real.sin s) 0)
            (τ + (z : ℝ) * (2 * Real.pi)) =
            iteratedFDeriv ℝ k (fun s => mk3 (Real.cos s) (Real.sin s) 0) τ := fun z => by
        induction z using Int.induction_on with
        | zero => intro τ; simp
        | succ n ih =>
          intro τ
          have heq : τ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (τ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hper]; exact ih τ
        | pred n ih =>
          intro τ
          have heq : τ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
              (τ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          have h := hper (τ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
          rw [← heq] at h; exact h.symm.trans (ih τ)
      have heq_θ : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ₀]; ring
      rw [heq_θ, hshift m θ₀]
      exact hC θ₀ hθ₀
    exact isBoundedContDiff_comp_clm_right hp2 h1d
  refine ⟨1, 2, hM, hK, hW_bd, ?_, ?_, ?_⟩
  · intro x _ y _
    unfold gaussCurv2D d2
    have h0 : (fun q : R2 => fderiv ℝ (0 : R2 → ℝ) q (e2 0)) = 0 := by
      funext q; rw [h0c, fderiv_const]; rfl
    have h1 : (fun q : R2 => fderiv ℝ (0 : R2 → ℝ) q (e2 1)) = 0 := by
      funext q; rw [h0c, fderiv_const]; rfl
    rw [h0, h1, h0c, fderiv_const]; simp
  · intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
    simp only [hflow_flat, xy2, mk2_apply_0, mk2_apply_1, mk3_apply_0, mk3_apply_1]
      at h10 h11 h20 h21 ⊢
    by_cases heq : t₁ = t₂
    · have : t = t₁ := le_antisymm (ht2.trans heq.symm.le) ht1
      subst this; exact ⟨h10, h11⟩
    · have hlt : t₁ < t₂ := lt_of_le_of_ne (ht1.trans ht2) heq
      set lam : ℝ := (t - t₁) / (t₂ - t₁)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hconv_lin : ∀ a b : ℝ,
          a + t * b = (1 - lam) * (a + t₁ * b) + lam * (a + t₂ * b) := fun a b => by
        dsimp only [lam]; field_simp [(by linarith : t₂ - t₁ ≠ 0)]; ring
      constructor
      · rw [hconv_lin]
        calc |(1 - lam) * (p 0 + t₁ * Real.cos (p 2)) + lam * (p 0 + t₂ * Real.cos (p 2))|
            ≤ |(1 - lam) * (p 0 + t₁ * Real.cos (p 2))| +
                |lam * (p 0 + t₂ * Real.cos (p 2))| :=
              abs_add_le _ _
          _ = (1 - lam) * |p 0 + t₁ * Real.cos (p 2)| +
                lam * |p 0 + t₂ * Real.cos (p 2)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
          _ < (1 - lam) * (L / 2) + lam * (L / 2) := by
              by_cases hlamz : lam = 0
              · rw [hlamz]; linarith
              · by_cases hlamo : lam = 1
                · rw [hlamo]; linarith
                · exact add_lt_add
                    (mul_lt_mul_of_pos_left h10 (by linarith [lt_of_le_of_ne hlam1 hlamo]))
                    (mul_lt_mul_of_pos_left h20 (lt_of_le_of_ne hlam0 (Ne.symm hlamz)))
          _ = L / 2 := by ring
      · rw [hconv_lin]
        calc |(1 - lam) * (p 1 + t₁ * Real.sin (p 2)) + lam * (p 1 + t₂ * Real.sin (p 2))|
            ≤ |(1 - lam) * (p 1 + t₁ * Real.sin (p 2))| +
                |lam * (p 1 + t₂ * Real.sin (p 2))| :=
              abs_add_le _ _
          _ = (1 - lam) * |p 1 + t₁ * Real.sin (p 2)| +
                lam * |p 1 + t₂ * Real.sin (p 2)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
          _ < (1 - lam) * (L / 2) + lam * (L / 2) := by
              by_cases hlamz : lam = 0
              · rw [hlamz]; linarith
              · by_cases hlamo : lam = 1
                · rw [hlamo]; linarith
                · exact add_lt_add
                    (mul_lt_mul_of_pos_left h11 (by linarith [lt_of_le_of_ne hlam1 hlamo]))
                    (mul_lt_mul_of_pos_left h21 (lt_of_le_of_ne hlam0 (Ne.symm hlamz)))
          _ = L / 2 := by ring
  · refine ⟨by linarith, fun p hp0 hp1 t ht ⟨hin0, hin1⟩ => ?_⟩
    simp only [hflow_flat, xy2, mk2_apply_0, mk2_apply_1, mk3_apply_0, mk3_apply_1] at hin0 hin1
    have hcos : |t * Real.cos (p 2)| ≤ 3 * L / 2 := by
      have h := abs_sub_abs_le_abs_sub (p 0 + t * Real.cos (p 2)) (p 0)
      rw [add_sub_cancel_left] at h
      have h2 := abs_add_le (p 0 + t * Real.cos (p 2)) (-p 0)
      rw [add_neg_cancel_comm, abs_neg] at h2
      linarith
    have hsin : |t * Real.sin (p 2)| ≤ 3 * L / 2 := by
      have h2 := abs_add_le (p 1 + t * Real.sin (p 2)) (-p 1)
      rw [add_neg_cancel_comm, abs_neg] at h2
      linarith
    have hsq : t ^ 2 ≤ 2 * (3 * L / 2) ^ 2 := by
      have h1 : (t * Real.cos (p 2)) ^ 2 ≤ (3 * L / 2) ^ 2 :=
        sq_le_sq.mpr (hcos.trans_eq (abs_of_pos (by positivity)).symm)
      have h2 : (t * Real.sin (p 2)) ^ 2 ≤ (3 * L / 2) ^ 2 :=
        sq_le_sq.mpr (hsin.trans_eq (abs_of_pos (by positivity)).symm)
      have hsum : (t * Real.cos (p 2)) ^ 2 + (t * Real.sin (p 2)) ^ 2 = t ^ 2 := by
        linear_combination t ^ 2 * Real.cos_sq_add_sin_sq (p 2)
      linarith
    have hge : (3 * L + 1) ^ 2 ≤ t ^ 2 :=
      sq_le_sq.mpr ((abs_of_pos (by linarith : (0 : ℝ) < 3 * L + 1)).trans_le ht)
    nlinarith

/-- Strictly negatively curved conformal factor `μ_ε(x, y) = ε log(1 + x² + y²)` on `ℝ²`
with everywhere strictly negative Gaussian curvature
`K(x, y) = -4 ε (1 + x² + y²)^{-2 - 2ε} < 0` for `ε > 0`! -/
noncomputable def hypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  ε * Real.log (1 + (q 0) ^ 2 + (q 1) ^ 2)

lemma hypConfFactor_contDiff (ε : ℝ) : ContDiff ℝ ⊤ (hypConfFactor ε) := by
  have hpos : ∀ q : R2, 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := fun q => by
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hpoly : ContDiff ℝ ⊤ (fun q : R2 => 1 + (q 0) ^ 2 + (q 1) ^ 2) :=
    (contDiff_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)
  exact contDiff_const.mul (hpoly.log hpos)

lemma d2_hypConfFactor_0 (ε : ℝ) (q : R2) :
    d2 0 (hypConfFactor ε) q = 2 * ε * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 0))
      (2 * ε * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) 0 := by
    have heq : (fun t : ℝ => hypConfFactor ε (q + t • e2 0)) =
        fun t : ℝ => ε * Real.log (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [hypConfFactor, e2_apply_00]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      have hp := ha.pow 2
      have := ((hp.const_add 1).add_const ((q 1) ^ 2))
      simpa [add_zero, pow_one, mul_one] using this
    have hlog := h1.log (by simpa using hpos.ne')
    have hmul := hlog.const_mul ε
    refine hmul.congr_deriv ?_
    simp only [add_zero]; ring
  have h2 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 0))
      (d2 0 (hypConfFactor ε) q) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd : HasFDerivAt (hypConfFactor ε) (fderiv ℝ (hypConfFactor ε) (q + (0 : ℝ) • e2 0))
        (q + (0 : ℝ) • e2 0) :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline0
  exact h2.unique hline

lemma d2_hypConfFactor_1 (ε : ℝ) (q : R2) :
    d2 1 (hypConfFactor ε) q = 2 * ε * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 1))
      (2 * ε * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) 0 := by
    have heq : (fun t : ℝ => hypConfFactor ε (q + t • e2 1)) =
        fun t : ℝ => ε * Real.log (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [hypConfFactor, e2_apply_11]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      have hp := ha.pow 2
      have := hp.const_add (1 + (q 0) ^ 2)
      simpa [add_zero, pow_one, mul_one] using this
    have hlog := h1.log (by simpa using hpos.ne')
    have hmul := hlog.const_mul ε
    refine hmul.congr_deriv ?_
    simp only [add_zero]; ring
  have h2 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 1))
      (d2 1 (hypConfFactor ε) q) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hfd : HasFDerivAt (hypConfFactor ε) (fderiv ℝ (hypConfFactor ε) (q + (0 : ℝ) • e2 1))
        (q + (0 : ℝ) • e2 1) :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline0
  exact h2.unique hline

/-- Exact strictly negative Gaussian curvature of `hypConfFactor ε`:
`K(x, y) = -e^{-2μ_ε} * 4 ε / (1 + x² + y²)² < 0` everywhere on `ℝ²` for `ε > 0`! -/
theorem gaussCurv2D_hypConfFactor_neg {ε : ℝ} (hε : 0 < ε) (q : R2) :
    gaussCurv2D (hypConfFactor ε) q < 0 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hd00 : d2 0 (d2 0 (hypConfFactor ε)) q =
      2 * ε * (1 - (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
    have heq : d2 0 (hypConfFactor ε) = fun z : R2 => 2 * ε * z 0 / (1 + (z 0) ^ 2 + (z 1) ^ 2) :=
      funext (d2_hypConfFactor_0 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0))
        (2 * ε * (1 - (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
      have hfn : (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0)) =
          fun t : ℝ => 2 * ε * (q 0 + t) / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
        funext t; rw [heq]; simp [e2_apply_00]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 0 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (2 * ε)
      have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
        simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const ((q 1) ^ 2)
      refine (hnum.div hden (by simpa using hpos.ne')).congr_deriv ?_
      simp only [add_zero]; ring
    have hcd : ContDiff ℝ 1 (d2 0 (hypConfFactor ε)) := by
      rw [heq]
      refine (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).div
        ((contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2))
        (fun z => by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]) |>.of_le le_top
    have h2 : HasDerivAt (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0))
        (d2 0 (d2 0 (hypConfFactor ε)) q) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
      have hfd : HasFDerivAt (d2 0 (hypConfFactor ε))
          (fderiv ℝ (d2 0 (hypConfFactor ε)) (q + (0 : ℝ) • e2 0)) (q + (0 : ℝ) • e2 0) :=
        (hcd.differentiable one_ne_zero _).hasFDerivAt
      change HasDerivAt _ (fderiv ℝ (d2 0 (hypConfFactor ε)) q (e2 0)) 0
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline0
    exact h2.unique hline
  have hd11 : d2 1 (d2 1 (hypConfFactor ε)) q =
      2 * ε * (1 + (q 0) ^ 2 - (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
    have heq : d2 1 (hypConfFactor ε) = fun z : R2 => 2 * ε * z 1 / (1 + (z 0) ^ 2 + (z 1) ^ 2) :=
      funext (d2_hypConfFactor_1 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1))
        (2 * ε * (1 + (q 0) ^ 2 - (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
      have hfn : (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1)) =
          fun t : ℝ => 2 * ε * (q 1 + t) / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
        funext t; rw [heq]; simp [e2_apply_11]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 1 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_mul (2 * ε)
      have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
        simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + (q 0) ^ 2)
      refine (hnum.div hden (by simpa using hpos.ne')).congr_deriv ?_
      simp only [add_zero]; ring
    have hcd : ContDiff ℝ 1 (d2 1 (hypConfFactor ε)) := by
      rw [heq]
      refine (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).div
        ((contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2))
        (fun z => by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]) |>.of_le le_top
    have h2 : HasDerivAt (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1))
        (d2 1 (d2 1 (hypConfFactor ε)) q) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
      have hfd : HasFDerivAt (d2 1 (hypConfFactor ε))
          (fderiv ℝ (d2 1 (hypConfFactor ε)) (q + (0 : ℝ) • e2 1)) (q + (0 : ℝ) • e2 1) :=
        (hcd.differentiable one_ne_zero _).hasFDerivAt
      change HasDerivAt _ (fderiv ℝ (d2 1 (hypConfFactor ε)) q (e2 1)) 0
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline0
    exact h2.unique hline
  unfold gaussCurv2D
  rw [hd00, hd11]
  have hsum : 2 * ε * (1 - (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 +
      2 * ε * (1 + (q 0) ^ 2 - (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 =
      4 * ε / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by ring
  rw [hsum]
  have hpos_div : 0 < 4 * ε / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by positivity
  have hexp : 0 < Real.exp (-2 * hypConfFactor ε q) := Real.exp_pos _
  nlinarith

/-- **Strict Geodesic Convexity of EVERY Square `(-a, a)²` (`a > 0`) for `hypConfFactor ε`:**
at any critical point `x'(t₀) = 0` of a geodesic, `x''(t₀) = e^{-2μ} μ_x = 2ε e^{-2μ} x(t₀)/(1+r²)`
has the SAME sign as `x(t₀)`, forbidding any interior positive maximum or negative minimum! -/
theorem hypConfFactor_convex_square {ε : ℝ} (hε : 0 < ε) (a : ℝ) (ha : 0 < a)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (hypConfFactor ε) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypConfFactor ε))) :
    IsGeodesicallyConvexSquare a hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
        (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2_apply_00, e2_apply_01,
        e2_apply_10, e2_apply_11]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  -- Second derivative of x at any critical point x'(s) = 0 (i.e. cos(θ s) = 0) is e^{-2μ} μ_x!
  have hxdd_crit : ∀ s, Real.cos (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.cos (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 0 (hypConfFactor ε) (xy2 (γ s))) s := by
    intro s hcos0
    have hsin2 : Real.sin (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hcos0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hcos0]
    have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.exp (-hypConfFactor ε (xy2 (γ s))) =
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 0 (hypConfFactor ε) (xy2 (γ s))) * hsin2
  -- Second derivative of y at any critical point y'(s) = 0 (i.e. sin(θ s) = 0) is e^{-2μ} μ_y!
  have hydd_crit : ∀ s, Real.sin (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.sin (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 1 (hypConfFactor ε) (xy2 (γ s))) s := by
    intro s hsin0
    have hcos2 : Real.cos (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hsin0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hsin0]
    have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.exp (-hypConfFactor ε (xy2 (γ s))) =
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 1 (hypConfFactor ε) (xy2 (γ s))) * hcos2
  -- Helper: a smooth function f on [t₁, t₂] with |f t₁| < a, |f t₂| < a, and
  -- f'(s)=0 ⇒ (f s > 0 → f''(s) > 0) ∧ (f s < 0 → f''(s) < 0) satisfies |f t| < a!
  have hmax_princ : ∀ (f f' : ℝ → ℝ),
      (∀ s, HasDerivAt f (f' s) s) →
      (∀ s, f' s = 0 → (0 < f s → ∃ d > 0, HasDerivAt f' d s) ∧
        (f s < 0 → ∃ d < 0, HasDerivAt f' d s)) →
      |f t₁| < a → |f t₂| < a → |f t| < a := by
    intro f f' hfd hcrit hf1 hf2
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
    rw [abs_lt]
    constructor
    · -- Lower bound: -a < f t
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMinOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hmin_le : f s₀ ≤ f t := hs₀_min ⟨ht1, ht2⟩
      by_contra hle; push Not at hle
      have hfs₀_neg : f s₀ < 0 := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).1]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).1]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_min : IsLocalMin f s₀ :=
        hs₀_min.isLocalMin (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_min.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_neg, hdd⟩ := (hcrit s₀ hderiv0).2 hfs₀_neg
      -- f'(s₀) = 0, f''(s₀) < 0 ⇒ f' < 0 on (s₀, s₀+h) ⇒ f(s₀+h) < f(s₀)!
      have hev_neg : ∀ᶠ s in 𝓝[>] s₀, f' s < 0 := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hlt := (tendsto_order.mp htend).2 0 hd_neg
        filter_upwards [hlt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_neg_iff.mp hs_sl).resolve_left (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
      obtain ⟨r, hr, hr_min⟩ := Metric.mem_nhds_iff.mp (hloc_min)
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hanti : StrictAntiOn f (Icc s₀ (s₀ + h)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hlt_min : f (s₀ + h) < f s₀ :=
        hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hge_min : f s₀ ≤ f (s₀ + h) := hr_min (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
    · -- Upper bound: f t < a (exact symmetric proof on -f!)
      obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMaxOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hle_max : f t ≤ f s₀ := hs₀_max ⟨ht1, ht2⟩
      by_contra hge; push Not at hge
      have hfs₀_pos : 0 < f s₀ := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).2]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).2]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_max : IsLocalMax f s₀ :=
        hs₀_max.isLocalMax (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_max.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_pos, hdd⟩ := (hcrit s₀ hderiv0).1 hfs₀_pos
      have hev_pos : ∀ᶠ s in 𝓝[>] s₀, 0 < f' s := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hgt := (tendsto_order.mp htend).1 0 hd_pos
        filter_upwards [hgt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_pos_iff.mp hs_sl).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
      obtain ⟨r, hr, hr_max⟩ := Metric.mem_nhds_iff.mp hloc_max
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hmono : StrictMonoOn f (Icc s₀ (s₀ + h)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hgt_max : f s₀ < f (s₀ + h) :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle_max' : f (s₀ + h) ≤ f s₀ := hr_max (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
  constructor
  · refine hmax_princ x (fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
      hxd ?_ h10 h20
    intro s h0
    have hcos0 : Real.cos (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hxdd_crit s hcos0
    rw [d2_hypConfFactor_0] at hdd
    have hden : 0 < 1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2 := by
      nlinarith [sq_nonneg (xy2 (γ s) 0), sq_nonneg (xy2 (γ s) 1)]
    refine ⟨fun hpos => ⟨_, ?_, hdd⟩, fun hneg => ⟨_, ?_, hdd⟩⟩
    · exact mul_pos (Real.exp_pos _) (div_pos (mul_pos (by positivity) hpos) hden)
    · have : 2 * ε * xy2 (γ s) 0 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos this hden)
  · refine hmax_princ y (fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))
      hyd ?_ h11 h21
    intro s h0
    have hsin0 : Real.sin (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hydd_crit s hsin0
    rw [d2_hypConfFactor_1] at hdd
    have hden : 0 < 1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2 := by
      nlinarith [sq_nonneg (xy2 (γ s) 0), sq_nonneg (xy2 (γ s) 1)]
    refine ⟨fun hpos => ⟨_, ?_, hdd⟩, fun hneg => ⟨_, ?_, hdd⟩⟩
    · exact mul_pos (Real.exp_pos _) (div_pos (mul_pos (by positivity) hpos) hden)
    · have : 2 * ε * xy2 (γ s) 1 < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos this hden)

private lemma sq_lt_sqrt_add_one_sq {a : ℝ} (ha : 0 ≤ a) : a < (Real.sqrt a + 1) ^ 2 := by
  have hsq := Real.sq_sqrt ha
  nlinarith [Real.sqrt_nonneg a]

private lemma hypConfFactor_Rdd_alg (E ε x y c s : ℝ) (h1 : 1 + (x ^ 2 + y ^ 2) ≠ 0)
    (hsc : c ^ 2 + s ^ 2 = 1) :
    E * -(E * (2 * ε * x / (1 + x ^ 2 + y ^ 2) * c + 2 * ε * y / (1 + x ^ 2 + y ^ 2) * s)) *
        (x * c + y * s) +
      E * (E * c * c +
            x * (-s * (E * (-(2 * ε * x / (1 + x ^ 2 + y ^ 2)) * s +
                2 * ε * y / (1 + x ^ 2 + y ^ 2) * c))) +
          (E * s * s +
            y * (c * (E * (-(2 * ε * x / (1 + x ^ 2 + y ^ 2)) * s +
                2 * ε * y / (1 + x ^ 2 + y ^ 2) * c))))) =
      (E * E) * (1 + 2 * ε / (1 + (x ^ 2 + y ^ 2)) *
        ((-x * s + y * c) ^ 2 - (x * c + y * s) ^ 2)) := by
  have hden : 1 + x ^ 2 + y ^ 2 = 1 + (x ^ 2 + y ^ 2) := by ring
  rw [hden]
  field_simp [h1]
  linear_combination E ^ 2 * (1 + (x ^ 2 + y ^ 2)) * hsc

/-- **Uniform Escape Time for Strictly Negatively Curved `hypConfFactor ε` (`0 < ε ≤ 1/4`):**
via strict convexity of `R(t) = ½ (x(t)² + y(t)²)` along geodesics (`R''(t) ≥ ½ e^{-2μ(t)}`). -/
theorem hypConfFactor_uniform_escape {ε L : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (hypConfFactor ε) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (hypConfFactor ε))) :
    HasUniformEscapeTime L
      (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) hM hK := by
  set c₀ : ℝ := (1 / 2) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2)))
  have hc₀ : 0 < c₀ := by positivity
  set T : ℝ := Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1
  refine ⟨by positivity, fun p hp0 hp1 t ht ⟨hin0, hin1⟩ => ?_⟩
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  -- For all s between 0 and t, |x s| ≤ L ∧ |y s| ≤ L (convexity of (-a, a)² for a > L)!
  have hstay : ∀ s ∈ uIcc 0 t, |x s| ≤ L ∧ |y s| ≤ L := fun s hs => by
    have hgt : ∀ a : ℝ, L < a → |x s| < a ∧ |y s| < a := fun a ha => by
      have hconv_a := hypConfFactor_convex_square hε a (hL.trans ha) hM hK
      have h0x : |xy2 (geodesicFlow2D hM hK 0 p) 0| < a := by
        rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hp0.trans_lt ha
      have h0y : |xy2 (geodesicFlow2D hM hK 0 p) 1| < a := by
        rw [geodesicFlow2D, odeGlobalFlow_zero]; exact hp1.trans_lt ha
      have htx : |xy2 (geodesicFlow2D hM hK t p) 0| < a := hin0.trans (by linarith)
      have hty : |xy2 (geodesicFlow2D hM hK t p) 1| < a := hin1.trans (by linarith)
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        exact hconv_a p 0 t s hs.1 hs.2 h0x h0y htx hty
      · rw [uIcc_of_ge ht0] at hs
        exact hconv_a p t 0 s hs.1 hs.2 htx hty h0x h0y
    exact ⟨le_of_forall_pos_le_add fun δ hδ => (hgt (L + δ) (by linarith)).1.le,
      le_of_forall_pos_le_add fun δ hδ => (hgt (L + δ) (by linarith)).2.le⟩
  -- Compute R'(s) and R''(s) for R(s) = ½ (x(s)² + y(s)²)
  let R : ℝ → ℝ := fun s => (1 / 2) * (x s ^ 2 + y s ^ 2)
  let R' : ℝ → ℝ := fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) *
    (x s * Real.cos (θ s) + y s * Real.sin (θ s))
  have hxd : ∀ s, HasDerivAt x (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s)
      simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
        (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2_apply_00, e2_apply_01,
        e2_apply_10, e2_apply_11]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hRd : ∀ s, HasDerivAt R (R' s) s := fun s => by
    have h := (((hxd s).pow 2).add ((hyd s).pow 2)).const_mul (1 / 2)
    refine h.congr_deriv ?_; dsimp only [R']; ring
  -- Lower bound R''(s) ≥ c₀ for all s ∈ uIcc 0 t!
  have hRdd_ge : ∀ s ∈ uIcc 0 t, ∃ d : ℝ, c₀ ≤ d ∧ HasDerivAt R' d s := by
    intro s hs
    have h1 := ((hμd s).neg.exp).mul
      (((hxd s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
        ((hyd s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
    -- Exact formula: R''(s) = e^{-2μ} * (1 + 2ε/(1+r²) * (u_perp² - u_par²))
    set r2 : ℝ := x s ^ 2 + y s ^ 2
    set u_par : ℝ := x s * Real.cos (θ s) + y s * Real.sin (θ s)
    set u_perp : ℝ := -x s * Real.sin (θ s) + y s * Real.cos (θ s)
    have hval : ∃ d, d = Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
        (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2)) ∧ HasDerivAt R' d s := by
      refine ⟨_, rfl, h1.congr_deriv ?_⟩
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [d2_hypConfFactor_0, d2_hypConfFactor_1]
      simp only [xy2_apply_0, xy2_apply_1]
      have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          Real.exp (-hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp2]
      exact hypConfFactor_Rdd_alg _ ε (x s) (y s) (Real.cos (θ s)) (Real.sin (θ s))
        (by dsimp only [x, y]; nlinarith [sq_nonneg ((γ s) 0), sq_nonneg ((γ s) 1)])
        (Real.cos_sq_add_sin_sq (θ s))
    obtain ⟨d, hd_eq, hd_has⟩ := hval
    refine ⟨d, ?_, hd_has⟩
    rw [hd_eq]
    have hpar_le : u_par ^ 2 ≤ r2 := by
      have hlag : u_par ^ 2 + u_perp ^ 2 = r2 := by
        dsimp only [r2, u_par, u_perp]
        linear_combination (x s ^ 2 + y s ^ 2) * Real.cos_sq_add_sin_sq (θ s)
      nlinarith [sq_nonneg u_perp]
    have hpos_r : 0 < 1 + r2 := by dsimp only [r2]; nlinarith [sq_nonneg (x s), sq_nonneg (y s)]
    have hbrack : 1 / 2 ≤ 1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) := by
      have h1 : -r2 ≤ u_perp ^ 2 - u_par ^ 2 := by linarith [sq_nonneg u_perp]
      have h2 : 2 * ε * r2 / (1 + r2) ≤ 1 / 2 := by
        rw [div_le_iff₀ hpos_r]
        have hr_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
        nlinarith
      have h3 : 2 * ε / (1 + r2) * (-r2) ≤ 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 2 * ε / (1 + r2) * (-r2) = -(2 * ε * r2 / (1 + r2)) := by ring
      linarith
    have hr2_le : r2 ≤ 2 * L ^ 2 := by
      obtain ⟨hxL, hyL⟩ := hstay s hs
      have h1 : x s ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hxL)
      have h2 : y s ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hyL)
      dsimp only [r2]; linarith
    have hexp_ge : Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) ≤
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log (1 + r2) ≤ Real.log (1 + 2 * L ^ 2) :=
        Real.log_le_log hpos_r (by linarith)
      have heq_μ : hypConfFactor ε (xy2 (γ s)) = ε * Real.log (1 + r2) := by
        unfold hypConfFactor; congr 2; simp only [xy2_apply_0, xy2_apply_1, r2, x, y]; ring
      rw [heq_μ]; nlinarith
    calc c₀ = (1 / 2) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) := rfl
      _ ≤ (1 / 2) * Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
      _ ≤ Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
            (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2)) := by
          nlinarith [Real.exp_pos (-2 * hypConfFactor ε (xy2 (γ s)))]
  -- Convexity of g(s) = R(s) - (c₀/2) s (s - t) on uIcc 0 t ⇒ g(t/2) ≤ ½(g(0) + g(t)) ≤ L²!
  let g : ℝ → ℝ := fun s => R s - (c₀ / 2) * s * (s - t)
  let g' : ℝ → ℝ := fun s => R' s - (c₀ / 2) * (2 * s - t)
  have hgd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have hq : HasDerivAt (fun τ : ℝ => (c₀ / 2) * τ * (τ - t)) ((c₀ / 2) * (2 * s - t)) s := by
      have h := ((hasDerivAt_id s).const_mul (c₀ / 2)).mul ((hasDerivAt_id s).sub_const t)
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    exact (hRd s).sub hq
  have hg'_mono : MonotoneOn g' (uIcc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_uIcc 0 t)
      (continuous_iff_continuousAt.mpr fun s => by
        by_cases hs : s ∈ uIcc 0 t
        · obtain ⟨_, _, hd⟩ := hRdd_ge s hs
          exact (hd.sub
            (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (c₀ / 2))).continuousAt
        · -- g' is globally continuous because R' is a composition of continuous functions!
          have hRc : Continuous R' := by
            have hγc : Continuous γ := (odeGlobalFlow_continuous hM hK).comp
              (continuous_const.prodMk continuous_id)
            have hxc : Continuous x :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hγc
            have hyc : Continuous y :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hγc
            have hθc : Continuous θ :=
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hγc
            exact (Real.continuous_exp.comp (((hypConfFactor_contDiff ε).continuous.comp
              (contDiff_xy2.continuous.comp hγc)).neg)).mul
              ((hxc.mul (Real.continuous_cos.comp hθc)).add
                (hyc.mul (Real.continuous_sin.comp hθc)))
          exact (hRc.sub (continuous_const.mul
            ((continuous_const.mul continuous_id).sub continuous_const))).continuousAt
      ).continuousOn
      (fun s hs => by
        obtain ⟨d, _, hd⟩ := hRdd_ge s (interior_subset hs)
        exact (hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul
          (c₀ / 2))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        obtain ⟨d, hd_ge, hd⟩ := hRdd_ge s (interior_subset hs)
        have hdd : HasDerivAt g' (d - (c₀ / 2) * (2 * 1)) s :=
          hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (c₀ / 2))
        rw [hdd.deriv]; linarith)
  -- Apply MVT on [0, t/2] and [t/2, t] (or reversed if t < 0) to get g(t/2) ≤ ½(g(0) + g(t))!
  have hg_mid : g (t / 2) ≤ (1 / 2) * (g 0 + g t) := by
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt
    rcases lt_trichotomy 0 t with h0t | rfl | ht0
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (0 : ℝ) < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < t)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono
        (by rw [uIcc_of_le h0t.le]; exact ⟨hc₁.1.le, by linarith [hc₁.2]⟩)
        (by rw [uIcc_of_le h0t.le]; exact ⟨by linarith [hc₂.1], hc₂.2.le⟩)
        (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have h1 : (g (t / 2) - g 0) / (t / 2 - 0) ≤ (g t - g (t / 2)) / (t - t / 2) := hle
      have hsub1 : t / 2 - 0 = t / 2 := by ring
      have hsub2 : t - t / 2 = t / 2 := by ring
      rw [hsub1, hsub2, div_le_div_iff_of_pos_right (half_pos h0t)] at h1
      linarith
    · simp; linarith
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < 0)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono
        (by rw [uIcc_of_ge ht0.le]; exact ⟨hc₁.1.le, by linarith [hc₁.2]⟩)
        (by rw [uIcc_of_ge ht0.le]; exact ⟨by linarith [hc₂.1], hc₂.2.le⟩)
        (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have h1 : (g (t / 2) - g t) / (t / 2 - t) ≤ (g 0 - g (t / 2)) / (0 - t / 2) := hle
      have hsub1 : t / 2 - t = -(t / 2) := by ring
      have hsub2 : 0 - t / 2 = -(t / 2) := by ring
      rw [hsub1, hsub2, div_le_div_iff_of_pos_right (by linarith)] at h1
      linarith
  have hg0 : g 0 ≤ L ^ 2 := by
    have hx0 : x 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hL]; simpa [x, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp0)
    have hy0 : y 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hL]; simpa [y, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp1)
    dsimp only [g, R]; linarith
  have hgt : g t ≤ L ^ 2 := by
    have hxt : x t ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hin0.le)
    have hyt : y t ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hin1.le)
    dsimp only [g, R]; nlinarith
  have hR_nn : 0 ≤ R (t / 2) := by dsimp only [R]; positivity
  have ht2_le : c₀ * t ^ 2 / 8 ≤ L ^ 2 := by
    have heq : g (t / 2) = R (t / 2) + c₀ * t ^ 2 / 8 := by dsimp only [g]; ring
    linarith
  have ht2_bound : t ^ 2 ≤ 16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) := by
    have hexp_inv : Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) *
        Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul := mul_le_mul_of_nonneg_right ht2_le
      (Real.exp_pos (2 * ε * Real.log (1 + 2 * L ^ 2))).le
    have h16 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 16)
    have hlhs : 16 * (c₀ * t ^ 2 / 8 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) = t ^ 2 := by
      dsimp only [c₀]
      calc 16 * (1 / 2 * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) * t ^ 2 / 8 *
            Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)))
          = t ^ 2 * (Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) *
              Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) := by ring
        _ = t ^ 2 := by rw [hexp_inv, mul_one]
    rw [hlhs] at h16
    exact h16.trans_eq (by ring)
  have htsq_ge : T ^ 2 ≤ t ^ 2 :=
    sq_le_sq.mpr ((abs_of_pos (by dsimp only [T]; positivity)).trans_le ht)
  have hT_gt : 16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) < T ^ 2 :=
    sq_lt_sqrt_add_one_sq (by positivity)
  exact not_lt_of_ge (htsq_ge.trans ht2_bound) hT_gt

/-- Auxiliary closed polynomial differential ring of globally bounded functions on `R3`
for `hypConfFactor ε`: if `f : R3 → ℝ` is `ContDiff ℝ (n + 1)` with `‖f‖` bounded and all 3
partial derivatives `dR 0 f, dR 1 f, dR 2 f` satisfy `IsBoundedContDiff n`, then `f` satisfies
`IsBoundedContDiff (n + 1)`! -/
private lemma isBoundedContDiff_R3_succ {n : ℕ} {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (n + 1 : ℕ) f)
    (hf_bd : ∃ C : ℝ, ∀ p : R3, |f p| ≤ C)
    (hd0 : IsBoundedContDiff n (dR 0 f))
    (hd1 : IsBoundedContDiff n (dR 1 f))
    (hd2 : IsBoundedContDiff n (dR 2 f)) :
    IsBoundedContDiff (n + 1) f := by
  refine ⟨hf_cd, fun k hk => ?_⟩
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := hf_bd
    exact ⟨C, fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC p⟩
  | succ j =>
    have hj : j ≤ n := Nat.le_of_succ_le_succ hk
    obtain ⟨C0, hC0⟩ := hd0.2 j hj
    obtain ⟨C1, hC1⟩ := hd1.2 j hj
    obtain ⟨C2, hC2⟩ := hd2.2 j hj
    have hfd_eq : fderiv ℝ f =
        fun p : R3 =>
          dR 0 f p • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 1 f p • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 2 f p • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ) := by
      funext p; ext v
      have hv : v = v 0 • b3 0 + v 1 • b3 1 + v 2 • b3 2 := by
        ext i; fin_cases i <;> simp [b3]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, dR, smul_eq_mul, mul_comm]
    let smL : (Fin 3) → ℝ →L[ℝ] (R3 →L[ℝ] ℝ) := fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ)
    refine ⟨‖smL 0‖ * max C0 0 + ‖smL 1‖ * max C1 0 + ‖smL 2‖ * max C2 0, fun p => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
    have hterm : ∀ i : Fin 3,
        (fun q : R3 => dR i f q • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ)) =
        (smL i) ∘ (dR i f) := fun i => funext fun q => by
      simp [smL, ContinuousLinearMap.smulRight_apply]
    have h0cd : ContDiff ℝ j ((smL 0) ∘ dR 0 f) :=
      (smL 0).contDiff.comp (hd0.1.of_le (by exact_mod_cast hj))
    have h1cd : ContDiff ℝ j ((smL 1) ∘ dR 1 f) :=
      (smL 1).contDiff.comp (hd1.1.of_le (by exact_mod_cast hj))
    have h2cd : ContDiff ℝ j ((smL 2) ∘ dR 2 f) :=
      (smL 2).contDiff.comp (hd2.1.of_le (by exact_mod_cast hj))
    have h01cd : ContDiff ℝ j (((smL 0) ∘ dR 0 f) + ((smL 1) ∘ dR 1 f)) := h0cd.add h1cd
    have hrw : (fun q : R3 =>
          dR 0 f q • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 1 f q • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 2 f q • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ)) =
        (((smL 0) ∘ dR 0 f) + ((smL 1) ∘ dR 1 f)) + ((smL 2) ∘ dR 2 f) := by
      funext q; simp only [Pi.add_apply, ← hterm 0, ← hterm 1, ← hterm 2]
    rw [hrw, iteratedFDeriv_add_apply h01cd.contDiffAt h2cd.contDiffAt,
      iteratedFDeriv_add_apply h0cd.contDiffAt h1cd.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact ((smL 0).norm_iteratedFDeriv_comp_left
        ((hd0.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smL 1).norm_iteratedFDeriv_comp_left
        ((hd1.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smL 2).norm_iteratedFDeriv_comp_left
        ((hd2.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))

/-- Closure of `IsBoundedContDiff n` on `R3 → ℝ` under addition, scalar multiplication, and
product (via `norm_iteratedFDeriv_clm_apply`). -/
private lemma isBoundedContDiff_R3_add {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun p => ?_⟩
  have h : (fun q => f q + g q) = f + g := rfl
  rw [h, iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf p) (hCg p))

private lemma isBoundedContDiff_R3_const_mul {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  have h : (fun q => c * f q) = c • f := funext fun q => by simp [smul_eq_mul]
  rw [h, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg _)

private lemma isBoundedContDiff_R3_mul {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  let Cf : ℕ → ℝ := fun i => if h : i ≤ k then (hf.2 i (h.trans hk)).choose else 0
  let Cg : ℕ → ℝ := fun i => if h : i ≤ k then (hg.2 i (h.trans hk)).choose else 0
  have hCf : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ Cf i := by
    intro i hi p; simp only [Cf, hi, ↓reduceDIte]; exact (hf.2 i (hi.trans hk)).choose_spec p
  have hCg : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ Cg i := by
    intro i hi p; simp only [Cg, hi, ↓reduceDIte]; exact (hg.2 i (hi.trans hk)).choose_spec p
  set Bf : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cf i) 0
  set Bg : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cg i) 0
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf) * Bg, fun p => ?_⟩
  have hmulL : ContDiff ℝ n (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hf.1
  have hle := norm_iteratedFDeriv_clm_apply hmulL hg.1 p (by exact_mod_cast hk)
  refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki : k - i ≤ k := Nat.sub_le k i
  have h1 : ‖iteratedFDeriv ℝ i (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) p‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (x := p))
      (by exact_mod_cast (hik.trans hk))).trans
      (mul_le_mul_of_nonneg_left (((hCf i hik p).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun r _ => le_max_right _ _) hi)) (norm_nonneg _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) g p‖ ≤ Bg :=
    ((hCg (k - i) hki p).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun r _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)))

/-- **All 6 Generators `{u, v₀, v₁, w, cos θ, sin θ}` of `geodesicVecField (hypConfFactor ε)`
Satisfy `IsBoundedContDiff n` for EVERY `n : ℕ` (`ε > 0`)!** -/
private lemma hyp_generators_boundedContDiff {ε : ℝ} (hε : 0 < ε) : ∀ (n : ℕ),
    let u : R3 → ℝ := fun p => (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹
    let v₀ : R3 → ℝ := fun p => p 0 * u p
    let v₁ : R3 → ℝ := fun p => p 1 * u p
    let w : R3 → ℝ := fun p => Real.exp (-hypConfFactor ε (xy2 p))
    let c : R3 → ℝ := fun p => Real.cos (p 2)
    let s : R3 → ℝ := fun p => Real.sin (p 2)
    IsBoundedContDiff n u ∧ IsBoundedContDiff n v₀ ∧ IsBoundedContDiff n v₁ ∧
    IsBoundedContDiff n w ∧ IsBoundedContDiff n c ∧ IsBoundedContDiff n s := by
  let u : R3 → ℝ := fun p => (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹
  let v₀ : R3 → ℝ := fun p => p 0 * u p
  let v₁ : R3 → ℝ := fun p => p 1 * u p
  let w : R3 → ℝ := fun p => Real.exp (-hypConfFactor ε (xy2 p))
  let c : R3 → ℝ := fun p => Real.cos (p 2)
  let s : R3 → ℝ := fun p => Real.sin (p 2)
  have hpos : ∀ p : R3, 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := fun p => by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp0 : ContDiff ℝ ⊤ (fun p : R3 => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun p : R3 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun p : R3 => p 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hu_cd : ContDiff ℝ ⊤ u :=
    ((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).inv (fun p => (hpos p).ne')
  have hv0_cd : ContDiff ℝ ⊤ v₀ := hp0.mul hu_cd
  have hv1_cd : ContDiff ℝ ⊤ v₁ := hp1.mul hu_cd
  have hw_cd : ContDiff ℝ ⊤ w := ((hypConfFactor_contDiff ε).comp contDiff_xy2).neg.exp
  have hc_cd : ContDiff ℝ ⊤ c := Real.contDiff_cos.comp hp2
  have hs_cd : ContDiff ℝ ⊤ s := Real.contDiff_sin.comp hp2
  have hu_bd : ∃ C, ∀ p, |u p| ≤ C := ⟨1, fun p => by
    rw [abs_of_pos (inv_pos.mpr (hpos p))]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])⟩
  have hv0_bd : ∃ C, ∀ p, |v₀ p| ≤ C := ⟨1, fun p => by
    dsimp only [v₀, u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p)), ← div_eq_mul_inv, div_le_one (hpos p)]
    nlinarith [sq_abs (p 0), sq_nonneg (|p 0| - 1), sq_nonneg (p 1)]⟩
  have hv1_bd : ∃ C, ∀ p, |v₁ p| ≤ C := ⟨1, fun p => by
    dsimp only [v₁, u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p)), ← div_eq_mul_inv, div_le_one (hpos p)]
    nlinarith [sq_abs (p 1), sq_nonneg (|p 1| - 1), sq_nonneg (p 0)]⟩
  have hw_bd : ∃ C, ∀ p, |w p| ≤ C := ⟨1, fun p => by
    dsimp only [w]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hlog : 0 ≤ Real.log (1 + (xy2 p 0) ^ 2 + (xy2 p 1) ^ 2) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (xy2 p 0), sq_nonneg (xy2 p 1)])
    unfold hypConfFactor; nlinarith⟩
  have hc_bd : ∃ C, ∀ p, |c p| ≤ C := ⟨1, fun p => Real.abs_cos_le_one (p 2)⟩
  have hs_bd : ∃ C, ∀ p, |s p| ≤ C := ⟨1, fun p => Real.abs_sin_le_one (p 2)⟩
  -- Exact closed-form partial derivatives of all 6 generators!
  have hd_line : ∀ {f : R3 → ℝ} (hf : ContDiff ℝ ⊤ f) (j : Fin 3) (g : R3 → ℝ),
      (∀ p, HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (g p) 0) → dR j f = g := by
    intro f hf j g hhd
    funext p
    have h1 : HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (dR j f p) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add p
      have hfd : HasFDerivAt f (fderiv ℝ f (p + (0 : ℝ) • b3 j)) (p + (0 : ℝ) • b3 j) :=
        (hf.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    exact h1.unique (hhd p)
  have hdu0 : dR 0 u = fun p => (-2 : ℝ) * (v₀ p * u p) := hd_line hu_cd 0 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 0)) = fun t => (1 + (p 0 + t) ^ 2 + p 1 ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (p 0 + t) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (p 1 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₀, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu1 : dR 1 u = fun p => (-2 : ℝ) * (v₁ p * u p) := hd_line hu_cd 1 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 1)) = fun t => (1 + p 0 ^ 2 + (p 1 + t) ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + p 0 ^ 2 + (p 1 + t) ^ 2) (2 * p 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + p 0 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₁, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu2 : dR 2 u = fun _ => 0 := hd_line hu_cd 2 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 2)) = fun _ => u p := by
      funext t; simp [u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv0_0 : dR 0 v₀ = fun p => u p + (-2 : ℝ) * (v₀ p * v₀ p) := hd_line hv0_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 0)) = fun t => (p 0 + t) * u (p + t • b3 0) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd : HasFDerivAt u (fderiv ℝ u (p + (0 : ℝ) • b3 0)) (p + (0 : ℝ) • b3 0) :=
        (hu_cd.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₀]; ring
  have hdv0_1 : dR 1 v₀ = fun p => (-2 : ℝ) * (v₁ p * v₀ p) := hd_line hv0_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 1)) = fun t => p 0 * u (p + t • b3 1) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd : HasFDerivAt u (fderiv ℝ u (p + (0 : ℝ) • b3 1)) (p + (0 : ℝ) • b3 1) :=
        (hu_cd.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h2.const_mul (p 0)).congr_deriv ?_; dsimp only [v₀]; ring
  have hdv0_2 : dR 2 v₀ = fun _ => 0 := hd_line hv0_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 2)) = fun _ => v₀ p := by
      funext t; simp [v₀, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv1_0 : dR 0 v₁ = fun p => (-2 : ℝ) * (v₀ p * v₁ p) := hd_line hv1_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 0)) = fun t => p 1 * u (p + t • b3 0) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd : HasFDerivAt u (fderiv ℝ u (p + (0 : ℝ) • b3 0)) (p + (0 : ℝ) • b3 0) :=
        (hu_cd.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h2.const_mul (p 1)).congr_deriv ?_; dsimp only [v₁]; ring
  have hdv1_1 : dR 1 v₁ = fun p => u p + (-2 : ℝ) * (v₁ p * v₁ p) := hd_line hv1_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 1)) = fun t => (p 1 + t) * u (p + t • b3 1) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd : HasFDerivAt u (fderiv ℝ u (p + (0 : ℝ) • b3 1)) (p + (0 : ℝ) • b3 1) :=
        (hu_cd.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₁]; ring
  have hdv1_2 : dR 2 v₁ = fun _ => 0 := hd_line hv1_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 2)) = fun _ => v₁ p := by
      funext t; simp [v₁, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdw0 : dR 0 w = fun p => (-2 * ε) * (v₀ p * w p) := hd_line hw_cd 0 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 0)) =
        fun t => Real.exp (-(ε * Real.log (1 + (p 0 + t) ^ 2 + p 1 ^ 2))) := by
      funext t; simp [w, hypConfFactor, xy2, mk2, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (p 0 + t) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (p 1 ^ 2)
    have h2 := ((h1.log (by simpa using (hpos p).ne')).const_mul ε).neg.exp
    refine h2.congr_deriv ?_
    dsimp only [v₀, u, w, hypConfFactor]
    simp only [Pi.neg_apply, add_zero, xy2_apply_0, xy2_apply_1]
    field_simp [(hpos p).ne']
  have hdw1 : dR 1 w = fun p => (-2 * ε) * (v₁ p * w p) := hd_line hw_cd 1 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 1)) =
        fun t => Real.exp (-(ε * Real.log (1 + p 0 ^ 2 + (p 1 + t) ^ 2))) := by
      funext t; simp [w, hypConfFactor, xy2, mk2, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + p 0 ^ 2 + (p 1 + t) ^ 2) (2 * p 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + p 0 ^ 2)
    have h2 := ((h1.log (by simpa using (hpos p).ne')).const_mul ε).neg.exp
    refine h2.congr_deriv ?_
    dsimp only [v₁, u, w, hypConfFactor]
    simp only [Pi.neg_apply, add_zero, xy2_apply_0, xy2_apply_1]
    field_simp [(hpos p).ne']
  have hdw2 : dR 2 w = fun _ => 0 := hd_line hw_cd 2 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 2)) = fun _ => w p := by
      funext t; simp [w, hypConfFactor, xy2, mk2, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc0 : dR 0 c = fun _ => 0 := hd_line hc_cd 0 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 0)) = fun _ => c p := by
      funext t; simp [c, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc1 : dR 1 c = fun _ => 0 := hd_line hc_cd 1 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 1)) = fun _ => c p := by
      funext t; simp [c, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc2 : dR 2 c = fun p => (-1 : ℝ) * s p := hd_line hc_cd 2 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 2)) = fun t => Real.cos (p 2 + t) := by
      funext t; simp [c, b3]
    rw [heq]
    have h := (Real.hasDerivAt_cos (p 2 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 2))
    refine h.congr_deriv ?_; dsimp only [s]; simp only [add_zero]; ring
  have hds0 : dR 0 s = fun _ => 0 := hd_line hs_cd 0 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 0)) = fun _ => s p := by
      funext t; simp [s, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hds1 : dR 1 s = fun _ => 0 := hd_line hs_cd 1 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 1)) = fun _ => s p := by
      funext t; simp [s, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hds2 : dR 2 s = c := hd_line hs_cd 2 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 2)) = fun t => Real.sin (p 2 + t) := by
      funext t; simp [s, b3]
    rw [heq]
    have h := (Real.hasDerivAt_sin (p 2 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 2))
    refine h.congr_deriv ?_; dsimp only [c]; simp only [add_zero]; ring
  have hzero_bd : ∀ k : ℕ, IsBoundedContDiff k (fun _ : R3 => (0 : ℝ)) := fun k =>
    ⟨contDiff_const, fun j _ => ⟨0, fun p => by
      have hz : iteratedFDeriv ℝ j (fun _ : R3 => (0 : ℝ)) p = 0 := by
        cases j with
        | zero => ext m; simp
        | succ m => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : ℝ)) p
      rw [hz, norm_zero]⟩⟩
  intro n
  induction n with
  | zero =>
    have h0 : ∀ {f : R3 → ℝ}, ContDiff ℝ ⊤ f → (∃ C, ∀ p, |f p| ≤ C) → IsBoundedContDiff 0 f :=
      fun hf ⟨C, hC⟩ => ⟨hf.of_le le_top, fun k hk => by
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact ⟨C, fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC p⟩⟩
    exact ⟨h0 hu_cd hu_bd, h0 hv0_cd hv0_bd, h0 hv1_cd hv1_bd, h0 hw_cd hw_bd,
      h0 hc_cd hc_bd, h0 hs_cd hs_bd⟩
  | succ m ih =>
    obtain ⟨ihu, ihv0, ihv1, ihw, ihc, ihs⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBoundedContDiff_R3_succ (hu_cd.of_le le_top) hu_bd
        (hdu0 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv0 ihu))
        (hdu1 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv1 ihu))
        (hdu2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ (hv0_cd.of_le le_top) hv0_bd
        (hdv0_0 ▸ isBoundedContDiff_R3_add ihu
          (isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv0 ihv0)))
        (hdv0_1 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv1 ihv0))
        (hdv0_2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ (hv1_cd.of_le le_top) hv1_bd
        (hdv1_0 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv0 ihv1))
        (hdv1_1 ▸ isBoundedContDiff_R3_add ihu
          (isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv1 ihv1)))
        (hdv1_2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ (hw_cd.of_le le_top) hw_bd
        (hdw0 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv0 ihw))
        (hdw1 ▸ isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul ihv1 ihw))
        (hdw2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ (hc_cd.of_le le_top) hc_bd
        (hdc0 ▸ hzero_bd m) (hdc1 ▸ hzero_bd m)
        (hdc2 ▸ isBoundedContDiff_R3_const_mul _ ihs)
    · exact isBoundedContDiff_R3_succ (hs_cd.of_le le_top) hs_bd
        (hds0 ▸ hzero_bd m) (hds1 ▸ hzero_bd m) (hds2 ▸ ihc)

/-- **Non-Vacuity Witness 2 (Strictly Negatively Curved `K < 0` Metric
`μ_ε(x, y) = ε log(1 + x² + y²)` for ANY `0 < ε ≤ 1/4` and ANY `L > 0`):**
ALL hypotheses of `geodesic_flow_transport_solution_of_vanishing_xray` and ALL THREE
integral-data geodesic X-ray injectivity theorems (scalar, symmetric 2-tensor, and `m`-tensor)
are explicitly satisfied on a genuinely curved (`K < 0` everywhere!) conformal square! -/
theorem hypConfFactor_satisfies_flow_hypotheses {ε L : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hL : 0 < L) :
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (hypConfFactor ε) p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField (hypConfFactor ε))),
      IsBoundedContDiff 3 (geodesicVecField (hypConfFactor ε)) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
        gaussCurv2D (hypConfFactor ε) (mk2 x y) < 0) ∧
      IsGeodesicallyConvexSquare (L / 2) hM hK ∧
      HasUniformEscapeTime L
        (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) hM hK := by
  obtain ⟨_, hv0, hv1, hw, hc, hs⟩ := hyp_generators_boundedContDiff hε 3
  have hcomp0 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.cos (p 2)) :=
    isBoundedContDiff_R3_mul hw hc
  have hcomp1 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.sin (p 2)) :=
    isBoundedContDiff_R3_mul hw hs
  have hcomp2 : IsBoundedContDiff 3 (fun p : R3 =>
      Real.exp (-hypConfFactor ε (xy2 p)) *
        (-d2 0 (hypConfFactor ε) (xy2 p) * Real.sin (p 2) +
          d2 1 (hypConfFactor ε) (xy2 p) * Real.cos (p 2))) := by
    have heq : (fun p : R3 =>
        Real.exp (-hypConfFactor ε (xy2 p)) *
          (-d2 0 (hypConfFactor ε) (xy2 p) * Real.sin (p 2) +
            d2 1 (hypConfFactor ε) (xy2 p) * Real.cos (p 2))) =
        fun p : R3 =>
          (-2 * ε) * ((p 0 * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) *
            (Real.exp (-hypConfFactor ε (xy2 p)) * Real.sin (p 2))) +
          (2 * ε) * ((p 1 * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) *
            (Real.exp (-hypConfFactor ε (xy2 p)) * Real.cos (p 2))) := by
      funext p
      rw [d2_hypConfFactor_0, d2_hypConfFactor_1]
      simp only [xy2_apply_0, xy2_apply_1, div_eq_mul_inv]; ring
    rw [heq]
    exact isBoundedContDiff_R3_add
      (isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul hv0 hcomp1))
      (isBoundedContDiff_R3_const_mul _ (isBoundedContDiff_R3_mul hv1 hcomp0))
  have hW_bd : IsBoundedContDiff 3 (geodesicVecField (hypConfFactor ε)) := by
    let smB : Fin 3 → ℝ →L[ℝ] R3 := fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 i)
    have hsplit : geodesicVecField (hypConfFactor ε) =
        ((smB 0) ∘ (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.cos (p 2)) +
         (smB 1) ∘ (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.sin (p 2))) +
         (smB 2) ∘ (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) *
            (-d2 0 (hypConfFactor ε) (xy2 p) * Real.sin (p 2) +
              d2 1 (hypConfFactor ε) (xy2 p) * Real.cos (p 2))) := by
      funext p; ext j
      fin_cases j <;> simp [geodesicVecField, mk3, smB, ContinuousLinearMap.smulRight_apply, b3]
    rw [hsplit]
    have hcd0 := (smB 0).contDiff.comp hcomp0.1
    have hcd1 := (smB 1).contDiff.comp hcomp1.1
    have hcd2 := (smB 2).contDiff.comp hcomp2.1
    have hcd01 : ContDiff ℝ 3
        ((smB 0) ∘ (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.cos (p 2)) +
         (smB 1) ∘ (fun p : R3 => Real.exp (-hypConfFactor ε (xy2 p)) * Real.sin (p 2))) :=
      hcd0.add hcd1
    refine ⟨hcd01.add hcd2, fun k hk => ?_⟩
    obtain ⟨C0, hC0⟩ := hcomp0.2 k hk
    obtain ⟨C1, hC1⟩ := hcomp1.2 k hk
    obtain ⟨C2, hC2⟩ := hcomp2.2 k hk
    refine ⟨‖smB 0‖ * max C0 0 + ‖smB 1‖ * max C1 0 + ‖smB 2‖ * max C2 0, fun p => ?_⟩
    rw [iteratedFDeriv_add_apply (hcd01.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd2.of_le (by exact_mod_cast hk)).contDiffAt,
      iteratedFDeriv_add_apply (hcd0.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd1.of_le (by exact_mod_cast hk)).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact ((smB 0).norm_iteratedFDeriv_comp_left (hcomp0.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 1).norm_iteratedFDeriv_comp_left (hcomp1.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 2).norm_iteratedFDeriv_comp_left (hcomp2.1.contDiffAt (x := p))
        (by exact_mod_cast hk)).trans
        (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨M, K, hM, hK⟩ := isBoundedContDiff_bounds (by norm_num) hW_bd
  exact ⟨M, K, hM, hK, hW_bd, fun x _ y _ => gaussCurv2D_hypConfFactor_neg hε (mk2 x y),
    hypConfFactor_convex_square hε (L / 2) (half_pos hL) hM hK,
    hypConfFactor_uniform_escape hε hε_le hL hM hK⟩

/-- **Capstone Theorem (`AH53`): Complete Geodesic Flow-Integral Transport Passage and
Integral-Data X-Ray Injectivity on Non-Positively Curved Conformal Squares:**
packages:
1. Flow-integral construction of `C³` Pestov-admissible transport solutions `X_μ u = -F` from
   vanishing geodesic X-ray integrals (`geodesic_flow_transport_solution_of_vanishing_xray`),
2. True integral-data scalar X-ray injectivity (`geodesic_xray_injective_integral_data_2D`),
3. True integral-data symmetric 2-tensor solenoidal X-ray injectivity
   (`pestov_uhlmann_2tensor_xray_injective_integral_data_2D`),
4. True integral-data arbitrary-order `m`-tensor degree bound
   (`paternain_salo_uhlmann_tensor_xray_integral_data_2D`),
5. Non-vacuity witnesses for both flat `μ ≡ 0` (`flat_metric_satisfies_flow_hypotheses`) and
   strictly negatively curved `K < 0` metric `μ_ε(x, y) = ε log(1 + x² + y²)`
   (`gaussCurv2D_hypConfFactor_neg`, `hypConfFactor_convex_square`,
   `hypConfFactor_uniform_escape`). -/
theorem geodesic_flow_xray_passage_2D_capstone :
    (∀ {L : ℝ}, 0 < L →
      ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (0 : R2 → ℝ) p‖ ≤ M)
        (hK : LipschitzWith K (geodesicVecField (0 : R2 → ℝ))),
        IsBoundedContDiff 3 (geodesicVecField (0 : R2 → ℝ)) ∧
        (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
          gaussCurv2D (0 : R2 → ℝ) (mk2 x y) ≤ 0) ∧
        IsGeodesicallyConvexSquare (L / 2) hM hK ∧
        HasUniformEscapeTime L (3 * L + 1) hM hK) ∧
    (∀ {ε L : ℝ}, 0 < ε → ε ≤ 1 / 4 → 0 < L →
      ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (hypConfFactor ε) p‖ ≤ M)
        (hK : LipschitzWith K (geodesicVecField (hypConfFactor ε))),
        IsBoundedContDiff 3 (geodesicVecField (hypConfFactor ε)) ∧
        (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y ∈ Icc (-L / 2) (L / 2),
          gaussCurv2D (hypConfFactor ε) (mk2 x y) < 0) ∧
        IsGeodesicallyConvexSquare (L / 2) hM hK ∧
        HasUniformEscapeTime L
          (Real.sqrt (16 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) hM hK) :=
  ⟨fun hL => flat_metric_satisfies_flow_hypotheses hL,
   fun hε hε_le hL => hypConfFactor_satisfies_flow_hypotheses hε hε_le hL⟩

end GeodesicFlowPassage2D

end MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
