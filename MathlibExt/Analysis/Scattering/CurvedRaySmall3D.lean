/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedRayAverage3D
public import MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ray transform of a metric perturbation is quadratically small (AH104, rung 2b)

Let `g = g₀ + f` with `g₀ = e^{2μ}δ` and `f` supported in a compact `K ⊆ Ω`. Suppose the geodesics
of `g₀` are not longer in `g₀` than in `g`, and `Vol(g) ≤ Vol(g₀)`. Then `I f ≥ 0`, and

  `∫_Ω ∫_{S²} (|I f|² + |∇_s I f|²) ≤ C M ∫_Ω e^{-μ} |f|²`,

where `M` bounds `f` and its derivatives of order at most two. With the gauge estimate of rung 2a
this gives `∫_Ω e^{-μ} |f|² ≤ C M³` for `f` in semigeodesic gauge.

## Main results
* `rayTensor_nonneg_of_length`: the first-order term of the length is nonnegative.
* `integral_trace_le_of_volume`: the volume inequality bounds the trace.
* `exists_fderiv_ray_sq_le`: `|∇_s I f|² ≤ C M · I f` when `I f ≥ 0`.
* `exists_ray_energy_bound`, `exists_gauge_cubic_bound`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedRaySmall3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor homExt dirMap)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift sphMeas curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd exists_gauge_stability)
open MathlibExt.Analysis.Scattering.CurvedRayAverage3D

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ### The volume inequality -/

/-- `√(1 + u) ≥ 1 + u/2 − u²/2` for every real `u` (with `√` of a negative number `0`). -/
lemma one_add_half_sub_le_sqrt (u : ℝ) : 1 + u / 2 - u ^ 2 / 2 ≤ √(1 + u) := by
  rcases le_or_gt 0 (1 + u) with h | h
  · have hs := Real.sq_sqrt h
    have h0 := Real.sqrt_nonneg (1 + u)
    set s := √(1 + u)
    have hu : u = s ^ 2 - 1 := by linarith
    rw [hu]
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (by positivity : 0 ≤ s ^ 2 + 2 * s)]
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    nlinarith

/-- First-order lower bound for the volume density of `I + A`, `|Aᵢⱼ| ≤ 1`. -/
lemma sqrt_det_ge (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    1 + (∑ i, A i i) / 2 - 66 * ∑ i, ∑ j, A i j ^ 2 ≤
      √(Matrix.det (Matrix.of fun i j => (if i = j then 1 else 0) + A i j)) := by
  set S := ∑ i, ∑ j, A i j ^ 2 with hS
  set u := Matrix.det (Matrix.of fun i j => (if i = j then 1 else 0) + A i j) - 1 with hu
  set τ := ∑ i, A i i with hτ
  set q := u - τ with hq
  have hS' : S = A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) +
      (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) := by simp only [hS, Fin.sum_univ_three]
  have hτ' : τ = A 0 0 + A 1 1 + A 2 2 := by simp only [hτ, Fin.sum_univ_three]
  have hq' : q = (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
      (A 0 0 * (A 1 1 * A 2 2) - A 0 0 * (A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2) +
        A 0 1 * (A 1 2 * A 2 0) + A 0 2 * (A 1 0 * A 2 1) - A 0 2 * (A 1 1 * A 2 0)) := by
    rw [hq, hu, hτ', Matrix.det_fin_three]
    simp; ring
  have two : ∀ i j k l, |A i j * A k l| ≤ (A i j ^ 2 + A k l ^ 2) / 2 := fun i j k l => by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (A i j + A k l), sq_nonneg (A i j - A k l)]
  have three : ∀ a b i j k l, |A a b * (A i j * A k l)| ≤ (A i j ^ 2 + A k l ^ 2) / 2 :=
    fun a b i j k l => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hA a b)).trans (two i j k l)
  have ent : ∀ i j, A i j ^ 2 ≤ 1 := fun i j => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hA i j)
  have hqS : |q| ≤ 5 * S := by
    rw [hq', hS', abs_le]
    have a1 := abs_le.1 (two 0 0 1 1); have a2 := abs_le.1 (two 0 1 1 0)
    have a3 := abs_le.1 (two 0 0 2 2); have a4 := abs_le.1 (two 0 2 2 0)
    have a5 := abs_le.1 (two 1 1 2 2); have a6 := abs_le.1 (two 1 2 2 1)
    have b1 := abs_le.1 (three 0 0 1 1 2 2); have b2 := abs_le.1 (three 0 0 1 2 2 1)
    have b3 := abs_le.1 (three 0 1 1 0 2 2); have b4 := abs_le.1 (three 0 1 1 2 2 0)
    have b5 := abs_le.1 (three 0 2 1 0 2 1); have b6 := abs_le.1 (three 0 2 1 1 2 0)
    have p := fun i j => sq_nonneg (A i j)
    constructor <;>
      linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, b1.1, b1.2,
        b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, p 0 0, p 0 1, p 0 2, p 1 0,
        p 1 1, p 1 2, p 2 0, p 2 1, p 2 2]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq12 : |q| ≤ 12 := by
    have two' : ∀ i j k l, |A i j * A k l| ≤ 1 := fun i j k l =>
      (two i j k l).trans (by linarith [ent i j, ent k l])
    have three' : ∀ a b i j k l, |A a b * (A i j * A k l)| ≤ 1 := fun a b i j k l =>
      (three a b i j k l).trans (by linarith [ent i j, ent k l])
    rw [hq', abs_le]
    have a1 := abs_le.1 (two' 0 0 1 1); have a2 := abs_le.1 (two' 0 1 1 0)
    have a3 := abs_le.1 (two' 0 0 2 2); have a4 := abs_le.1 (two' 0 2 2 0)
    have a5 := abs_le.1 (two' 1 1 2 2); have a6 := abs_le.1 (two' 1 2 2 1)
    have b1 := abs_le.1 (three' 0 0 1 1 2 2); have b2 := abs_le.1 (three' 0 0 1 2 2 1)
    have b3 := abs_le.1 (three' 0 1 1 0 2 2); have b4 := abs_le.1 (three' 0 1 1 2 2 0)
    have b5 := abs_le.1 (three' 0 2 1 0 2 1); have b6 := abs_le.1 (three' 0 2 1 1 2 0)
    constructor <;>
      linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, b1.1, b1.2,
        b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]
  have hq2 : q ^ 2 ≤ 60 * S := by
    rw [← sq_abs, sq]
    calc |q| * |q| ≤ 12 * (5 * S) := mul_le_mul hq12 hqS (abs_nonneg _) (by norm_num)
      _ = 60 * S := by ring
  have hτ2 : τ ^ 2 ≤ 3 * S := by
    rw [hτ', hS']
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 0 - A 2 2), sq_nonneg (A 1 1 - A 2 2),
      sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 1 0), sq_nonneg (A 1 2),
      sq_nonneg (A 2 0), sq_nonneg (A 2 1)]
  have h1 := one_add_half_sub_le_sqrt u
  have h2 : 1 + u = Matrix.det (Matrix.of fun i j => (if i = j then 1 else 0) + A i j) := by
    rw [hu]; ring
  rw [h2] at h1
  refine le_trans ?_ h1
  have h3 : u = τ + q := by rw [hq]; ring
  rw [h3]
  nlinarith [sq_nonneg (τ - q), (abs_le.1 hqS).1]

/-- The volume density of `e^{2μ}δ + f`. -/
def volDensity (μ : E3 → ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  √(Matrix.det (Matrix.of fun i j => (if i = j then Real.exp (2 * μ x) else 0) + f i j x))

lemma volDensity_ge {μ : E3 → ℝ} {f : Fin 3 → Fin 3 → E3 → ℝ} {x : E3}
    (hf : ∀ i j, |f i j x| ≤ Real.exp (2 * μ x)) :
    Real.exp (3 * μ x) + Real.exp (μ x) * (∑ i, f i i x) / 2 -
      66 * (Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2) ≤ volDensity μ f x := by
  set a := Real.exp (μ x) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have e2 : Real.exp (2 * μ x) = a ^ 2 := by rw [ha, ← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp (3 * μ x) = a ^ 3 := by rw [ha, ← Real.exp_nat_mul]; norm_num
  have e1 : Real.exp (-μ x) = a⁻¹ := by rw [ha, Real.exp_neg]
  have h := sqrt_det_ge (fun i j => (a ^ 2)⁻¹ * f i j x) fun i j => by
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity), ← e2]
    exact hf i j
  have hd : Matrix.det (Matrix.of fun i j => (if i = j then Real.exp (2 * μ x) else 0) +
      f i j x) = (a ^ 3) ^ 2 * Matrix.det (Matrix.of fun i j : Fin 3 =>
        (if i = j then 1 else 0) + (a ^ 2)⁻¹ * f i j x) := by
    rw [e2, Matrix.det_fin_three, Matrix.det_fin_three]
    simp; field_simp
  rw [volDensity, hd, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), e1, e3]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  simp only [Fin.sum_univ_three]
  field_simp

/-- **The volume inequality bounds the trace**, up to a quadratic term. -/
theorem integral_trace_le_of_volume {μ : E3 → ℝ} (hμ : Continuous μ) {Ω : Set E3}
    (hΩ : MeasurableSet Ω) {R : ℝ} (hΩR : Ω ⊆ closedBall 0 R) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) (hfs : ∀ i j, ∀ x ∈ Ω, |f i j x| ≤ Real.exp (2 * μ x))
    (hV : ∫ x in Ω, volDensity μ f x ≤ ∫ x in Ω, Real.exp (3 * μ x)) :
    ∫ x in Ω, Real.exp (μ x) * ∑ i, f i i x ≤
      132 * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by
  have hio : ∀ {G : E3 → ℝ}, Continuous G → IntegrableOn G Ω := fun hG =>
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR
  have c1 : Continuous fun x => Real.exp (3 * μ x) := by fun_prop
  have c2 : Continuous fun x => Real.exp (μ x) * ∑ i, f i i x := by fun_prop
  have c3 : Continuous fun x => Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by fun_prop
  have c4 : Continuous (volDensity μ f) := by
    unfold volDensity
    refine Real.continuous_sqrt.comp (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    simp only [Matrix.of_apply]
    split_ifs <;> fun_prop
  have h12 : IntegrableOn (fun x => Real.exp (3 * μ x) + Real.exp (μ x) * (∑ i, f i i x) / 2) Ω :=
    (hio c1).add (hio (c2.div_const 2))
  have h123 : IntegrableOn (fun x => Real.exp (3 * μ x) + Real.exp (μ x) * (∑ i, f i i x) / 2 -
      66 * (Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2)) Ω := h12.sub ((hio c3).const_mul 66)
  have h := setIntegral_mono_on h123 (hio c4) hΩ fun x hx =>
      volDensity_ge (μ := μ) (f := f) fun i j => hfs i j x hx
  rw [integral_sub h12 ((hio c3).const_mul 66), integral_add (hio c1) (hio (c2.div_const 2)),
    integral_div, integral_const_mul] at h
  linarith

/-! ### The length inequality -/

section Length

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The length in `g₀ + f`, over the time window `[-T, T]`, of the unit-speed `g₀`-geodesic through
`x` in the direction `s`. -/
def perturbedLength (T : ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (x s : E3) : ℝ :=
  ∫ t in (-T)..T, √(1 + ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 *
    (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 i *
    (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 j)

/-- If the `g₀`-geodesic is not shorter in `g₀ + f` than in `g₀`, and the window contains the
times at which it meets the support of `f`, then `I f ≥ 0`. -/
theorem rayTensor_nonneg_of_length {T : ℝ} (hT : 0 ≤ T) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j)) {x s : E3} (hs : ‖s‖ = 1)
    (hout : ∀ t, T ≤ |t| → ∀ i j,
      f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 = 0)
    (hpos : ∀ t, 0 ≤ 1 + ∑ i, ∑ j,
      f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 *
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 i *
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 j)
    (hL : 2 * T ≤ perturbedLength hμ hR T f x s) : 0 ≤ rayTensor hμ hR f x s := by
  set γ := fun t => conformalGeodesicFlow hμ hR t (sphereLift μ (x, s)) with hγ
  set u : ℝ → ℝ := fun t => ∑ i, ∑ j, f i j (γ t).1 * (γ t).2 i * (γ t).2 j with hu
  have hγc : Continuous γ := (conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hγ1 : Continuous fun t => (γ t).1 := continuous_fst.comp hγc
  have hγ2 : ∀ i, Continuous fun t => (γ t).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hγc)
  have huc : Continuous u := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((hf i j).comp hγ1).mul (hγ2 i)).mul (hγ2 j)
  have h1 : rayTensor hμ hR f x s = ∫ t in (-T)..T, u t := by
    have e : rayTensor hμ hR f x s = ∫ t, u t := by
      simp only [rayTensor, hs, inv_one, one_smul]; rfl
    rw [e, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have : T ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    simp only [hu]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hout t this i j]; ring
  have h2 : perturbedLength hμ hR T f x s ≤ ∫ t in (-T)..T, (1 + u t / 2) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_sqrt.comp (continuous_const.add huc)).intervalIntegrable _ _)
      ((continuous_const.add (huc.div_const 2)).intervalIntegrable _ _) fun t _ => ?_
    have h3 : (0 : ℝ) ≤ 1 + u t := hpos t
    change √(1 + u t) ≤ _
    exact Real.sqrt_one_add_le (by linarith)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((huc.div_const 2).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul, mul_one, ← h1] at h2
  linarith

end Length

/-! ### The derivative of a nonnegative ray transform -/

/-- Uniform second-order Taylor bound for `a · φ ∘ X` on a compact convex set, linear in the size
of `φ`. -/
theorem exists_comp_taylor {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}
    (hS : IsCompact S) (hSc : Convex ℝ S) {X : Z → E3} (hX : ContDiff ℝ 2 X) {a : Z → ℝ}
    (ha : ContDiff ℝ 2 a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : E3 → ℝ, ContDiff ℝ 2 φ → ∀ M : ℝ, 0 ≤ M →
      (∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) → ∀ z ∈ S,
        |a z * φ (X z)| ≤ C * M ∧ ‖fderiv ℝ (fun y => a y * φ (X y)) z‖ ≤ C * M ∧
          ∀ y ∈ S, |a y * φ (X y) - a z * φ (X z) - fderiv ℝ (fun y => a y * φ (X y)) z (y - z)| ≤
            C * M * ‖y - z‖ ^ 2 := by
  have bd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Z → F}, ContDiff ℝ 2 g →
      ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, m ≤ 2 → ∀ z ∈ S, ‖iteratedFDeriv ℝ m g z‖ ≤ D := by
    intro F _ _ g hg
    have h : ∀ m : ℕ, m ≤ 2 → ∃ D, ∀ z ∈ S, ‖iteratedFDeriv ℝ m g z‖ ≤ D := fun m hm =>
      hS.exists_bound_of_continuousOn
        (hg.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousOn
    obtain ⟨D0, h0⟩ := h 0 (by norm_num)
    obtain ⟨D1, h1⟩ := h 1 (by norm_num)
    obtain ⟨D2, h2⟩ := h 2 le_rfl
    refine ⟨max 1 (max D0 (max D1 D2)), le_max_left _ _, fun m hm z hz => ?_⟩
    interval_cases m
    · exact (h0 z hz).trans (by simp)
    · exact (h1 z hz).trans (by simp)
    · exact (h2 z hz).trans (by simp)
  obtain ⟨D, hD1, hD⟩ := bd hX
  obtain ⟨A, hA1, hA⟩ := bd ha
  have hD0 : 0 ≤ D := by linarith
  have hA0 : 0 ≤ A := by linarith
  refine ⟨4 * A * (2 * D ^ 2), by positivity, fun φ hφ M hM hφM => ?_⟩
  set G : Z → ℝ := fun y => a y * φ (X y) with hG
  have hφX : ContDiff ℝ 2 fun y => φ (X y) := hφ.comp hX
  have hGc : ContDiff ℝ 2 G := ha.mul hφX
  have hcomp : ∀ m : ℕ, m ≤ 2 → ∀ z ∈ S, ‖iteratedFDeriv ℝ m (fun y => φ (X y)) z‖ ≤
      2 * D ^ 2 * M := fun m hm z hz => by
    have h := norm_iteratedFDeriv_comp_le hφ hX (by exact_mod_cast hm) z (C := M) (D := D)
      (fun i hi => hφM i (hi.trans hm) _) (fun i hi hi' =>
        (hD i (hi'.trans hm) z hz).trans (le_self_pow₀ hD1 (by omega)))
    refine h.trans ?_
    have h1 : (m.factorial : ℝ) ≤ 2 := by
      interval_cases m <;> norm_num [Nat.factorial]
    have h2 : D ^ m ≤ D ^ 2 := pow_le_pow_right₀ hD1 hm
    calc (m.factorial : ℝ) * M * D ^ m ≤ 2 * M * D ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hM) h2 (by positivity) (by positivity)
      _ = 2 * D ^ 2 * M := by ring
  have hGm : ∀ m : ℕ, m ≤ 2 → ∀ z ∈ S, ‖iteratedFDeriv ℝ m G z‖ ≤ 4 * A * (2 * D ^ 2) * M :=
    fun m hm z hz => by
      refine (norm_iteratedFDeriv_mul_le ha hφX z (by exact_mod_cast hm)).trans ?_
      have h1 : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i a z‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun y => φ (X y)) z‖ ≤
            (m.choose i : ℝ) * (A * (2 * D ^ 2 * M)) := fun i hi => by
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i (hi'.trans hm) z hz)
          (hcomp _ ((Nat.sub_le _ _).trans hm) z hz) (norm_nonneg _) hA0) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      have h2 : ((2 ^ m : ℕ) : ℝ) ≤ 4 := by interval_cases m <;> norm_num
      calc _ ≤ 4 * (A * (2 * D ^ 2 * M)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
  set Q := 4 * A * (2 * D ^ 2) * M with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  have hG' : Differentiable ℝ (fderiv ℝ G) :=
    (hGc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 : ∀ w ∈ S, ‖fderiv ℝ (fderiv ℝ G) w‖ ≤ Q := fun w hw => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hGm 2 le_rfl w hw
  intro z hz
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have := hGm 0 (by norm_num) z hz
    rwa [norm_iteratedFDeriv_zero] at this
  · have := hGm 1 (by norm_num) z hz
    rwa [norm_iteratedFDeriv_one] at this
  · have hseg : segment ℝ z y ⊆ S := hSc.segment_subset hz hy
    have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := G)
      (φ := fderiv ℝ G z) (C := Q * ‖y - z‖) (s := segment ℝ z y) (fun w _ => hGd w)
      (fun w hw => by
        refine (hSc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun v _ => hG' v) h2 hz
          (hseg hw)).trans (mul_le_mul_of_nonneg_left ?_ hQ0)
        obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ z y ▸ hw :)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ.2)
      (convex_segment z y) (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    rw [mul_assoc, ← sq] at h3
    exact h3

section Derivative

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- A smooth function that is `0` for `r ≤ 1/4` and `1` for `r ≥ 1/2`. -/
def radOne (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 1)

/-- `(x, ξ) ↦ (x, ξ/|ξ|)`, made smooth near `ξ = 0`. -/
def normMap (q : P3) : P3 := (q.1, WithLp.toLp 2 fun i => homExt radOne (fun p => p.2 i) q)

lemma normMap_eq {q : P3} (hq : 1 / 2 ≤ ‖q.2‖) : normMap q = (q.1, ‖q.2‖⁻¹ • q.2) := by
  have h : radOne ‖q.2‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine Prod.ext rfl ?_
  ext i; simp [normMap, homExt, dirMap, h]

lemma contDiff_normMap : ContDiff ℝ 2 normMap := by
  refine contDiff_fst.prodMk (contDiff_euclidean.2 fun i => ?_)
  have h := CurvedPestovStability3D.contDiff_homExt (n := 2) (ψ := radOne) (a := 1 / 4)
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    (by norm_num) (fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith))
    (g := fun p => p.2 i) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)
  exact_mod_cast h

/-- The trajectory as a smooth function of the base point, the direction and the time. -/
def traj (z : P3 × ℝ) : P3 := conformalGeodesicFlow hμ hR z.2 (sphereLift μ (normMap z.1))

lemma contDiff_traj : ContDiff ℝ 2 (traj hμ hR) := by
  have h1 : ContDiff ℝ 2 (sphereLift μ) := by
    have := CurvedPestovFlowSolution3D.contDiff_sphereLift (μ := μ) (n := 2)
      (hμ.of_le (WithTop.coe_le_coe.2 le_top))
    exact_mod_cast this
  have h2 := conformalGeodesicFlow_contDiff hμ hR 2
  have h3 : ContDiff ℝ 2 (fun p : P3 × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) := by
    exact_mod_cast h2
  exact h3.comp (((h1.comp contDiff_normMap).comp contDiff_fst).prodMk contDiff_snd)

/-- **A nonnegative ray transform controls its own derivative in the direction.** One constant `C`
for all tensors supported in `K`; `M` bounds `f` and its derivatives of order at most two. -/
theorem exists_fderiv_ray_sq_le {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {K : Set E3} (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 2 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor hμ hR f x s) →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C * M ∧
        ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 ≤ C * M * rayTensor hμ hR f x s := by
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  set S : Set (P3 × ℝ) := (closedBall (0 : E3) R ×ˢ closedBall (0 : E3) 2) ×ˢ Icc (-T) T with hSdef
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    isCompact_Icc
  have hSc : Convex ℝ S := ((convex_closedBall _ _).prod (convex_closedBall _ _)).prod
    (convex_Icc _ _)
  have hTr := contDiff_traj hμ hR
  have hX : ContDiff ℝ 2 fun z => (traj hμ hR z).1 := contDiff_fst.comp hTr
  have hV : ∀ i, ContDiff ℝ 2 fun z => (traj hμ hR z).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.comp hTr)
  set a : Fin 3 → Fin 3 → P3 × ℝ → ℝ := fun i j z => (traj hμ hR z).2 i * (traj hμ hR z).2 j
    with ha
  have haC : ∀ i j, ContDiff ℝ 2 (a i j) := fun i j => (hV i).mul (hV j)
  choose c hc0 hc using fun i j => exists_comp_taylor hS hSc hX (haC i j)
  set c' := ∑ i, ∑ j, c i j with hc'
  have hc'0 : 0 ≤ c' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc0 i j
  refine ⟨4 * ((2 * T + 1) * c'), by positivity, fun f hf hfK M hM hfM hI x hx s hs => ?_⟩
  set g : Fin 3 → Fin 3 → P3 × ℝ → ℝ := fun i j z => a i j z * f i j (traj hμ hR z).1 with hg
  have hgC : ∀ i j, ContDiff ℝ 2 (g i j) := fun i j => (haC i j).mul ((hf i j).comp hX)
  set G : P3 × ℝ → ℝ := fun z => ∑ i, ∑ j, g i j z with hG
  set G' : P3 × ℝ → (P3 × ℝ →L[ℝ] ℝ) := fun z => ∑ i, ∑ j, fderiv ℝ (g i j) z with hG'
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hgC i j).continuous
  have hG'c : Continuous G' := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hgC i j).continuous_fderiv (by norm_num)
  have sum2 : ∀ (u : Fin 3 → Fin 3 → ℝ), (∀ i j, u i j ≤ c i j * M) →
      ∑ i, ∑ j, u i j ≤ c' * M := fun u hu => by
    rw [hc', Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hu i j
  have b0 : ∀ z ∈ S, |G z| ≤ c' * M := fun z hz =>
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans
      (sum2 _ fun i j => (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).1)
  have b1 : ∀ z ∈ S, ‖G' z‖ ≤ c' * M := fun z hz =>
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)).trans
      (sum2 _ fun i j => (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).2.1)
  have b2 : ∀ z ∈ S, ∀ y ∈ S, |G y - G z - G' z (y - z)| ≤ c' * M * ‖y - z‖ ^ 2 := by
    intro z hz y hy
    have e : G y - G z - G' z (y - z) =
        ∑ i, ∑ j, (g i j y - g i j z - fderiv ℝ (g i j) z (y - z)) := by
      simp only [hG, hG', _root_.sum_apply, Finset.sum_sub_distrib]
    rw [e]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          (hc i j (f i j) (hf i j) M hM (hfM i j) z hz).2.2 y hy).trans ?_)
    simp only [← Finset.sum_mul]
    exact le_rfl
  -- the ray transform as an integral over the window
  have hray : ∀ ξ : E3, 1 / 2 ≤ ‖ξ‖ → rayTensor hμ hR f x ξ = ∫ t in (-T)..T, G ((x, ξ), t) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξ; norm_num at hξ
    have h1 : ∀ t, G ((x, ξ), t) = CurvedTensorTomographyWiring3D.tensorDatum μ cut f
        (conformalGeodesicFlow hμ hR t (sphereLift μ (x, ‖ξ‖⁻¹ • ξ))) := fun t => by
      have hE : conformalEnergy μ (sphereLift μ (x, ‖ξ‖⁻¹ • ξ)) = 1 := by
        rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
        simp only [norm_smul, norm_inv, norm_norm]
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ0), one_pow]
      rw [CurvedTensorTomographyWiring3D.tensorDatum, conformalGeodesicFlow_energy, hE, cut_one,
        one_mul]
      simp only [hG, hg, ha, traj, normMap_eq (q := (x, ξ)) hξ]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : rayTensor hμ hR f x ξ = ∫ t, G ((x, ξ), t) := by
      simp only [rayTensor, hG, hg, ha, traj, normMap_eq (q := (x, ξ)) hξ]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [h1]
    refine eq_zero_of_le_abs hμ hR hh hfol hΩ hU
      (fun p hp => (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).1)
      (fun p hp => hKΩ (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).2)
      (subset_closure hx) ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  have hnn : ∀ ξ : E3, 1 / 2 ≤ ‖ξ‖ → 0 ≤ rayTensor hμ hR f x ξ := fun ξ hξ => by
    have hξ0 : ‖ξ‖ ≠ 0 := by linarith
    have h1 : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξ0]
    have h2 := hI x hx _ h1
    simp only [rayTensor, h1, inv_one, one_smul] at h2
    exact h2
  have hxR : x ∈ closedBall (0 : E3) R := hΩR hx
  have hmem : ∀ ξ : E3, ‖ξ‖ ≤ 2 → ∀ t ∈ Icc (-T) T, ((x, ξ), t) ∈ S := fun ξ hξ t ht =>
    ⟨⟨hxR, by simpa using hξ⟩, ht⟩
  -- the derivative
  let ι : E3 →L[ℝ] P3 × ℝ := (ContinuousLinearMap.inl ℝ P3 ℝ).comp (ContinuousLinearMap.inr ℝ E3 E3)
  have hι : ∀ v, ι v = ((0, v), 0) := fun v => rfl
  have hιn : ∀ v, ‖ι v‖ = ‖v‖ := fun v => by simp [hι, Prod.norm_def]
  have hLc : Continuous fun t : ℝ => (G' ((x, s), t)).comp ι :=
    (hG'c.comp (by fun_prop : Continuous fun t : ℝ => ((x, s), t))).clm_comp continuous_const
  set L : E3 →L[ℝ] ℝ := ∫ t in (-T)..T, (G' ((x, s), t)).comp ι with hL
  set b := c' * M with hb
  have hb0 : 0 ≤ b := by positivity
  have hLn : ‖L‖ ≤ 2 * T * b := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := b)
      (f := fun t => (G' ((x, s), t)).comp ι) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        refine ContinuousLinearMap.opNorm_le_bound _ hb0 fun v => ?_
        rw [ContinuousLinearMap.comp_apply, ← hιn v]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (b1 _ (hmem s (by linarith) t ⟨ht.1.le, ht.2⟩)) (norm_nonneg _))
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)] at this
    linarith
  set B := (2 * T + 1) * b with hB
  have hB0 : 0 ≤ B := by positivity
  have taylor : ∀ v : E3, ‖v‖ ≤ 1 / 2 →
      |rayTensor hμ hR f x (s + v) - rayTensor hμ hR f x s - L v| ≤ B * ‖v‖ ^ 2 := by
    intro v hv
    have n1 : 1 / 2 ≤ ‖s + v‖ := by
      have := norm_sub_norm_le s (-v); rw [norm_neg, sub_neg_eq_add] at this; linarith
    have n2 : ‖s + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have i1 : ∀ ξ : E3, IntervalIntegrable (fun t => G ((x, ξ), t)) volume (-T) T := fun ξ =>
      (hGc.comp (by fun_prop : Continuous fun t : ℝ => ((x, ξ), t))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (G' ((x, s), t)).comp ι) volume (-T) T :=
      hLc.intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => (G' ((x, s), t)).comp ι v) volume (-T) T :=
      (hLc.clm_apply continuous_const).intervalIntegrable _ _
    rw [hray _ n1, hray s (by linarith), hL, ContinuousLinearMap.intervalIntegral_apply i2,
      ← intervalIntegral.integral_sub (i1 _) (i1 _),
      ← intervalIntegral.integral_sub ((i1 _).sub (i1 _)) i3]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
      (C := b * ‖v‖ ^ 2)
      (f := fun t => G ((x, s + v), t) - G ((x, s), t) - (G' ((x, s), t)).comp ι v) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have ht' : t ∈ Icc (-T) T := ⟨ht.1.le, ht.2⟩
        have h3 := b2 _ (hmem s (by linarith) t ht') _ (hmem (s + v) n2 t ht')
        have e : (((x, s + v), t) : P3 × ℝ) - ((x, s), t) = ι v := by simp [hι]
        rw [e, hιn] at h3
        exact h3
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * T)] at this
    refine this.trans ?_
    rw [hB]; nlinarith [mul_nonneg hb0 (sq_nonneg ‖v‖)]
  have hder : HasFDerivAt (rayTensor hμ hR f x) L s := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : E3 => ‖v‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [closedBall_mem_nhds (0 : E3) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact taylor v (by simpa using hv)
  have hs2 : 1 / 2 ≤ ‖s‖ := by linarith
  set J := rayTensor hμ hR f x s with hJ
  have hJ0 : 0 ≤ J := hnn s hs2
  have hJB : J ≤ B := by
    rw [hJ, hray s hs2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := b)
      (f := fun t => G ((x, s), t)) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        exact b0 _ (hmem s (by linarith) t ⟨ht.1.le, ht.2⟩)
    rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)] at this
    refine (le_abs_self _).trans (this.trans ?_)
    rw [hB]; nlinarith
  have hLB : ‖L‖ ≤ B := hLn.trans (by rw [hB]; nlinarith)
  have land : ∀ e : E3, ‖e‖ = 1 → (L e) ^ 2 ≤ 4 * B * J := by
    intro e he
    have hl : |L e| ≤ B := by
      have := L.le_opNorm e; rw [he, mul_one] at this; exact this.trans hLB
    rcases hB0.eq_or_lt with h0 | hBp
    · have : L e = 0 := abs_nonpos_iff.1 (by rw [h0]; exact hl)
      rw [this, ← h0]; simp
    set τ := -(L e) / (2 * B) with hτ
    have hτ1 : |τ| ≤ 1 / 2 := by
      rw [hτ, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * B), div_le_iff₀ (by positivity)]
      linarith
    have hv : ‖τ • e‖ = |τ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 := (abs_le.1 (taylor (τ • e) (by rw [hv]; exact hτ1))).2
    have h2 := hnn (s + τ • e) (by
      have := norm_sub_norm_le s (-(τ • e)); rw [norm_neg, sub_neg_eq_add, hv] at this; linarith)
    rw [hv, sq_abs, map_smul, smul_eq_mul] at h1
    have h3 : 0 ≤ J + τ * L e + B * τ ^ 2 := by linarith
    have h4 : J + τ * L e + B * τ ^ 2 = J - (L e) ^ 2 / (4 * B) := by
      rw [hτ]; field_simp; ring
    rw [h4, sub_nonneg, div_le_iff₀ (by positivity)] at h3
    linarith
  rw [hder.fderiv]
  have e1 : 4 * ((2 * T + 1) * c') * M = 4 * B := by rw [hB, hb]; ring
  rw [e1]
  refine ⟨by linarith, ?_⟩
  have hr0 : 0 ≤ 4 * B * J := by positivity
  have hop : ‖L‖ ≤ √(4 * B * J) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun e he => ?_
    rw [Real.norm_eq_abs]; exact Real.abs_le_sqrt (land e he)
  calc ‖L‖ ^ 2 ≤ √(4 * B * J) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = 4 * B * J := Real.sq_sqrt hr0

end Derivative

/-! ### The combined estimates -/

section Combined

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- Unit-speed geodesics starting in `Ω` are outside `K ⊆ Ω` once `|t| ≥ T`. -/
lemma exists_exit_time {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKΩ : K ⊆ Ω) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∀ t, T ≤ |t| →
      (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 ∉ K := by
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  refine ⟨T, hT0, fun x hx s hs t ht hK => ?_⟩
  have h0 := eq_zero_of_le_abs hμ hR hh hfol hΩ hU
    (F := (bandOver μ K).indicator fun _ => (1 : ℝ))
    (fun p hp => (mem_of_indicator_ne_zero hp).2)
    (fun p hp => hKΩ (mem_of_indicator_ne_zero hp).1)
    (p := sphereLift μ (x, s)) (subset_closure hx) ht
  have hb : conformalGeodesicFlow hμ hR t (sphereLift μ (x, s)) ∈ bandOver μ K := by
    refine ⟨hK, ?_⟩
    have hE : conformalEnergy μ (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))) = 1 := by
      rw [conformalGeodesicFlow_energy, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
      simp [hs]
    change _ ∈ band
    rw [hE]
    constructor <;> norm_num
  rw [indicator_of_mem hb] at h0
  exact one_ne_zero h0

/-- `|v|² = e^{-2μ}` along a unit-speed geodesic. -/
lemma norm_velocity_sq {x s : E3} (hs : ‖s‖ = 1) (t : ℝ) :
    Real.exp (2 * μ (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1) *
      ‖(conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2‖ ^ 2 = 1 := by
  have hE : conformalEnergy μ (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))) = 1 := by
    rw [conformalGeodesicFlow_energy, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
    simp [hs]
  simpa [conformalEnergy] using hE

/-- `f(v, v) ≥ -1` when `|v|² = 1/a` and `|fᵢⱼ| ≤ a/3`. -/
lemma neg_one_le_quad {A : Fin 3 → Fin 3 → ℝ} {v : E3} {a : ℝ} (ha : a * ‖v‖ ^ 2 = 1)
    (hA : ∀ i j, |A i j| ≤ a / 3) : 0 ≤ 1 + ∑ i, ∑ j, A i j * v i * v j := by
  have h1 : ∀ i j, -(a / 3 * ((v i ^ 2 + v j ^ 2) / 2)) ≤ A i j * v i * v j := fun i j => by
    have h2 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v i + v j), sq_nonneg (v i - v j)]
    have h3 : |A i j * v i * v j| ≤ a / 3 * ((v i ^ 2 + v j ^ 2) / 2) := by
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (hA i j) h2 (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    exact (abs_le.1 h3).1
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
  have h5 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have h6 : ∑ i : Fin 3, ∑ j : Fin 3, -(a / 3 * ((v i ^ 2 + v j ^ 2) / 2)) = -(a * ‖v‖ ^ 2) := by
    rw [h5]; simp only [Fin.sum_univ_three]; ring
  rw [h6, ha] at h4
  linarith

/-- The hypotheses comparing `g = e^{2μ}δ + f` with `g₀ = e^{2μ}δ`: `f` is small against `g₀`, no
`g₀`-geodesic is shorter in `g` than in `g₀`, and `g` has at most the volume of `g₀`. -/
structure Comparison (f : Fin 3 → Fin 3 → E3 → ℝ) (Ω : Set E3) : Prop where
  small : ∀ i j x, |f i j x| ≤ Real.exp (2 * μ x) / 3
  length : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∀ᶠ T in atTop, 2 * T ≤ perturbedLength hμ hR T f x s
  volume : ∫ x in Ω, volDensity μ f x ≤ ∫ x in Ω, Real.exp (3 * μ x)

/-- **The ray transform of `f = g − g₀` is quadratically small.** -/
theorem exists_ray_energy_bound {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 2 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      Comparison hμ hR f Ω →
        ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
          ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤
            C * M * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨T, hT0, hT⟩ := exists_exit_time hμ hR hh hfol hΩ hΩR hsc hKΩ
  obtain ⟨C₁, hC₁, h1⟩ := exists_ray_average_bound hμ hR hh hfol hΩ hΩR hsc hKc hKΩ
  obtain ⟨C₂, hC₂, h2⟩ := exists_fderiv_ray_sq_le hμ hR hh hfol hΩ hΩR hsc hKΩ
  refine ⟨2 * C₂ * (C₁ * 132), by positivity, fun f hf hfK M hM hfM hcmp => ?_⟩
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hzero : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∀ t, T ≤ |t| → ∀ i j,
      f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 = 0 :=
    fun x hx s hs t ht i j => by
      by_contra hne; exact hT x hx s hs t ht (hfK i j _ hne)
  have hnn : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor hμ hR f x s := by
    intro x hx s hs
    obtain ⟨T', hT', hle⟩ := ((hcmp.length x hx s hs).and (eventually_ge_atTop T)).exists
    exact rayTensor_nonneg_of_length hμ hR (hT0.trans hle) hfc hs
      (fun t ht => hzero x hx s hs t (hle.trans ht))
      (fun t => neg_one_le_quad (norm_velocity_sq hμ hR hs t) fun i j => hcmp.small i j _) hT'
  have hb := h2 f hf hfK M hM hfM hnn
  -- continuity of the ray transform on `Ω × S²`
  set H : P3 → ℝ := fun q => ∫ t in (-T)..T, ∑ i, ∑ j, f i j (traj hμ hR (q, t)).1 *
    (traj hμ hR (q, t)).2 i * (traj hμ hR (q, t)).2 j with hH
  have hTr := (contDiff_traj hμ hR).continuous
  have hHc : Continuous H := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hv : ∀ i, Continuous fun z => (traj hμ hR z).2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hTr)
    exact (((hfc i j).comp (continuous_fst.comp hTr)).mul (hv i)).mul (hv j)
  have hHe : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s = H (x, s) := by
    intro x hx s hs
    have e : rayTensor hμ hR f x s = ∫ t, ∑ i, ∑ j,
        f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).1 *
          (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 i *
          (conformalGeodesicFlow hμ hR t (sphereLift μ (x, s))).2 j := by
      simp only [rayTensor, hs, inv_one, one_smul]
    have e2 : normMap (x, s) = (x, s) := by
      rw [normMap_eq (by simp only [hs]; norm_num)]; simp [hs]
    simp only [hH, traj, e2]
    rw [e, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have ht' : T ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hzero x hx s hs t ht' i j]; ring
  have hsn : ∀ s : sphere (0 : E3) 1, ‖(s : E3)‖ = 1 := fun s => by simp
  have hinner : ∀ x ∈ Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤
        2 * C₂ * M * ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas := by
    intro x hx
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun s => by positivity) ?_
      (ae_of_all _ fun s => ?_)
    · have : (fun s : sphere (0 : E3) 1 => 2 * C₂ * M * rayTensor hμ hR f x (s : E3)) =
          fun s : sphere (0 : E3) 1 => 2 * C₂ * M * H (x, (s : E3)) := by
        funext s; rw [hHe x hx s (hsn s)]
      rw [this]
      exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    · have h3 := hb x hx s (hsn s)
      have h4 := hnn x hx s (hsn s)
      change rayTensor hμ hR f x (s : E3) ^ 2 + _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_right h3.1 h4, h3.2]
  have hout : IntegrableOn
      (fun x => 2 * C₂ * M * ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas) Ω := by
    have hc : Continuous fun x : E3 => 2 * C₂ * M *
        ∫ s : sphere (0 : E3) 1, H (x, (s : E3)) ∂sphMeas := by
      refine continuous_const.mul ?_
      have := continuous_parametric_integral_of_continuous (μ := sphMeas) (s := univ)
        (f := fun (x : E3) (s : sphere (0 : E3) 1) => H (x, (s : E3)))
        (hHc.comp (by fun_prop)) isCompact_univ
      simpa using this
    refine ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      hΩR).congr_fun (fun x hx => ?_) hΩo.measurableSet
    simp only
    congr 1
    exact integral_congr_ae (ae_of_all _ fun s => (hHe x hx s (hsn s)).symm)
  have hstep : ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas ≤
        ∫ x in Ω, 2 * C₂ * M * ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun s => by positivity)
      hout ?_
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    exact hinner x hx
  rw [integral_const_mul] at hstep
  have hvol := integral_trace_le_of_volume hμ.continuous hΩo.measurableSet hΩR hfc
    (fun i j x _ => (hcmp.small i j x).trans (by linarith [Real.exp_pos (2 * μ x)])) hcmp.volume
  have havg := h1 f hfc hfK hnn
  calc _ ≤ 2 * C₂ * M * ∫ x in Ω, ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas := hstep
    _ ≤ 2 * C₂ * M * (C₁ * (132 * ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2)) :=
        mul_le_mul_of_nonneg_left (havg.trans (mul_le_mul_of_nonneg_left hvol hC₁)) (by positivity)
    _ = _ := by ring

lemma abs_pd_le {F : E3 → ℝ} {M : ℝ} {x : E3} (h : ‖iteratedFDeriv ℝ 1 F x‖ ≤ M) (a : Fin 3) :
    |pd a F x| ≤ M := by
  rw [norm_iteratedFDeriv_one] at h
  refine ((fderiv ℝ F x).le_opNorm _).trans ?_
  simpa using h

lemma abs_pd_pd_le {F : E3 → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} {x : E3}
    (h : ‖iteratedFDeriv ℝ 2 F x‖ ≤ M) (a b : Fin 3) : |pd a (pd b F) x| ≤ M := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have e : pd a (pd b F) x = fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h' : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M := by
    rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [e, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1)).le_opNorm _).trans ?_
  have h3 := (fderiv ℝ (fderiv ℝ F) x).le_opNorm (EuclideanSpace.single a (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at h3 ⊢
  exact h3.trans h'

/-- **Cubic bound.** For `g = g₀ + f` in semigeodesic gauge, compared with `g₀` as in
`Comparison`, the squared weighted `L²` norm of `f` is at most `C M³`. -/
theorem exists_gauge_cubic_bound (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      Comparison hμ hR f Ω →
        ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 ≤ C * M ^ 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_gauge_stability hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  obtain ⟨C₂, hC₂, h2⟩ := exists_ray_energy_bound hμ hR hh hfol hΩ hΩR hsc hKc hKΩ
  refine ⟨C₁ * C₂, by positivity, fun f hf hfs hfK hfg M hM hfM hcmp => ?_⟩
  have hf2 : ∀ i j, ContDiff ℝ 2 (f i j) := fun i j => (hf i j).of_le (by norm_num)
  have a1 := h1 f hf hfs hfK hfg M hM
    (fun i j x => by have := hfM i j 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero] at this)
    (fun a i j x => abs_pd_le (hfM i j 1 (by norm_num) x) a)
    (fun a b i j x => abs_pd_pd_le (hf2 i j) (hfM i j 2 le_rfl x) a b)
  have a2 := h2 f hf2 hfK M hM hfM hcmp
  set L := ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, f i j x ^ 2 with hL
  have hL0 : 0 ≤ L := integral_nonneg fun x => by positivity
  have a3 : L * L ≤ C₁ * C₂ * M ^ 3 * L := by
    rw [← sq]
    exact (a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))).trans (le_of_eq (by ring))
  rcases hL0.eq_or_lt with h0 | hp
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right a3 hp

/-- `exists_gauge_cubic_bound` on a ball in the metric `e^{2ε x₀}δ`. -/
theorem exists_gauge_cubic_bound_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      Comparison (CurvedPestovNoReturn3D.contDiff_tilt ε) hR f (ball 0 ρ) →
        ∫ x in ball (0 : E3) ρ, Real.exp (-CurvedPestovNoReturn3D.tilt ε x) *
          ∑ i, ∑ j, f i j x ^ 2 ≤ C * M ^ 3 :=
  exists_gauge_cubic_bound (CurvedPestovNoReturn3D.contDiff_tilt ε) hR
    (CurvedGaugeRigidity3D.pd_tilt ε) (CurvedPestovNoReturn3D.curvForm_tilt_nonpos ε)
    (CurvedPestovNoReturn3D.contDiff_ballDefining ρ)
    (CurvedPestovNoReturn3D.convexFoliation_tilt hR hε hεR ρ)
    (CurvedPestovNoReturn3D.ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR hε hεR hρR) hKc hKρ

end Combined

end

end MathlibExt.Analysis.Scattering.CurvedRaySmall3D
