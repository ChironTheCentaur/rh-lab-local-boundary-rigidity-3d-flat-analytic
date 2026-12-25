/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayUpperBound3D
public import MathlibExt.Analysis.Scattering.ConformalFlatWitness3D

/-!
# The radial corrector bound for the flat background (AH104, rung 2d, step 3b)

`RayUpperBound3D` proves `I f ≤ C₀ M²` from `d_g ≤ d_{g₀}` on the boundary, assuming the named
input `RadialCorrectorBound`: the radial corrector
`w(y) = ½ ∫₀^{u(y)} f(γ̇, γ̇)` from a base point `p₀` has `|Dw| ≤ C M`, uniformly in `p₀ ∈ P`.
Here it is proved for the flat background `μ = 0` on `U = ball 0 r`, `3 r ≤ R`.

**Closed form.** For `μ = 0` the polar exponential map is `exp_{p₀} v = p₀ + v` and the flow is
straight, so for `y ∈ U`, `y ≠ p₀`, with `z = y - p₀`:
`w(y) = ½ ∫₀^{|z|} f(p₀ + τ z/|z|)(z/|z|, z/|z|) dτ = ½ H(y) / |z|`,
`H(y) = ∫₀¹ f(p₀ + s z)(z, z) ds` (`flat_radialCorrector_eq`). Differentiating under the integral,
`|DH| ≤ 9 M (2|z| + |z|²)` and `|H| ≤ 9 M |z|²`, so `|Dw| ≤ (9/2) M (|z| + 3) ≤ (9/2)(2r + 3) M`.

The constant does not depend on the distance from `P` to `closure S`: `p₀ ∉ closure S` is only
used to make `y ≠ p₀`, where `|z|` is differentiable.

## Main results
* `hasFDerivAt_flatCorr`: the derivative bound for `½ H(y)/|y - p₀|` (pure analysis).
* `flat_radialCorrector_eq`: the closed form of the corrector for `μ = 0`.
* `radialCorrectorBound_flat`: `RadialCorrectorBound` with `C = (9/2)(2 r + 3)` for any `S`, `P`
  in `ball 0 r` with `P` disjoint from `closure S`; `radialCorrectorBound_flat_infDist` for `P` the
  points at distance `≥ δ`; `radialCorrectorBound_flat_cube` for the agreed cube data
  (`U = ball 0 (2L)`, `δ = L/4`, `R ≥ 6L`).
* `isSimpleOn_flat_ball`, `rayTensor_le_of_riemDist_le_flat_cube`: `rayTensor_le_of_riemDist_le_ext`
  for `μ = 0`, `S` the cube, with the corrector bound discharged; the chord extension `hext`
  stays a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology

noncomputable section

local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ## The integral `H` and its derivative -/
/-- `Σ f_ij(x) z_i z_j`. -/
def flatQuad (f : Fin 3 → Fin 3 → E3 → ℝ) (x z : E3) : ℝ := ∑ i, ∑ j, f i j x * z i * z j

/-- `H(y) = ∫₀¹ f(p₀ + s(y - p₀))(y - p₀, y - p₀) ds`. -/
def flatH (p₀ : E3) (f : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ :=
  ∫ s in (0 : ℝ)..1, flatQuad f (p₀ + s • (y - p₀)) (y - p₀)

/-- The `y`-derivative of the integrand. -/
def flatHD (p₀ : E3) (f : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) (s : ℝ) : E3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((f i j (p₀ + s • (y - p₀)) * (y - p₀) i) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) +
    (y - p₀) j • (f i j (p₀ + s • (y - p₀)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) +
      (y - p₀) i • (s • fderiv ℝ (f i j) (p₀ + s • (y - p₀)))))

lemma hasFDerivAt_coord (p₀ y : E3) (i : Fin 3) :
    HasFDerivAt (fun y : E3 => (y - p₀) i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y := by
  have := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := y)).sub_const (p₀ i)
  simpa using this

lemma hasFDerivAt_flatQuad {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j))
    (p₀ y : E3) (s : ℝ) :
    HasFDerivAt (fun y => flatQuad f (p₀ + s • (y - p₀)) (y - p₀)) (flatHD p₀ f y s) y := by
  unfold flatQuad flatHD
  refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  have hin : HasFDerivAt (fun y : E3 => p₀ + s • (y - p₀)) (s • ContinuousLinearMap.id ℝ E3) y :=
    (((hasFDerivAt_id y).sub_const p₀).const_smul s).const_add p₀
  have ha : HasFDerivAt (fun y => f i j (p₀ + s • (y - p₀)))
      (s • fderiv ℝ (f i j) (p₀ + s • (y - p₀))) y := by
    have h := ((hf i j).differentiable one_ne_zero _).hasFDerivAt.comp y hin
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have h1 := (ha.mul (hasFDerivAt_coord p₀ y i)).mul (hasFDerivAt_coord p₀ y j)
  convert h1 using 1

lemma norm_proj_le (i : Fin 3) : ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using PiLp.norm_apply_le v i

lemma norm_flatHD_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ}
    (hfb : ∀ i j x, |f i j x| ≤ M) (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M)
    (p₀ y : E3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖flatHD p₀ f y s‖ ≤ 9 * (M * (2 * ‖y - p₀‖ + ‖y - p₀‖ ^ 2)) := by
  set N := ‖y - p₀‖
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  have hc : ∀ i, |(y - p₀) i| ≤ N := fun i => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
  have hterm : ∀ i j, ‖((f i j (p₀ + s • (y - p₀)) * (y - p₀) i) •
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) +
      (y - p₀) j • (f i j (p₀ + s • (y - p₀)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) +
        (y - p₀) i • (s • fderiv ℝ (f i j) (p₀ + s • (y - p₀)))))‖ ≤
      M * (2 * N + N ^ 2) := fun i j => by
    set a := f i j (p₀ + s • (y - p₀))
    have ha : |a| ≤ M := hfb _ _ _
    have hd : ‖s • fderiv ℝ (f i j) (p₀ + s • (y - p₀))‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * _ ≤ 1 * M := mul_le_mul hs.2 (hfd _ _ _) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hpi := norm_proj_le i
    have hpj := norm_proj_le j
    have hci := hc i
    have hcj := hc j
    have hN : 0 ≤ N := norm_nonneg _
    calc _ ≤ ‖(a * (y - p₀) i) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)‖ +
          ‖(y - p₀) j • (a • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) +
            (y - p₀) i • (s • fderiv ℝ (f i j) (p₀ + s • (y - p₀))))‖ := norm_add_le _ _
      _ ≤ (|a| * |(y - p₀) i|) * 1 + |(y - p₀) j| * (|a| * 1 + |(y - p₀) i| * M) := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs, abs_mul]; gcongr
        · rw [norm_smul, Real.norm_eq_abs]; gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
      _ ≤ (M * N) * 1 + N * (M * 1 + N * M) := by gcongr
      _ = M * (2 * N + N ^ 2) := by ring
  calc ‖flatHD p₀ f y s‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (2 * N + N ^ 2) := by
        unfold flatHD
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by simp; ring

lemma abs_flatQuad_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M)
    (x z : E3) : |flatQuad f x z| ≤ 9 * (M * ‖z‖ ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  have hc : ∀ i, |z i| ≤ ‖z‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
  calc |flatQuad f x z| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |f i j x * z i * z j| := by
        unfold flatQuad
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * ‖z‖ * ‖z‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have := hc i; have := hc j
        gcongr
        · exact hfb i j x
    _ = _ := by simp; ring

lemma continuous_flatQuad_line {f : Fin 3 → Fin 3 → E3 → ℝ} (hfc : ∀ i j, Continuous (f i j))
    (p₀ y : E3) : Continuous fun s : ℝ => flatQuad f (p₀ + s • (y - p₀)) (y - p₀) := by
  unfold flatQuad
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((hfc i j).comp (continuous_const.add (continuous_id.smul continuous_const))).mul
    continuous_const).mul continuous_const

lemma continuous_flatHD {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j))
    (p₀ y : E3) : Continuous (flatHD p₀ f y) := by
  have hl : Continuous fun s : ℝ => p₀ + s • (y - p₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  unfold flatHD
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have ha : Continuous fun s : ℝ => f i j (p₀ + s • (y - p₀)) := (hf i j).continuous.comp hl
  have hd : Continuous fun s : ℝ => fderiv ℝ (f i j) (p₀ + s • (y - p₀)) :=
    ((hf i j).continuous_fderiv one_ne_zero).comp hl
  fun_prop

/-- **`H` is differentiable**, with derivative `∫₀¹ D_y(integrand)`. -/
lemma hasFDerivAt_flatH {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j)) {M : ℝ}
    (hfb : ∀ i j x, |f i j x| ≤ M) (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M) (p₀ y₀ : E3) :
    HasFDerivAt (flatH p₀ f) (∫ s in (0 : ℝ)..1, flatHD p₀ f y₀ s) y₀ := by
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  set N₀ := ‖y₀ - p₀‖ + 1
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y₀ one_pos)
    (bound := fun _ => 9 * (M * (2 * N₀ + N₀ ^ 2)))
    (Eventually.of_forall fun y => (continuous_flatQuad_line hfc p₀ y).aestronglyMeasurable)
    ((continuous_flatQuad_line hfc p₀ y₀).intervalIntegrable 0 1)
    (continuous_flatHD hf p₀ y₀).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun s hs y hy => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
    have hN : ‖y - p₀‖ ≤ N₀ := by
      have := norm_sub_le_norm_sub_add_norm_sub y y₀ p₀
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    refine (norm_flatHD_le hfb hfd p₀ y ⟨hs.1.le, hs.2⟩).trans ?_
    gcongr
  · exact Eventually.of_forall fun s _ y _ => hasFDerivAt_flatQuad hf p₀ y s

lemma norm_integral_flatHD_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ}
    (hfb : ∀ i j x, |f i j x| ≤ M) (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M) (p₀ y : E3) :
    ‖∫ s in (0 : ℝ)..1, flatHD p₀ f y s‖ ≤ 9 * (M * (2 * ‖y - p₀‖ + ‖y - p₀‖ ^ 2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := flatHD p₀ f y) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact norm_flatHD_le hfb hfd p₀ y ⟨hs.1.le, hs.2⟩
  simpa using h

lemma abs_flatH_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M)
    (p₀ y : E3) : |flatH p₀ f y| ≤ 9 * (M * ‖y - p₀‖ ^ 2) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s : ℝ => flatQuad f (p₀ + s • (y - p₀)) (y - p₀)) fun s _ => by
      rw [Real.norm_eq_abs]; exact abs_flatQuad_le hfb _ _
  rw [← Real.norm_eq_abs]
  simpa [flatH] using h

/-- **The flat corrector `½ H(y)/|y - p₀|` is differentiable away from `p₀`, with
`|D| ≤ (9/2) M (|y - p₀| + 3)`.** -/
theorem hasFDerivAt_flatCorr {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j))
    {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M) (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M)
    {p₀ y : E3} (hy : y ≠ p₀) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => (1 / 2) * (flatH p₀ f y * (‖y - p₀‖)⁻¹)) D y ∧
      ‖D‖ ≤ 9 / 2 * (M * (‖y - p₀‖ + 3)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  set N := ‖y - p₀‖ with hNdef
  have hN : 0 < N := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hlip : LipschitzWith 1 fun y : E3 => ‖y - p₀‖ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have := abs_norm_sub_norm_le (a - p₀) (b - p₀)
      rwa [sub_sub_sub_cancel_right] at this
  have hnd : DifferentiableAt ℝ (fun y : E3 => ‖y - p₀‖) y :=
    (contDiffAt_norm ℝ (sub_ne_zero.2 hy)).differentiableAt one_ne_zero |>.comp y
      (differentiableAt_id.sub_const p₀)
  have hn := hnd.hasFDerivAt
  have hn1 : ‖fderiv ℝ (fun y : E3 => ‖y - p₀‖) y‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ hlip
  have hinv := (hasDerivAt_inv hN.ne').hasFDerivAt.comp y hn
  have hH := hasFDerivAt_flatH hf hfb hfd p₀ y
  have hprod := (hH.mul hinv).const_mul (1 / 2 : ℝ)
  refine ⟨_, hprod, ?_⟩
  have hHb := abs_flatH_le hfb p₀ y
  have hHD := norm_integral_flatHD_le hfb hfd p₀ y
  rw [← hNdef] at hHb hHD
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : ‖flatH p₀ f y • ((ContinuousLinearMap.toSpanSingleton ℝ (-(N ^ 2)⁻¹)).comp
      (fderiv ℝ (fun y : E3 => ‖y - p₀‖) y))‖ ≤ 9 * M := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |flatH p₀ f y| * (‖ContinuousLinearMap.toSpanSingleton ℝ (-(N ^ 2)⁻¹)‖ * 1) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ ≤ 9 * (M * N ^ 2) * (N ^ 2)⁻¹ := by
          rw [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_inv, mul_one,
            Real.norm_of_nonneg (by positivity)]
          gcongr
      _ = 9 * M := by field_simp
  have h2 : ‖(N)⁻¹ • ∫ s in (0 : ℝ)..1, flatHD p₀ f y s‖ ≤ 9 * (M * (2 + N)) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le]
    calc N⁻¹ * _ ≤ N⁻¹ * (9 * (M * (2 * N + N ^ 2))) := by gcongr
      _ = 9 * (M * (2 + N)) := by field_simp
  calc 1 / 2 * ‖_‖ ≤ 1 / 2 * (9 * M + 9 * (M * (2 + N))) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 9 / 2 * (M * (N + 3)) := by ring


lemma flatQuad_smul (f : Fin 3 → Fin 3 → E3 → ℝ) (x z : E3) (c : ℝ) :
    flatQuad f x (c • z) = c ^ 2 * flatQuad f x z := by
  unfold flatQuad
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The flat corrector in closed form -/

open ConformalMukhometov3D ConformalGeodesicFlow3D RayUpperBound3D Function

section Flat

variable {R : ℝ} (hR : 0 < R)

local notation "h₀" => ConformalGeodesicFlow3D.contDiff_zero_fun (d := 3)
local notation "φ₀" => conformalGeodesicFlow h₀ hR

/-- On `ball 0 r`, `3 r ≤ R`, the flat polar domain only holds vectors shorter than `2 r`, and on
it `exp_{p₀} v = p₀ + v`. -/
lemma flat_polarDomain {r : ℝ} (hr : 3 * r ≤ R) {p₀ v : E3} (hp₀ : p₀ ∈ ball (0 : E3) r)
    (hv : v ∈ polarDomain h₀ hR p₀ (ball 0 r)) :
    ‖v‖ < 2 * r ∧ expPolar h₀ hR p₀ v = p₀ + v := by
  have hpr : ‖p₀‖ < r := mem_ball_zero_iff.1 hp₀
  have hv0 : v ≠ 0 := hv.1
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hvr : ‖v‖ < 2 * r := by
    by_contra hge
    push Not at hge
    have hr0 : 0 < r := (norm_nonneg p₀).trans_lt hpr
    set s : ℝ := 2 * r / ‖v‖ with hs
    have hs0 : 0 < s := div_pos (by linarith) hvn
    have hs1 : s ≤ 1 := (div_le_one hvn).2 hge
    have hsv : ‖s • v‖ = 2 * r := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hvn.ne']
    have hsv0 : s • v ≠ 0 := smul_ne_zero hs0.ne' hv0
    have hin := hv.2 s ⟨hs0, hs1⟩
    rw [flat_expPolar_eq hR hsv0 (by rw [hsv]; linarith), mem_ball_zero_iff] at hin
    have := norm_sub_norm_le (s • v) (-p₀)
    rw [sub_neg_eq_add, norm_neg, add_comm, hsv] at this
    linarith
  exact ⟨hvr, flat_expPolar_eq hR hv0 (by linarith)⟩

lemma norm_sub_lt_two_mul {r : ℝ} {p₀ y : E3} (hp₀ : p₀ ∈ ball (0 : E3) r)
    (hy : y ∈ ball (0 : E3) r) : ‖y - p₀‖ < 2 * r := by
  have := norm_sub_le y p₀
  rw [mem_ball_zero_iff] at hp₀ hy
  linarith

/-- `y - p₀` lies in the flat polar domain from `p₀` (the ball is convex). -/
lemma flat_mem_polarDomain {r : ℝ} (hr : 3 * r ≤ R) {p₀ y : E3} (hp₀ : p₀ ∈ ball (0 : E3) r)
    (hy : y ∈ ball (0 : E3) r) (hne : y ≠ p₀) :
    y - p₀ ∈ polarDomain h₀ hR p₀ (ball 0 r) := by
  have hz : y - p₀ ≠ 0 := sub_ne_zero.2 hne
  have hpr : ‖p₀‖ < r := mem_ball_zero_iff.1 hp₀
  have hzr := norm_sub_lt_two_mul hp₀ hy
  refine ⟨hz, fun s hs => ?_⟩
  have hsz : ‖s • (y - p₀)‖ ≤ ‖y - p₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  rw [flat_expPolar_eq hR (smul_ne_zero hs.1.ne' hz) (by linarith)]
  exact (convex_ball (0 : E3) r).add_smul_sub_mem hp₀ hy ⟨hs.1.le, hs.2⟩

/-- **The flat inverse exponential map** is `y ↦ y - p₀` on `ball 0 r \ {p₀}`. -/
lemma flat_invFunOn_expPolar {r : ℝ} (hr : 3 * r ≤ R) {p₀ y : E3}
    (hp₀ : p₀ ∈ ball (0 : E3) r) (hy : y ∈ ball (0 : E3) r) (hne : y ≠ p₀) :
    invFunOn (expPolar h₀ hR p₀) (polarDomain h₀ hR p₀ (ball 0 r)) y = y - p₀ := by
  have hex : ∃ a ∈ polarDomain h₀ hR p₀ (ball 0 r), expPolar h₀ hR p₀ a = y :=
    ⟨y - p₀, flat_mem_polarDomain hR hr hp₀ hy hne, by
      rw [(flat_polarDomain hR hr hp₀ (flat_mem_polarDomain hR hr hp₀ hy hne)).2]; abel⟩
  have hm := invFunOn_mem hex
  have he := invFunOn_eq hex
  rw [(flat_polarDomain hR hr hp₀ hm).2] at he
  rw [eq_sub_iff_add_eq']; exact he

/-- **The flat corrector in closed form:** `w(y) = ½ H(y) / |y - p₀|` on `ball 0 r \ {p₀}`. -/
theorem flat_radialCorrector_eq {r : ℝ} (hr : 3 * r ≤ R) {p₀ y : E3}
    (hp₀ : p₀ ∈ ball (0 : E3) r) (hy : y ∈ ball (0 : E3) r) (hne : y ≠ p₀)
    (f : Fin 3 → Fin 3 → E3 → ℝ) :
    radialCorrector h₀ hR (ball 0 r) p₀ f y = (1 / 2) * (flatH p₀ f y * (‖y - p₀‖)⁻¹) := by
  rw [radialCorrector, flat_invFunOn_expPolar hR hr hp₀ hy hne]
  set z := y - p₀ with hz
  set N := ‖z‖ with hN
  have hz0 : z ≠ 0 := sub_ne_zero.2 hne
  have hN0 : 0 < N := norm_pos_iff.2 hz0
  have hpr : ‖p₀‖ < r := mem_ball_zero_iff.1 hp₀
  have hzr : N < 2 * r := norm_sub_lt_two_mul hp₀ hy
  have hrad : polarRadius (fun _ : E3 => (0 : ℝ)) p₀ z = N := by simp [polarRadius, hN]
  have hdir : polarDir (fun _ : E3 => (0 : ℝ)) p₀ z = N⁻¹ • z := by
    simp [polarDir, polarRadius, hN]
  have hunit : ‖N⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, ← hN, inv_mul_cancel₀ hN0.ne']
  have hline : ∀ s ∈ Icc 0 N, ‖p₀ + s • (N⁻¹ • z)‖ ≤ R := fun s hs => by
    calc ‖p₀ + s • (N⁻¹ • z)‖ ≤ ‖p₀‖ + ‖s • (N⁻¹ • z)‖ := norm_add_le _ _
      _ = ‖p₀‖ + s := by rw [norm_smul, hunit, mul_one, Real.norm_of_nonneg hs.1]
      _ ≤ R := by linarith [hs.2]
  rw [hrad, hdir]
  have hint : ∫ τ in (0 : ℝ)..N, tensorQuad f (φ₀ τ (p₀, N⁻¹ • z)) =
      ∫ τ in (0 : ℝ)..N, flatQuad f (p₀ + τ • (N⁻¹ • z)) (N⁻¹ • z) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hN0.le] at hτ
    rw [conformalGeodesicFlow_flat hR hunit hline τ hτ]
    rfl
  have hcv := intervalIntegral.integral_comp_mul_left
    (fun τ => flatQuad f (p₀ + τ • (N⁻¹ • z)) (N⁻¹ • z)) (a := 0) (b := 1) hN0.ne'
  simp only [mul_zero, mul_one] at hcv
  have hpt : ∀ s : ℝ, flatQuad f (p₀ + (N * s) • (N⁻¹ • z)) (N⁻¹ • z) =
      (N⁻¹) ^ 2 * flatQuad f (p₀ + s • z) z := fun s => by
    rw [flatQuad_smul, smul_smul, mul_comm N s, mul_assoc, mul_inv_cancel₀ hN0.ne', mul_one]
  simp only [hpt, intervalIntegral.integral_const_mul] at hcv
  rw [hint]
  have hH : flatH p₀ f y = ∫ s in (0 : ℝ)..1, flatQuad f (p₀ + s • z) z := rfl
  have key : ∫ τ in (0 : ℝ)..N, flatQuad f (p₀ + τ • (N⁻¹ • z)) (N⁻¹ • z) =
      flatH p₀ f y * N⁻¹ := by
    rw [hH]
    simp only [smul_eq_mul] at hcv
    have hN' := hN0.ne'
    calc _ = N * (N⁻¹ * ∫ τ in (0 : ℝ)..N, flatQuad f (p₀ + τ • (N⁻¹ • z)) (N⁻¹ • z)) := by
          field_simp
      _ = N * ((N⁻¹) ^ 2 * ∫ s in (0 : ℝ)..1, flatQuad f (p₀ + s • z) z) := by rw [hcv]
      _ = _ := by field_simp
  rw [key]

/-- **The radial corrector bound for the flat background.** On `U = ball 0 r` with `3 r ≤ R`,
for any `S` with `closure S ⊆ U` and base points `P ⊆ U` outside `closure S`,
`|Dw| ≤ (9/2)(2 r + 3) M`. -/
theorem radialCorrectorBound_flat {r : ℝ} (hr : 3 * r ≤ R) {S P : Set E3}
    (hS : closure S ⊆ ball 0 r) (hP : P ⊆ ball 0 r) (hPS : ∀ p ∈ P, p ∉ closure S) :
    RadialCorrectorBound h₀ hR (ball 0 r) S P (9 / 2 * (2 * r + 3)) := by
  intro p₀ hp₀ f hf _ M hM hfM y hy
  have hfb : ∀ i j x, |f i j x| ≤ M := fun i j x => by
    have := hfM i j 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M := fun i j x => by
    have := hfM i j 1 le_rfl x
    rwa [norm_iteratedFDeriv_one] at this
  have hpU := hP hp₀
  have hyU := hS hy
  have hne : y ≠ p₀ := fun h => hPS p₀ hp₀ (h ▸ hy)
  obtain ⟨D, hD, hDb⟩ := hasFDerivAt_flatCorr hf hfb hfd hne
  have hev : radialCorrector h₀ hR (ball 0 r) p₀ f =ᶠ[𝓝 y]
      fun y => (1 / 2) * (flatH p₀ f y * (‖y - p₀‖)⁻¹) := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds
      (show y ∈ ball (0 : E3) r \ {p₀} from ⟨hyU, hne⟩)] with x hx
    exact flat_radialCorrector_eq hR hr hpU hx.1 hx.2 f
  have hW := hD.congr_of_eventuallyEq hev
  refine ⟨hW.differentiableAt, ?_⟩
  rw [hW.fderiv]
  have hzr := norm_sub_lt_two_mul hpU hyU
  calc ‖D‖ ≤ 9 / 2 * (M * (‖y - p₀‖ + 3)) := hDb
    _ ≤ 9 / 2 * (M * (2 * r + 3)) := by gcongr
    _ = 9 / 2 * (2 * r + 3) * M := by ring

/-- `radialCorrectorBound_flat` with `P` the points of `U` at distance `≥ δ > 0` from
`closure S`. -/
theorem radialCorrectorBound_flat_infDist {r δ : ℝ} (hr : 3 * r ≤ R) (hδ : 0 < δ) {S : Set E3}
    (hS : closure S ⊆ ball 0 r) :
    RadialCorrectorBound h₀ hR (ball 0 r) S {p ∈ ball (0 : E3) r | δ ≤ infDist p (closure S)}
      (9 / 2 * (2 * r + 3)) :=
  radialCorrectorBound_flat hR hr hS (fun _ hp => hp.1) fun p hp hpS => by
    have := hp.2
    rw [infDist_zero_of_mem hpS] at this
    linarith

/-- **The agreed cube data** (BR1 2d-6): `U = ball 0 (2L)`, `S = openCube 3 L`, `R ≥ 6L`,
base points at distance `≥ L/4` from the closed cube; `C = (9/2)(4 L + 3)`. -/
theorem radialCorrectorBound_flat_cube {L : ℝ} (hL : 0 < L) (hLR : 6 * L ≤ R) :
    RadialCorrectorBound h₀ hR (ball 0 (2 * L)) (ConformalGeodesicFlow3D.openCube 3 L)
      {p ∈ ball (0 : E3) (2 * L) |
        L / 4 ≤ infDist p (closure (ConformalGeodesicFlow3D.openCube 3 L))}
      (9 / 2 * (2 * (2 * L) + 3)) :=
  radialCorrectorBound_flat_infDist hR (by linarith) (by positivity)
    (closure_openCube_subset_ball (by
      have h3 : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith))

/-- The flat metric is simple on `ball 0 r`, `0 < r ≤ R` (`isSimpleOn_tilt_ball` at slope `0`). -/
theorem isSimpleOn_flat_ball {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IsSimpleOn h₀ hR (ball (0 : E3) r) := by
  have h := BoundaryLengthComparison3D.isSimpleOn_tilt_ball hR le_rfl
    (by norm_num : (0 : ℝ) * (R + 1) ≤ 1 / 6) hr hrR
  have e : CurvedPestovNoReturn3D.tilt 0 = fun _ : E3 => (0 : ℝ) := by
    funext x; simp [CurvedPestovNoReturn3D.tilt]
  have key : ∀ (ν : E3 → ℝ) (hν : ContDiff ℝ (⊤ : ℕ∞) ν), ν = (fun _ : E3 => (0 : ℝ)) →
      IsSimpleOn hν hR (ball (0 : E3) r) → IsSimpleOn h₀ hR (ball (0 : E3) r) := by
    rintro ν hν rfl h; exact h
  exact key _ _ e h

end Flat

/-! ## The ray bound on the cube for the flat background -/

section RayFlat

open BoundaryRigidity3D (riemDist)
open BoundaryLengthComparison3D (perturbedMetric)
open CurvedPestovStability3D (rayTensor)
open CurvedPestovTensorTomography3D (sphereLift)
open ConformalGeodesicFlow3D (openCube)

variable {R : ℝ} (hR : 0 < R)

local notation "h₀" => ConformalGeodesicFlow3D.contDiff_zero_fun (d := 3)
local notation "φ₀" => conformalGeodesicFlow h₀ hR

/-- **`I f ≤ C₀ M²` for the flat background on the cube**, with `RadialCorrectorBound`
discharged (`radialCorrectorBound_flat_cube`) and simplicity on `ball 0 (2L)` proved
(`isSimpleOn_flat_ball`). Only the chord extension `hext` (base points at distance `≥ L/4` from
the closed cube, inside `ball 0 (2L)`) remains a hypothesis. -/
theorem rayTensor_le_of_riemDist_le_flat_cube {L ℓ : ℝ} (hL : 0 < L) (hLR : 6 * L ≤ R)
    (hℓ : 0 ≤ ℓ) {Ω : Set E3} (hΩS : Ω ⊆ openCube 3 L)
    (hext : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ a b : ℝ, t₀ < a ∧ a ≤ b ∧ b - a ≤ ℓ ∧
      (∀ t, (φ₀ t (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈ Ω → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b,
        (φ₀ t (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈ closure (openCube 3 L)) ∧
      (φ₀ a (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈ frontier (openCube 3 L) ∧
      (φ₀ b (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈ frontier (openCube 3 L) ∧
      (φ₀ t₀ (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈
        {p ∈ ball (0 : E3) (2 * L) | L / 4 ≤ infDist p (closure (openCube 3 L))} ∧
      (φ₀ t₀ (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∉ closure (openCube 3 L) ∧
      ∀ t ∈ Icc t₀ b, (φ₀ t (sphereLift (fun _ : E3 => (0 : ℝ)) (x, s))).1 ∈ ball 0 (2 * L)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) (perturbedMetric (fun _ : E3 => (0 : ℝ)) f) p p' ≤
          riemDist (closure (openCube 3 L))
            (ConformalMukhometov3D.expConformalMetric (fun _ : E3 => (0 : ℝ))) p p') →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor h₀ hR f x s ≤ C₀ * M ^ 2 := by
  have hsub : closure (openCube 3 L) ⊆ ball (0 : E3) (2 * L) :=
    closure_openCube_subset_ball (by
      have h3 : Real.sqrt 3 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith)
  exact RayUpperBound3D.rayTensor_le_of_riemDist_le_ext h₀ hR hΩS
    (isSimpleOn_flat_ball hR (by linarith) (by linarith)) hsub (by positivity) hℓ
    (radialCorrectorBound_flat_cube hR hL hLR) hext

end RayFlat

end

end MathlibExt.Analysis.Scattering.RayUpperBoundFlat3D
