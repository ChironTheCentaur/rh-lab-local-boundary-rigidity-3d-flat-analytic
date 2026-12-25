/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.ODE.ReturnTimeCrossing

/-!
# The linear response at the parabolic limit

Piece J2c of the boundary jet determination (BR2 rung J). The first-order response `z_λ` of the
rescaled geodesic system solves a linear equation `z' = M_λ(t) z + g_λ(t)`. As `λ → 0` it tends to
the response `z₀` of the limit system, which is explicit: the tangential components vanish and the
depth component is `p(τ) = ∫₀^τ (τ - s) g(s) ds`, a double primitive of the forcing.

## Main results

* `norm_sub_le_gronwallBound_of_linear`: two linear equations `z' = M z + g`, `ζ' = N ζ + k` from
  the same start stay within `gronwallBound 0 L η t` when `‖M‖ ≤ L` and
  `‖(M - N) ζ‖ + ‖g - k‖ ≤ η`.
* `doublePrimitive`, `hasDerivAt_doublePrimitive`, `hasDerivAt_primitive`: `p` and its derivatives.
* `hasDerivAt_limitResponse`: `(0, 0, p, p')` solves `z' = M z + (0, 0, 0, g)` for every linear `M`
  sending `(0, 0, u, U)` to `(0, 0, U, 0)` (the derivative of the field at `λ = 0` on such states).
* `doublePrimitive_jet`: for the forcing of the jet step, `p(2/κ) = jetConst k κ * r`.
-/

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.Analysis.ODE.LinearResponseLimit

open MathlibExt.Analysis.ODE.ReturnTimeCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two linear equations from the same start: `‖z - ζ‖ ≤ gronwallBound 0 L η t`. -/
theorem norm_sub_le_gronwallBound_of_linear {M N : ℝ → E →L[ℝ] E} {g k z ζ : ℝ → E}
    {L η T : ℝ} (hz : ContinuousOn z (Icc 0 T)) (hζ : ContinuousOn ζ (Icc 0 T))
    (hz' : ∀ t ∈ Ico 0 T, HasDerivWithinAt z (M t (z t) + g t) (Ici t) t)
    (hζ' : ∀ t ∈ Ico 0 T, HasDerivWithinAt ζ (N t (ζ t) + k t) (Ici t) t)
    (h0 : z 0 = ζ 0) (hM : ∀ t ∈ Ico 0 T, ‖M t‖ ≤ L)
    (hη : ∀ t ∈ Ico 0 T, ‖(M t - N t) (ζ t)‖ + ‖g t - k t‖ ≤ η) :
    ∀ t ∈ Icc 0 T, ‖z t - ζ t‖ ≤ gronwallBound 0 L η t := by
  have hc : ContinuousOn (fun t => z t - ζ t) (Icc 0 T) := hz.sub hζ
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => z t - ζ t)
      ((M t (z t) + g t) - (N t (ζ t) + k t)) (Ici t) t := fun t ht => (hz' t ht).sub (hζ' t ht)
  have hb : ∀ t ∈ Ico 0 T, ‖(M t (z t) + g t) - (N t (ζ t) + k t)‖ ≤ L * ‖z t - ζ t‖ + η := by
    intro t ht
    have hsplit : (M t (z t) + g t) - (N t (ζ t) + k t) =
        M t (z t - ζ t) + ((M t - N t) (ζ t) + (g t - k t)) := by
      rw [show (M t - N t) (ζ t) = M t (ζ t) - N t (ζ t) from rfl, map_sub]; abel
    rw [hsplit]
    calc _ ≤ ‖M t (z t - ζ t)‖ + (‖(M t - N t) (ζ t)‖ + ‖g t - k t‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ L * ‖z t - ζ t‖ + η := by
          gcongr
          · exact ((M t).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
          · exact hη t ht
  intro t ht
  simpa using norm_le_gronwallBound_of_norm_deriv_right_le hc hd (by simp [h0]) hb t ht

/-- The double primitive `p(τ) = ∫₀^τ (τ - s) g(s) ds`. -/
noncomputable def doublePrimitive (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, (τ - s) * g s

/-- `(∫₀^τ g)' = g τ` for continuous `g`. -/
theorem hasDerivAt_primitive {g : ℝ → ℝ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, g s) (g τ) τ :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- `p' = ∫₀^τ g` for continuous `g`. -/
theorem hasDerivAt_doublePrimitive {g : ℝ → ℝ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt (doublePrimitive g) (∫ s in (0 : ℝ)..τ, g s) τ := by
  have hsplit : doublePrimitive g = fun τ =>
      τ * (∫ s in (0 : ℝ)..τ, g s) - ∫ s in (0 : ℝ)..τ, s * g s := by
    funext τ
    simp only [doublePrimitive, sub_mul]
    rw [intervalIntegral.integral_sub (f := fun s => τ * g s) (g := fun s => s * g s)
      ((by fun_prop : Continuous fun s => τ * g s).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => s * g s).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  rw [hsplit]
  have h1 := (hasDerivAt_id' τ).mul (hasDerivAt_primitive hg τ)
  have h2 := hasDerivAt_primitive (g := fun s => s * g s) (by fun_prop) τ
  convert h1.sub h2 using 1
  ring

/-- **The limit response.** `z₀ τ = (0, 0, p τ, p' τ)` solves `z' = M z + (0, 0, 0, g)` whenever
`M (0, 0, u, U) = (0, 0, U, 0)`. -/
theorem hasDerivAt_limitResponse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : V × V × ℝ × ℝ →L[ℝ] V × V × ℝ × ℝ} (hM : ∀ u U : ℝ, M (0, 0, u, U) = (0, 0, U, 0))
    {g : ℝ → ℝ} (hg : Continuous g) (τ : ℝ) :
    HasDerivAt (fun τ => ((0 : V), (0 : V), doublePrimitive g τ, ∫ s in (0 : ℝ)..τ, g s))
      (M ((0 : V), (0 : V), doublePrimitive g τ, ∫ s in (0 : ℝ)..τ, g s) + (0, 0, 0, g τ)) τ := by
  rw [hM]
  have key : HasDerivAt (fun τ => ((0 : V), (0 : V), doublePrimitive g τ, ∫ s in (0 : ℝ)..τ, g s))
      ((0 : V), (0 : V), ∫ s in (0 : ℝ)..τ, g s, g τ) τ :=
    (hasDerivAt_const τ (0 : V)).prodMk ((hasDerivAt_const τ (0 : V)).prodMk
      ((hasDerivAt_doublePrimitive hg τ).prodMk (hasDerivAt_primitive hg τ)))
  exact key.congr_deriv (by simp)

/-- For the forcing of the jet step, `g s = (k/2) (s - κ s²/2)^{k-1} r`, the depth response at the
limit return time `2/κ` is `jetConst k κ * r`. -/
theorem doublePrimitive_jet (k : ℕ) (κ r : ℝ) :
    doublePrimitive (fun s => (k / 2 : ℝ) * (s - κ * s ^ 2 / 2) ^ (k - 1) * r) (2 / κ) =
      jetConst k κ * r := by
  simp only [doublePrimitive, jetConst]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  congr 1
  funext s
  ring

end MathlibExt.Analysis.ODE.LinearResponseLimit
