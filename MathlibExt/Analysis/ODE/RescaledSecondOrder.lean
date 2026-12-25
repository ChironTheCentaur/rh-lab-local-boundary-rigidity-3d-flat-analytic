/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Parabolic rescaling of a second-order system near a boundary

Consider a second-order system split into a tangential part `x' ∈ V` and a normal coordinate
`x₃ ∈ ℝ`:

`ẍ' = A(x', x₃, ẋ', ẋ₃)`,  `ẍ₃ = P(x', x₃, ẋ', ẋ₃)`.

Geodesics of `g = dx₃² + h(x', x₃)` in boundary normal coordinates have this form. For a solution
leaving `x₃ = 0` with normal speed `λ ≠ 0`, the parabolic rescaling

`a(τ) = x'(λτ)`, `b(τ) = ẋ'(λτ)`, `u(τ) = x₃(λτ) / λ²`, `U(τ) = ẋ₃(λτ) / λ`

solves the first-order system `X' = rescaledField A P λ X`,

`a' = λ b`,  `b' = λ A(a, λ²u, b, λU)`,  `u' = U`,  `U' = P(a, λ²u, b, λU)`,

whose right side makes sense, and is as smooth as `A` and `P`, at `λ = 0` too. Zeros of `u` are
zeros of `x₃` at times divided by `λ`: the return time of the geodesic is `λ` times the return time
of the rescaled system. This is piece J2a of the boundary jet determination (BR2 rung J).

## Main results

* `rescaledField`: the field above on `V × V × ℝ × ℝ`.
* `hasDerivAt_rescale`: the rescaled curve solves `X' = rescaledField A P λ X`.
* `rescale_snd_snd_fst_eq_zero_iff`: `u τ = 0 ↔ x₃ (λ τ) = 0`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.RescaledSecondOrder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rescaled first-order field
`(a, b, u, U) ↦ (λ b, λ A(a, λ²u, b, λU), U, P(a, λ²u, b, λU))`. -/
def rescaledField (A : V → ℝ → V → ℝ → V) (P : V → ℝ → V → ℝ → ℝ) (lam : ℝ)
    (X : V × V × ℝ × ℝ) : V × V × ℝ × ℝ :=
  (lam • X.2.1, lam • A X.1 (lam ^ 2 * X.2.2.1) X.2.1 (lam * X.2.2.2), X.2.2.2,
    P X.1 (lam ^ 2 * X.2.2.1) X.2.1 (lam * X.2.2.2))

/-- The parabolic rescaling of a curve `(x', ẋ', x₃, ẋ₃)` with normal speed parameter `λ`. -/
noncomputable def rescale (x' v' : ℝ → V) (x₃ v₃ : ℝ → ℝ) (lam : ℝ) (τ : ℝ) : V × V × ℝ × ℝ :=
  (x' (lam * τ), v' (lam * τ), x₃ (lam * τ) / lam ^ 2, v₃ (lam * τ) / lam)

/-- **Rescaling.** If `(x', x₃)` solves `ẍ' = A`, `ẍ₃ = P` (in first-order form with velocities
`v'`, `v₃`), then for `λ ≠ 0` its parabolic rescaling solves `X' = rescaledField A P λ X`. -/
theorem hasDerivAt_rescale {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ}
    {x' v' : ℝ → V} {x₃ v₃ : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hx' : ∀ t, HasDerivAt x' (v' t) t)
    (hv' : ∀ t, HasDerivAt v' (A (x' t) (x₃ t) (v' t) (v₃ t)) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hv₃ : ∀ t, HasDerivAt v₃ (P (x' t) (x₃ t) (v' t) (v₃ t)) t) (τ : ℝ) :
    HasDerivAt (rescale x' v' x₃ v₃ lam)
      (rescaledField A P lam (rescale x' v' x₃ v₃ lam τ)) τ := by
  have hlin : HasDerivAt (fun τ : ℝ => lam * τ) lam τ := by
    simpa using (hasDerivAt_id τ).const_mul lam
  have h1 : HasDerivAt (fun τ => x' (lam * τ)) (lam • v' (lam * τ)) τ :=
    (hx' (lam * τ)).scomp τ hlin
  have h2 : HasDerivAt (fun τ => v' (lam * τ))
      (lam • A (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ))) τ :=
    (hv' (lam * τ)).scomp τ hlin
  have h3 : HasDerivAt (fun τ => x₃ (lam * τ) / lam ^ 2) (v₃ (lam * τ) / lam) τ := by
    have := ((hx₃ (lam * τ)).comp τ hlin).div_const (lam ^ 2)
    rw [show v₃ (lam * τ) / lam = v₃ (lam * τ) * lam / lam ^ 2 by field_simp]
    exact this
  have h4 : HasDerivAt (fun τ => v₃ (lam * τ) / lam)
      (P (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ))) τ := by
    have := ((hv₃ (lam * τ)).comp τ hlin).div_const lam
    rw [show P (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ)) =
      P (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ)) * lam / lam by field_simp]
    exact this
  have e1 : lam ^ 2 * (x₃ (lam * τ) / lam ^ 2) = x₃ (lam * τ) := by field_simp
  have e2 : lam * (v₃ (lam * τ) / lam) = v₃ (lam * τ) := by field_simp
  have key : rescaledField A P lam (rescale x' v' x₃ v₃ lam τ) =
      (lam • v' (lam * τ), lam • A (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ)),
        v₃ (lam * τ) / lam, P (x' (lam * τ)) (x₃ (lam * τ)) (v' (lam * τ)) (v₃ (lam * τ))) := by
    simp only [rescaledField, rescale, e1, e2]
  rw [key]
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Zeros of the rescaled depth are zeros of `x₃` at the rescaled time. -/
theorem rescale_snd_snd_fst_eq_zero_iff {x' v' : ℝ → V} {x₃ v₃ : ℝ → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (τ : ℝ) :
    (rescale x' v' x₃ v₃ lam τ).2.2.1 = 0 ↔ x₃ (lam * τ) = 0 := by
  simp [rescale, hlam]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The rescaled initial state: leaving `(y, 0)` with velocity `(w, λ)` gives `(y, w, 0, 1)`. -/
theorem rescale_zero {x' v' : ℝ → V} {x₃ v₃ : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (h3 : x₃ 0 = 0) (hv3 : v₃ 0 = lam) :
    rescale x' v' x₃ v₃ lam 0 = (x' 0, v' 0, 0, 1) := by
  simp [rescale, h3, hv3, hlam]

/-- At `λ = 0` the rescaled field is `(0, 0, U, P(a, 0, b, 0))`: the tangential state is frozen
and the depth is a parabola with constant acceleration `P(a, 0, b, 0)`. -/
theorem rescaledField_zero (A : V → ℝ → V → ℝ → V) (P : V → ℝ → V → ℝ → ℝ)
    (X : V × V × ℝ × ℝ) :
    rescaledField A P 0 X = (0, 0, X.2.2.2, P X.1 0 X.2.1 0) := by
  simp [rescaledField]

end MathlibExt.Analysis.ODE.RescaledSecondOrder
