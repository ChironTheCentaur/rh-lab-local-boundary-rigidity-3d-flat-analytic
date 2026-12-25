/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearResponseLimit
public import MathlibExt.Analysis.ODE.PerturbedFirstZero

/-!
# The jet step at the parabolic limit

Piece J2e of the boundary jet determination (BR2 rung J), specialised to the parabolic limit of
the rescaled geodesic system: the limit solution is

`Y t = (y, w, t - κ t² / 2, 1 - κ t)`  (frozen tangential state, depth a parabola),

with return time `2 / κ`, and the limit linear response to the depth forcing
`g s = (k/2) (s - κ s²/2)^{k-1} r` is `(0, 0, p, p')` with `p (2/κ) = jetConst k κ * r`
(`doublePrimitive_jet`). If the perturbed and unperturbed families have equal return times, the
abstract jet step `depth_response_eq_zero_of_common_zero` forces `jetConst k κ * r = 0`, hence
`r = 0` (`jetConst_pos`).

In the application `r = R(y, 0)(w, w)` where `ĥ - h = x₃^k R`, so equal return times for all `w`
give `R(y, 0) = 0` by `eq_zero_of_quadForm_eq_zero`: the `k`-th normal jets of `h` and `ĥ` agree.

## Main results

* `parabola_pos`, `parabola_neg`: positivity of `t - κ t²/2` on `(0, 2/κ)` and negativity after.
* `jetCoeff_eq_zero_of_common_zero`: equal return times ⇒ `r = 0`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.ParabolicJetStep

open MathlibExt.Analysis.ODE.ReturnTimeCrossing MathlibExt.Analysis.ODE.LinearResponseLimit
  MathlibExt.Analysis.ODE.PerturbedFirstZero

/-- `t - κ t² / 2 > 0` on `(0, 2/κ)`. -/
theorem parabola_pos {κ t : ℝ} (hκ : 0 < κ) (ht : t ∈ Ioo 0 (2 / κ)) : 0 < t - κ * t ^ 2 / 2 := by
  have h1 : κ * t < 2 := by
    have := (lt_div_iff₀ hκ).mp ht.2
    linarith
  nlinarith [ht.1]

/-- `t - κ t² / 2 < 0` for `t > 2/κ`. -/
theorem parabola_neg {κ t : ℝ} (hκ : 0 < κ) (ht : 2 / κ < t) : t - κ * t ^ 2 / 2 < 0 := by
  have h1 : 2 < κ * t := by
    have := (div_lt_iff₀ hκ).mp ht
    linarith
  have ht0 : 0 < t := lt_trans (div_pos two_pos hκ) ht
  nlinarith

/-- **Jet step at the parabolic limit.** Let `F i`, `F̂ i` be families of fields on
`V × V × ℝ × ℝ` satisfying the hypotheses of `depth_response_eq_zero_of_common_zero` along the
parabolic limit solution `Y t = (y, w, t - κ t²/2, 1 - κ t)`, with limit derivative `M t` acting on
`(0, 0, u, U)` as `(0, 0, U, 0)` and limit forcing `G t = (0, 0, 0, (k/2) (t - κ t²/2)^{k-1} r)`.
If the two families have common first return times, then `r = 0`. -/
theorem jetCoeff_eq_zero_of_common_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {F Fh : ι → V × V × ℝ × ℝ → V × V × ℝ × ℝ} {F0 : V × V × ℝ × ℝ → V × V × ℝ × ℝ}
    {K : NNReal} {X Xh : ι → ℝ → V × V × ℝ × ℝ}
    {M : ℝ → (V × V × ℝ × ℝ) →L[ℝ] (V × V × ℝ × ℝ)} {δ τ : ι → ℝ} {C K' T κ r ρ0 : ℝ}
    {k : ℕ} (hk : 1 ≤ k) {y w : V} (hρ0 : 0 < ρ0)
    (hC : 0 ≤ C) (hK' : 0 ≤ K') (hκ : 0 < κ) (hT : 2 / κ < T)
    (hlip : ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (F i) (closedBall (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) ρ0))
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => (y, w, t - κ * t ^ 2 / 2, 1 - κ * t))
      (F0 (y, w, t - κ * t ^ 2 / 2, 1 - κ * t)) t)
    (hFY : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      ‖F i (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) - F0 (y, w, t - κ * t ^ 2 / 2, 1 - κ * t)‖ ≤ ε)
    (hδ : ∀ᶠ i in l, 0 < δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hFF : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) ρ0,
      ‖Fh i ξ - F i ξ‖ ≤ C * δ i)
    (hlin : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      ∀ a ∈ closedBall (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) ρ,
      ∀ b ∈ closedBall (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) ρ,
        ‖F i b - F i a - M t (b - a)‖ ≤ ε * ‖b - a‖)
    (hforce : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T,
      ∀ ξ ∈ closedBall (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) ρ,
        ‖Fh i ξ - F i ξ -
          δ i • ((0 : V), (0 : V), (0 : ℝ), (k / 2 : ℝ) * (t - κ * t ^ 2 / 2) ^ (k - 1) * r)‖ ≤
          ε * δ i)
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ K')
    (hM0 : ∀ t u U, M t ((0 : V), (0 : V), u, U) = (0, 0, U, 0))
    (hX : ∀ᶠ i in l, X i 0 = (y, w, 0, 1) ∧ ∀ t ∈ Icc 0 T, HasDerivAt (X i) (F i (X i t)) t)
    (hXh : ∀ᶠ i in l, Xh i 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (Xh i) (Fh i (Xh i t)) t)
    (hdepth : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (X i t).2.2.1) (X i t).2.2.2 t)
    (hτ : ∀ᶠ i in l, 0 < τ i ∧ (X i (τ i)).2.2.1 = 0 ∧ (Xh i (τ i)).2.2.1 = 0 ∧
      ∀ t ∈ Ioo 0 (τ i), 0 < (X i t).2.2.1) :
    r = 0 := by
  set g : ℝ → ℝ := fun s => (k / 2 : ℝ) * (s - κ * s ^ 2 / 2) ^ (k - 1) * r with hg
  have hgc : Continuous g := by fun_prop
  set z : ℝ → V × V × ℝ × ℝ :=
    fun τ => ((0 : V), (0 : V), doublePrimitive g τ, ∫ s in (0 : ℝ)..τ, g s) with hzdef
  have hz : z 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt z (M t (z t) + ((0 : V), (0 : V), (0 : ℝ), g t)) t := by
    refine ⟨?_, fun t _ => hasDerivAt_limitResponse (hM0 t) hgc t⟩
    simp [hzdef, doublePrimitive]
  have hτ0 : 0 < 2 / κ := div_pos two_pos hκ
  have hX' : ∀ᶠ i in l, X i 0 = (y, w, (0 : ℝ) - κ * 0 ^ 2 / 2, 1 - κ * 0) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (X i) (F i (X i t)) t := by
    filter_upwards [hX] with i hi
    exact ⟨by simpa using hi.1, hi.2⟩
  have hXh' : ∀ᶠ i in l, Xh i 0 = (y, w, (0 : ℝ) - κ * 0 ^ 2 / 2, 1 - κ * 0) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (Xh i) (Fh i (Xh i t)) t := by
    filter_upwards [hXh] with i hi
    exact ⟨by simpa using hi.1, hi.2⟩
  have key := depth_response_eq_zero_of_common_zero
    (Y := fun t => (y, w, t - κ * t ^ 2 / 2, 1 - κ * t)) (z := z)
    (G := fun t => ((0 : V), (0 : V), (0 : ℝ), g t)) hρ0 hC hK' hτ0 hT hlip hFY hδ hδ0 hFF hlin
    hforce hM hX' hXh' hY hz hdepth (by simp) (by simp)
    (fun t ht => parabola_pos hκ ht)
    (fun ε hε => ⟨2 / κ + min (ε / 2) ((T - 2 / κ) / 2),
      ⟨by have : 0 < min (ε / 2) ((T - 2 / κ) / 2) := lt_min (by linarith) (by linarith)
          linarith,
        by linarith [min_le_left (ε / 2) ((T - 2 / κ) / 2)]⟩,
      by linarith [min_le_right (ε / 2) ((T - 2 / κ) / 2)],
      parabola_neg hκ (by
        have : 0 < min (ε / 2) ((T - 2 / κ) / 2) := lt_min (by linarith) (by linarith)
        linarith)⟩) hτ
  have hp : doublePrimitive g (2 / κ) = jetConst k κ * r := doublePrimitive_jet k κ r
  have hkey : doublePrimitive g (2 / κ) = 0 := key
  rw [hp] at hkey
  rcases mul_eq_zero.mp hkey with h | h
  · exact absurd h (jetConst_pos hk hκ).ne'
  · exact h

end MathlibExt.Analysis.ODE.ParabolicJetStep
