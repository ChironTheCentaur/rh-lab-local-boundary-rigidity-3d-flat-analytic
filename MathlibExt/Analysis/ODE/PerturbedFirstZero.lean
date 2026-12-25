/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Gronwall
public import MathlibExt.Analysis.ODE.FirstZeroLimit

/-!
# Equal return times kill the leading response (abstract jet step)

Piece J2e of the boundary jet determination (BR2 rung J), stated for abstract families of fields
on `E = V × V × ℝ × ℝ` (tangential position, tangential velocity, depth, depth velocity).

Two families of fields `F i`, `F̂ i` (in the application: the rescaled geodesic fields of two
metrics, indexed by the normal speed `λ → 0⁺`) have solutions `X i`, `X̂ i` on `[0, T]` from a
common start `Y 0`. Every hypothesis on the fields is made only on the tube of radius `ρ₀` around
a limit solution `Y` of a limit field `F₀` (geodesic fields are quadratic in the velocity, so no
global Lipschitz bound is available). Assume

* `F i` is `K`-Lipschitz on the tube and `F i (Y t) → F₀ (Y t)` uniformly in `t ∈ [0, T]`;
* `F̂ i - F i` is `O(δ i)` on the tube, and `δ i • G t + o(δ i)` near `Y t`, with `δ i → 0`;
* near `Y t` the fields `F i` are uniformly strictly differentiable with derivative `M t`;
* `z` solves the limit linear response `z' = M z + G`, `z 0 = 0`.

Then both solutions stay in the tube and converge to `Y` (`eventually_norm_sub_le_of_tube`, by a
continuous-induction bootstrap), and `X̂ i - X i = δ i • z + o(δ i)` uniformly on `[0, T]`
(`norm_sub_sub_smul_le`). If moreover the depths of `X i` and `X̂ i` have a common first positive
zero `τ i` (equal return times), and the depth of `Y` has a transversal first zero `τ₀`, then the
depth of the response vanishes there: `(z τ₀).2.2.1 = 0`
(`depth_response_eq_zero_of_common_zero`).

The route avoids any first-order expansion of the return times: at a common zero `τ i`,
`δ i * depth (z (τ i)) = - depth (X̂ i - X i - δ i • z) (τ i) = o(δ i)`, and `τ i → τ₀` by
`tendsto_firstZero`.

## Main results

* `norm_le_of_hasDerivAt_bound`: Gronwall from zero, with the constant `gronwallBound 0 K 1 T`.
* `forall_lt_of_bootstrap`: continuous induction on `[0, T]`.
* `eventually_norm_sub_le_of_tube`: uniform convergence `X i → Y` on `[0, T]`.
* `norm_sub_sub_smul_le`: the response estimate `‖X̂ i - X i - δ i • z‖ ≤ ε δ i`.
* `depth_response_eq_zero_of_common_zero`: equal return times ⇒ the depth response vanishes at
  the limit return time.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.PerturbedFirstZero

open MathlibExt.Analysis.ODE.FirstZeroLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `gronwallBound 0 K η t = η * gronwallBound 0 K 1 t`. -/
theorem gronwallBound_zero_eq_mul (K η t : ℝ) :
    gronwallBound 0 K η t = η * gronwallBound 0 K 1 t := by
  unfold gronwallBound
  split_ifs <;> ring

/-- **Gronwall from zero.** If `f 0 = 0` and `‖f'‖ ≤ K ‖f‖ + η` on `[0, T)`, then
`‖f t‖ ≤ η * gronwallBound 0 K 1 T` on `[0, T]`. -/
theorem norm_le_of_hasDerivAt_bound {f f' : ℝ → E} {K η T : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hb : ∀ t ∈ Ico 0 T, ‖f' t‖ ≤ K * ‖f t‖ + η) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ η * gronwallBound 0 K 1 T := by
  intro t ht
  have hc : ContinuousOn f (Icc 0 T) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hc
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [h0]) hb t ht
  rw [sub_zero, gronwallBound_zero_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (gronwallBound_mono (le_refl 0) zero_le_one hK ht.2) hη)

/-- `gronwallBound 0 K 1` is monotone, so on `[0, T]` it is at most `|gronwallBound 0 K 1 T|`. -/
theorem gronwallBound_le_abs {K t T : ℝ} (hK : 0 ≤ K) (ht : t ≤ T) :
    gronwallBound 0 K 1 t ≤ |gronwallBound 0 K 1 T| :=
  (gronwallBound_mono (le_refl 0) zero_le_one hK ht).trans (le_abs_self _)

/-- **Continuous induction.** If `φ` is continuous on `[0, T]` and `φ t < m` whenever `φ ≤ m` on
`[0, t)`, then `φ < m` on `[0, T]` (the case `t = 0` of the hypothesis is `φ 0 < m`). -/
theorem forall_lt_of_bootstrap {φ : ℝ → ℝ} {m T : ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, φ s ≤ m) → φ t < m) :
    ∀ t ∈ Icc 0 T, φ t < m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, hm1⟩ := hcon
  set S := Icc 0 T ∩ φ ⁻¹' Ici m with hS
  have hSc : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t1, ht1, hm1⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hmem := hSc.csInf_mem hSne hSb
  refine absurd (hstep _ hmem.1 ?_) (not_lt.mpr hmem.2)
  intro s hs
  by_contra hlt
  push Not at hlt
  have : sInf S ≤ s := csInf_le hSb ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hlt.le⟩
  linarith [hs.2]

/-- **Uniform convergence in a tube.** Let `F i` be `K`-Lipschitz on the `ρ₀`-tube around a
solution `Y` of `F₀` with `F i (Y t) → F₀ (Y t)` uniformly, and let `X i` solve `X' = Φ i X` from
`Y 0` with `Φ i - F i → 0` uniformly on the tube. Then `X i → Y` uniformly on `[0, T]`. -/
theorem eventually_norm_sub_le_of_tube {ι : Type*} {l : Filter ι} {F Φ : ι → E → E}
    {F0 : E → E} {K : NNReal} {X : ι → ℝ → E} {Y : ℝ → E} {T ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hlip : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F i) (closedBall (Y t) ρ0))
    (hFY : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖F i (Y t) - F0 (Y t)‖ ≤ ε)
    (hΦ : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0, ‖Φ i ξ - F i ξ‖ ≤ ε)
    (hX : ∀ᶠ i in l, X i 0 = Y 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (X i) (Φ i (X i t)) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (F0 (Y t)) t) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖X i t - Y t‖ ≤ ε := by
  intro ε hε
  set m := min ε ρ0 with hm
  have hm0 : 0 < m := lt_min hε hρ0
  set A := |gronwallBound 0 K 1 T| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set η := m / (2 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hlip, hFY η hη0, hΦ η hη0, hX] with i hl hF hΦi hXi
  have hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, ‖X i s - Y s‖ ≤ m) → ‖X i t - Y t‖ < m := by
    intro t ht hprev
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc (le_refl 0) ht.2
    have hb := norm_le_of_hasDerivAt_bound (T := t) (f := fun t => X i t - Y t)
      (f' := fun t => Φ i (X i t) - F0 (Y t)) (NNReal.coe_nonneg K) (by positivity : 0 ≤ 2 * η)
      (fun s hs => (hXi.2 s (hsub hs)).sub (hY s (hsub hs))) (by simp [hXi.1]) (fun s hs => by
        have hsI : s ∈ Icc 0 T := hsub (Ico_subset_Icc_self hs)
        have hin : X i s ∈ closedBall (Y s) ρ0 := by
          rw [mem_closedBall, dist_eq_norm]; linarith [hprev s hs, min_le_right ε ρ0]
        have hsplit : Φ i (X i s) - F0 (Y s) = (Φ i (X i s) - F i (X i s)) +
            (F i (X i s) - F i (Y s)) + (F i (Y s) - F0 (Y s)) := by abel
        rw [hsplit]
        have h1 := hΦi s hsI (X i s) hin
        have h2 : ‖F i (X i s) - F i (Y s)‖ ≤ K * ‖X i s - Y s‖ := by
          simpa [dist_eq_norm] using
            (hl s hsI).dist_le_mul (X i s) hin (Y s) (mem_closedBall_self hρ0.le)
        have h3 := hF s hsI
        calc _ ≤ ‖Φ i (X i s) - F i (X i s)‖ + ‖F i (X i s) - F i (Y s)‖ +
              ‖F i (Y s) - F0 (Y s)‖ := norm_add₃_le
          _ ≤ K * ‖X i s - Y s‖ + 2 * η := by linarith) t ⟨ht.1, le_refl t⟩
    have hgb := gronwallBound_le_abs (NNReal.coe_nonneg K) ht.2 (T := T)
    calc ‖X i t - Y t‖ ≤ 2 * η * gronwallBound 0 K 1 t := hb
      _ ≤ 2 * η * A := mul_le_mul_of_nonneg_left hgb (by positivity)
      _ < m := by
          rw [hη]
          have : 2 * (m / (2 * (A + 1))) * A = m * (A / (A + 1)) := by field_simp
          rw [this]
          have : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith
  have hc : ContinuousOn (fun t => ‖X i t - Y t‖) (Icc 0 T) := fun t ht =>
    (((hXi.2 t ht).continuousAt.sub (hY t ht).continuousAt).norm).continuousWithinAt
  intro t ht
  have := forall_lt_of_bootstrap hc hstep t ht
  linarith [min_le_left ε ρ0]

/-- **Response estimate.** Under the hypotheses of the module docstring,
`‖X̂ i t - X i t - δ i • z t‖ ≤ ε * δ i` on `[0, T]` for every `ε > 0`, eventually in `i`. -/
theorem norm_sub_sub_smul_le {ι : Type*} {l : Filter ι} {F Fh : ι → E → E} {F0 : E → E}
    {K : NNReal} {X Xh : ι → ℝ → E} {Y z G : ℝ → E} {M : ℝ → E →L[ℝ] E} {δ : ι → ℝ}
    {C K' T ρ0 : ℝ} (hρ0 : 0 < ρ0) (hC : 0 ≤ C) (hK' : 0 ≤ K')
    (hlip : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F i) (closedBall (Y t) ρ0))
    (hFY : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖F i (Y t) - F0 (Y t)‖ ≤ ε)
    (hδ : ∀ᶠ i in l, 0 < δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hFF : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0, ‖Fh i ξ - F i ξ‖ ≤ C * δ i)
    (hlin : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ a ∈ closedBall (Y t) ρ,
      ∀ b ∈ closedBall (Y t) ρ, ‖F i b - F i a - M t (b - a)‖ ≤ ε * ‖b - a‖)
    (hforce : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ,
      ‖Fh i ξ - F i ξ - δ i • G t‖ ≤ ε * δ i)
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ K')
    (hX : ∀ᶠ i in l, X i 0 = Y 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (X i) (F i (X i t)) t)
    (hXh : ∀ᶠ i in l, Xh i 0 = Y 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (Xh i) (Fh i (Xh i t)) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (F0 (Y t)) t)
    (hz : z 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt z (M t (z t) + G t) t) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖Xh i t - X i t - δ i • z t‖ ≤ ε * δ i := by
  intro ε hε
  set A1 := |gronwallBound 0 K 1 T| with hA1
  set A2 := |gronwallBound 0 K' 1 T| with hA2
  have hA1n : 0 ≤ A1 := abs_nonneg _
  have hA2n : 0 ≤ A2 := abs_nonneg _
  -- the two small constants
  set ε1 := ε / (2 * (C * A1 + 1) * (A2 + 1)) with hε1
  set ε2 := ε / (2 * (A2 + 1)) with hε2
  have hε1p : 0 < ε1 := by positivity
  have hε2p : 0 < ε2 := by positivity
  obtain ⟨ρ1, hρ1, hlin1⟩ := hlin ε1 hε1p
  obtain ⟨ρ2, hρ2, hforce2⟩ := hforce ε2 hε2p
  set ρ := min (min ρ1 ρ2) ρ0 with hρ
  have hρp : 0 < ρ := lt_min (lt_min hρ1 hρ2) hρ0
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ0' : ρ ≤ ρ0 := min_le_right _ _
  -- `F̂ i - F i → 0` on the tube
  have hΦh : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0,
      ‖Fh i ξ - F i ξ‖ ≤ ε := by
    intro ε' hε'
    have hsmall : ∀ᶠ i in l, δ i < ε' / (C + 1) := hδ0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hFF, hsmall, hδ] with i hi hs hδi t ht ξ hξ
    refine (hi t ht ξ hξ).trans ?_
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).mp hs
    nlinarith
  have hΦ0 : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0,
      ‖F i ξ - F i ξ‖ ≤ ε := fun ε hε => Eventually.of_forall fun i t _ ξ _ => by
    simpa using hε.le
  have hXY := eventually_norm_sub_le_of_tube hρ0 hlip hFY hΦ0 hX hY ρ hρp
  have hXhY := eventually_norm_sub_le_of_tube hρ0 hlip hFY hΦh hXh hY ρ hρp
  filter_upwards [hlip, hδ, hX, hXh, hFF, hXY, hXhY, hlin1, hforce2] with
    i hl hδi hXi hXhi hFFi hXYi hXhYi hlin1i hforce2i
  have hXin : ∀ t ∈ Icc 0 T, X i t ∈ closedBall (Y t) ρ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]; exact hXYi t ht
  have hXhin : ∀ t ∈ Icc 0 T, Xh i t ∈ closedBall (Y t) ρ := fun t ht => by
    rw [mem_closedBall, dist_eq_norm]; exact hXhYi t ht
  -- the a priori bound `‖X̂ - X‖ ≤ C δ A1`
  have hD : ∀ t ∈ Icc 0 T, ‖Xh i t - X i t‖ ≤ C * δ i * A1 := by
    intro t ht
    have hb := norm_le_of_hasDerivAt_bound (f := fun t => Xh i t - X i t)
      (f' := fun t => Fh i (Xh i t) - F i (X i t)) (NNReal.coe_nonneg K)
      (mul_nonneg hC hδi.le)
      (fun t ht => (hXhi.2 t ht).sub (hXi.2 t ht)) (by simp [hXi.1, hXhi.1]) (fun s hs => by
        have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have hin1 := closedBall_subset_closedBall hρ0' (hXin s hsI)
        have hin2 := closedBall_subset_closedBall hρ0' (hXhin s hsI)
        have hsplit : Fh i (Xh i s) - F i (X i s) =
            (Fh i (Xh i s) - F i (Xh i s)) + (F i (Xh i s) - F i (X i s)) := by abel
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        have h2 : ‖F i (Xh i s) - F i (X i s)‖ ≤ K * ‖Xh i s - X i s‖ := by
          simpa [dist_eq_norm] using (hl s hsI).dist_le_mul (Xh i s) hin2 (X i s) hin1
        have h3 := hFFi s hsI (Xh i s) hin2
        linarith) t ht
    exact hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hC hδi.le))
  -- Gronwall for the error `e = X̂ - X - δ z`
  have hb := norm_le_of_hasDerivAt_bound (K := K') (f := fun t => Xh i t - X i t - δ i • z t)
    (f' := fun t => Fh i (Xh i t) - F i (X i t) - δ i • (M t (z t) + G t))
    (η := (ε1 * (C * A1) + ε2) * δ i) hK' (by positivity)
    (fun t ht => ((hXhi.2 t ht).sub (hXi.2 t ht)).sub ((hz.2 t ht).const_smul (δ i)))
    (by simp [hXi.1, hXhi.1, hz.1]) (fun s hs => by
      have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
      have hsplit : Fh i (Xh i s) - F i (X i s) - δ i • (M s (z s) + G s) =
          (F i (Xh i s) - F i (X i s) - M s (Xh i s - X i s)) +
            M s (Xh i s - X i s - δ i • z s) + (Fh i (Xh i s) - F i (Xh i s) - δ i • G s) := by
        simp only [map_sub, map_smul, smul_add]; abel
      rw [hsplit]
      have h1 : ‖F i (Xh i s) - F i (X i s) - M s (Xh i s - X i s)‖ ≤
          ε1 * ‖Xh i s - X i s‖ :=
        hlin1i s hsI (X i s) (closedBall_subset_closedBall hρ1' (hXin s hsI))
          (Xh i s) (closedBall_subset_closedBall hρ1' (hXhin s hsI))
      have h2 : ‖M s (Xh i s - X i s - δ i • z s)‖ ≤ K' * ‖Xh i s - X i s - δ i • z s‖ :=
        ((M s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s hsI) (norm_nonneg _))
      have h3 : ‖Fh i (Xh i s) - F i (Xh i s) - δ i • G s‖ ≤ ε2 * δ i :=
        hforce2i s hsI (Xh i s) (closedBall_subset_closedBall hρ2' (hXhin s hsI))
      have h4 : ε1 * ‖Xh i s - X i s‖ ≤ ε1 * (C * δ i * A1) :=
        mul_le_mul_of_nonneg_left (hD s hsI) hε1p.le
      calc _ ≤ ‖F i (Xh i s) - F i (X i s) - M s (Xh i s - X i s)‖ +
            ‖M s (Xh i s - X i s - δ i • z s)‖ + ‖Fh i (Xh i s) - F i (Xh i s) - δ i • G s‖ :=
            norm_add₃_le
        _ ≤ ε1 * (C * δ i * A1) + K' * ‖Xh i s - X i s - δ i • z s‖ + ε2 * δ i := by
            linarith
        _ = K' * ‖Xh i s - X i s - δ i • z s‖ + (ε1 * (C * A1) + ε2) * δ i := by ring)
  intro t ht
  refine (hb t ht).trans ?_
  -- `(ε1 C A1 + ε2) δ C₂ ≤ ε δ`
  have hC2 : gronwallBound 0 K' 1 T ≤ A2 := le_abs_self _
  have hk : (ε1 * (C * A1) + ε2) * A2 ≤ ε := by
    have e1 : ε1 * (C * A1) * A2 ≤ ε / 2 := by
      rw [hε1]
      have hq : 0 < 2 * (C * A1 + 1) * (A2 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hq two_pos]
      nlinarith [mul_nonneg hC hA1n, mul_nonneg (mul_nonneg hC hA1n) hA2n, hε.le]
    have e2 : ε2 * A2 ≤ ε / 2 := by
      rw [hε2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith
  calc (ε1 * (C * A1) + ε2) * δ i * gronwallBound 0 K' 1 T
      ≤ (ε1 * (C * A1) + ε2) * δ i * A2 :=
        mul_le_mul_of_nonneg_left hC2 (by positivity)
    _ = (ε1 * (C * A1) + ε2) * A2 * δ i := by ring
    _ ≤ ε * δ i := mul_le_mul_of_nonneg_right hk hδi.le

/-- The depth coordinate is bounded by the norm on `V × V × ℝ × ℝ`. -/
theorem abs_depth_le {V : Type*} [NormedAddCommGroup V] (X : V × V × ℝ × ℝ) :
    |X.2.2.1| ≤ ‖X‖ := by
  have h1 : ‖X.2.2.1‖ ≤ ‖X.2.2‖ := norm_fst_le X.2.2
  have h2 : ‖X.2.2‖ ≤ ‖X.2‖ := norm_snd_le X.2
  have h3 : ‖X.2‖ ≤ ‖X‖ := norm_snd_le X
  rw [Real.norm_eq_abs] at h1
  linarith

/-- The depth velocity coordinate is bounded by the norm on `V × V × ℝ × ℝ`. -/
theorem abs_depthVel_le {V : Type*} [NormedAddCommGroup V] (X : V × V × ℝ × ℝ) :
    |X.2.2.2| ≤ ‖X‖ := by
  have h1 : ‖X.2.2.2‖ ≤ ‖X.2.2‖ := norm_snd_le X.2.2
  have h2 : ‖X.2.2‖ ≤ ‖X.2‖ := norm_snd_le X.2
  have h3 : ‖X.2‖ ≤ ‖X‖ := norm_snd_le X
  rw [Real.norm_eq_abs] at h1
  linarith

/-- **Abstract jet step.** On `V × V × ℝ × ℝ` (tangential position and velocity, depth, depth
velocity): if, besides the hypotheses of `norm_sub_sub_smul_le`, the limit depth `(Y t).2.2.1`
starts at `0` with positive velocity, is positive on `(0, τ₀)` and negative at points just after
`τ₀`, the depths of `X i` have derivative `(X i t).2.2.2`, and the depths of `X i` and `X̂ i` have a
common first positive zero `τ i` (equal return times), then the depth of the limit response
vanishes at `τ₀`. -/
theorem depth_response_eq_zero_of_common_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F Fh : ι → V × V × ℝ × ℝ → V × V × ℝ × ℝ} {F0 : V × V × ℝ × ℝ → V × V × ℝ × ℝ}
    {K : NNReal} {X Xh : ι → ℝ → V × V × ℝ × ℝ} {Y z G : ℝ → V × V × ℝ × ℝ}
    {M : ℝ → (V × V × ℝ × ℝ) →L[ℝ] (V × V × ℝ × ℝ)} {δ τ : ι → ℝ} {C K' T τ0 ρ0 : ℝ}
    (hρ0 : 0 < ρ0) (hC : 0 ≤ C) (hK' : 0 ≤ K') (hτ0 : 0 < τ0) (hT : τ0 < T)
    (hlip : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F i) (closedBall (Y t) ρ0))
    (hFY : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖F i (Y t) - F0 (Y t)‖ ≤ ε)
    (hδ : ∀ᶠ i in l, 0 < δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hFF : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0, ‖Fh i ξ - F i ξ‖ ≤ C * δ i)
    (hlin : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ a ∈ closedBall (Y t) ρ,
      ∀ b ∈ closedBall (Y t) ρ, ‖F i b - F i a - M t (b - a)‖ ≤ ε * ‖b - a‖)
    (hforce : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ,
      ‖Fh i ξ - F i ξ - δ i • G t‖ ≤ ε * δ i)
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ K')
    (hX : ∀ᶠ i in l, X i 0 = Y 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (X i) (F i (X i t)) t)
    (hXh : ∀ᶠ i in l, Xh i 0 = Y 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt (Xh i) (Fh i (Xh i t)) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (F0 (Y t)) t)
    (hz : z 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivAt z (M t (z t) + G t) t)
    (hdepth : ∀ᶠ i in l, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (X i t).2.2.1) (X i t).2.2.2 t)
    (hY0 : (Y 0).2.2.1 = 0) (hY0v : 0 < (Y 0).2.2.2)
    (hYpos : ∀ t ∈ Ioo 0 τ0, 0 < (Y t).2.2.1)
    (hYneg : ∀ ε > 0, ∃ t ∈ Ioo τ0 (τ0 + ε), t ≤ T ∧ (Y t).2.2.1 < 0)
    (hτ : ∀ᶠ i in l, 0 < τ i ∧ (X i (τ i)).2.2.1 = 0 ∧ (Xh i (τ i)).2.2.1 = 0 ∧
      ∀ t ∈ Ioo 0 (τ i), 0 < (X i t).2.2.1) :
    (z τ0).2.2.1 = 0 := by
  have hYc : ContinuousOn Y (Icc 0 T) := fun t ht => (hY t ht).continuousAt.continuousWithinAt
  have hzc : ContinuousAt z τ0 := (hz.2 τ0 ⟨hτ0.le, hT.le⟩).continuousAt
  have hΦ0 : ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) ρ0,
      ‖F i ξ - F i ξ‖ ≤ ε := fun ε hε => Eventually.of_forall fun i t _ ξ _ => by
    simpa using hε.le
  have hXY := eventually_norm_sub_le_of_tube hρ0 hlip hFY hΦ0 hX hY
  -- the common first zeros converge to `τ₀`
  have hτlim : Tendsto τ l (𝓝 τ0) := by
    refine tendsto_firstZero (u := fun i t => (X i t).2.2.1) (U := fun i t => (X i t).2.2.2)
      (u0 := fun t => (Y t).2.2.1) (U0 := fun t => (Y t).2.2.2) hτ0 hT
      (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn
        (continuous_snd.comp_continuousOn hYc)))
      (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn
        (continuous_snd.comp_continuousOn hYc))) hY0v hYpos hYneg ?_ ?_ ?_
    · intro ε hε
      filter_upwards [hXY ε hε] with i hi t ht
      have h := hi t ht
      exact ⟨by simpa using (abs_depth_le (X i t - Y t)).trans h,
        by simpa using (abs_depthVel_le (X i t - Y t)).trans h⟩
    · filter_upwards [hX, hdepth] with i hXi hdi
      exact ⟨by simp [hXi.1, hY0], hdi⟩
    · filter_upwards [hτ] with i hi
      exact ⟨hi.1, hi.2.1, hi.2.2.2⟩
  have hresp := norm_sub_sub_smul_le hρ0 hC hK' hlip hFY hδ hδ0 hFF hlin hforce hM hX hXh hY hz
  have hzlim : Tendsto (fun i => |(z (τ i)).2.2.1|) l (𝓝 |(z τ0).2.2.1|) :=
    ((continuous_abs.continuousAt.comp (continuous_fst.continuousAt.comp
      (continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp hzc)))).tendsto).comp
      hτlim
  have hle : ∀ ε > 0, |(z τ0).2.2.1| ≤ ε := by
    intro ε hε
    refine le_of_tendsto hzlim ?_
    have hτT : ∀ᶠ i in l, τ i < T := hτlim.eventually (gt_mem_nhds hT)
    filter_upwards [hresp ε hε, hδ, hτ, hτT] with i hri hδi hτi hτTi
    have hI : τ i ∈ Icc 0 T := ⟨hτi.1.le, hτTi.le⟩
    have h1 := (abs_depth_le (Xh i (τ i) - X i (τ i) - δ i • z (τ i))).trans (hri (τ i) hI)
    have h2 : (Xh i (τ i) - X i (τ i) - δ i • z (τ i)).2.2.1 = -(δ i * (z (τ i)).2.2.1) := by
      simp [hτi.2.1, hτi.2.2.1]
    rw [h2, abs_neg, abs_mul, abs_of_pos hδi, mul_comm] at h1
    exact le_of_mul_le_mul_right (by linarith) hδi
  by_contra hne
  have hpos : 0 < |(z τ0).2.2.1| := abs_pos.mpr hne
  have := hle (|(z τ0).2.2.1| / 2) (by linarith)
  linarith

end MathlibExt.Analysis.ODE.PerturbedFirstZero
