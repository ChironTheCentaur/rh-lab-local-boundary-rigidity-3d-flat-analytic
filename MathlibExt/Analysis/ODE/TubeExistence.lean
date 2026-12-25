/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.UniformLinearization
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Analysis.ODE.TubeBootstrap
public import MathlibExt.Analysis.ODE.PerturbedFirstZero
public import MathlibExt.Analysis.ODE.FirstZeroLimit
public import MathlibExt.Analysis.ODE.RescaledJetStep
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Existence near a limit trajectory, uniformly in the parameter, and the first return

Piece J3c of the boundary jet determination (BR2 rung J).

Let `Φ : ℝ × E → E` be `C¹` (finite-dimensional `E`) and `Y` a solution of `Ẏ = Φ(0, Y)` on
`[0, T]`. For every `ε > 0` and every small `λ`, the solution of `Ẋ = Φ(λ, X)`, `X 0 = Y 0`, exists
on `[0, T]` and stays within `ε` of `Y` (`eventually_exists_solution_tube`). The proof continues
the maximal solution (`ode_maximal_solution_exit_compact`) and keeps it in the tube by
`tube_bootstrap`, so no global Lipschitz bound is needed.

For the rescaled second-order systems of `RescaledSecondOrder` with `P(y, 0, w, 0) = -κ < 0`, the
limit is the parabola `Y t = (y, w, t - κ t²/2, 1 - κ t)`, and the depth of the solution from
`(y, w, 0, 1)` has a first positive zero `τ < T` (`eventually_firstReturn_rescaled`): the geodesic
returns to the boundary. With this, the only hypothesis of `forcing_eq_zero_of_common_zero` that
is not about the base system is that the perturbed depth vanishes at the same time.

## Main results

* `eventually_norm_sub_le_tube`: `Φ(λ, ·) → Φ(0, ·)` uniformly on the unit tube.
* `eventually_exists_solution_tube`: existence on `[0, T]` within `ε` of `Y`, for small `λ`.
* `exists_firstZero_of_near_parabola`: a scalar `C¹`-perturbation of `t - κ t²/2` has a first
  positive zero before `T`.
* `eventually_firstReturn_rescaled`: existence and first return for the rescaled systems.
* `forcing_eq_zero_of_return`: the jet step with the base solutions and their first returns
  constructed, not assumed.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MathlibExt.Analysis.ODE.TubeExistence

open MathlibExt.Analysis.ODE.UniformLinearization MathlibExt.Analysis.ODE.MaximalSolutionWanted
  MathlibExt.Analysis.ODE.TubeBootstrap MathlibExt.Analysis.ODE.PerturbedFirstZero
  MathlibExt.Analysis.ODE.FirstZeroLimit MathlibExt.Analysis.ODE.RescaledSecondOrder
  MathlibExt.Analysis.ODE.RescaledJetStep MathlibExt.Analysis.ODE.ParabolicJetStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ(λ, ·) → Φ(0, ·)` uniformly on the unit tube around a curve. -/
theorem eventually_norm_sub_le_tube [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hY : ContinuousOn Y (Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ ξ ∈ closedBall (Y t) 1,
      ‖Φ (lam, ξ) - Φ (0, ξ)‖ ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_tubeSet hY).uniformContinuousOn_of_continuous hΦ.continuous.continuousOn) ε hε
  have hm : 0 < min η 1 := lt_min hη one_pos
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hm) hm] with lam hl t ht ξ hξ
  have hl' : |lam| < min η 1 := abs_lt.mpr hl
  have hd : dist (lam, ξ) (0, ξ) < η := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
    exact hl'.trans_le (min_le_left _ _)
  have := hU _ (mem_tubeSet ht (hl'.le.trans (min_le_right _ _)) hξ) _
    (mem_tubeSet ht (by simp) hξ) hd
  rw [dist_eq_norm] at this
  exact this.le

/-- **Existence near the limit trajectory, uniformly in `λ`.** If `Φ` is `C¹` and `Y` solves
`Ẏ = Φ(0, Y)` on `[0, T]`, then for every `ε > 0` and all small `λ` the solution of
`Ẋ = Φ(λ, X)` with `X 0 = Y 0` exists on `[0, T]` and stays within `ε` of `Y`. -/
theorem eventually_exists_solution_tube [FiniteDimensional ℝ E] {Φ : ℝ × E → E}
    (hΦ : ContDiff ℝ 1 Φ) {Y : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hYc : Continuous Y)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (Φ (0, Y t)) t) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝 (0 : ℝ), ∃ X : ℝ → E, X 0 = Y 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt X (Φ (lam, X t)) t ∧ dist (X t) (Y t) ≤ ε := by
  intro ε hε
  set m := min ε 1 with hmdef
  have hm : 0 < m := lt_min hε one_pos
  obtain ⟨K, hlip⟩ := exists_lipschitzOnWith_tube hΦ (hYc.continuousOn (s := Icc 0 T))
  have hlip0 := hlip.self_of_nhds
  set G := gronwallBound 0 K 1 T
  set η := m / (2 * (|G| + 1)) with hηdef
  have hG1 : 0 < |G| + 1 := by positivity
  have hη : 0 < η := by positivity
  have hηG : η * |G| < m := by
    have h1 : η * (|G| + 1) = m / 2 := by
      rw [hηdef]; field_simp
    nlinarith
  filter_upwards [eventually_norm_sub_le_tube hΦ hYc.continuousOn η hη] with lam hl
  set F : E → E := fun ξ => Φ (lam, ξ) with hFdef
  have hF : ContDiff ℝ 1 F := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hFl := hF.locallyLipschitz
  obtain ⟨I, x, hx0, -, h0I, hconv, hsol, hexit⟩ := ode_maximal_solution_exit_compact univ
    (fun p : ℝ × E => F p.2) 0 (Y 0) isOpen_univ trivial
    (hF.continuous.comp continuous_snd).continuousOn (by
      intro p _
      obtain ⟨C, s, hs, hC⟩ := hFl p.2
      refine ⟨C, univ ×ˢ s, prod_mem_nhds univ_mem hs, ?_⟩
      intro t a b ha hb
      exact hC.dist_le_mul a ha.1.2 b hb.1.2)
  -- the compact tube in `(t, ξ)`
  set Kset : Set (ℝ × E) := {p | p.1 ∈ Icc 0 T ∧ dist p.2 (Y p.1) ≤ m} with hKdef
  have hKc : IsCompact Kset := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hYc).cthickening (r := m))).of_isClosed_subset
      ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le (continuous_snd.dist (hYc.comp continuous_fst)) continuous_const)
    · rintro ⟨t, ξ⟩ ⟨ht, hd⟩
      exact ⟨ht, mem_cthickening_of_dist_le ξ (Y t) m _ (mem_image_of_mem Y ht) hd⟩
  -- the bootstrap on every `[0, t'] ⊆ I`
  have htube : ∀ t' ∈ I, 0 ≤ t' → t' ≤ T → ∀ t ∈ Icc 0 t', x t ∈ closedBall (Y t) m := by
    intro t' ht' h0 hT'
    have hsub : Icc 0 t' ⊆ I := hconv 0 h0I t' ht'
    have hsubT : Icc 0 t' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
    have hb : gronwallBound 0 K η t' < m := by
      rw [gronwallBound_zero_eq_mul]
      calc η * gronwallBound 0 K 1 t' ≤ η * |G| :=
            mul_le_mul_of_nonneg_left (gronwallBound_le_abs (NNReal.coe_nonneg K) hT') hη.le
        _ < m := hηG
    intro t ht
    refine (tube_bootstrap (v := fun _ ξ => Φ (0, ξ)) (f := Y) (g := x)
      (g' := fun t => F (x t)) h0 hη.le hm hb
      (fun t ht => (hlip0 t (hsubT ht)).mono (closedBall_subset_closedBall (min_le_right _ _)))
      hYc.continuousOn
      (fun t ht => (hY t (hsubT (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => (hsol t (hsub ht)).2.continuousAt.continuousWithinAt)
      (fun t ht hm' => ⟨(hsol t (hsub (Ico_subset_Icc_self ht))).2.hasDerivWithinAt, by
        rw [dist_eq_norm]
        exact hl t (hsubT (Ico_subset_Icc_self ht)) (x t)
          (closedBall_subset_closedBall (min_le_right _ _) hm')⟩)
      (by rw [hx0, dist_self]) t ht).1
  -- the maximal interval contains `[0, T]`
  have hIcc : Icc 0 T ⊆ I := by
    intro s hs
    by_contra hsI
    have hlt : ∀ t ∈ I, 0 ≤ t → t < s := fun t ht h0 =>
      lt_of_not_ge fun hst => hsI (hconv 0 h0I t ht ⟨hs.1, hst⟩)
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit Kset hKc (subset_univ _)
    have htI : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rw [max_eq_right h]; exact h0I
      · rw [max_eq_left h]; exact hcI
    have h0t : 0 ≤ max c 0 := le_max_right _ _
    have hts := hlt _ htI h0t
    have hmem := htube _ htI h0t (hts.le.trans hs.2) _ ⟨h0t, le_rfl⟩
    exact hc _ htI (le_max_left _ _) ⟨⟨h0t, hts.le.trans hs.2⟩, hmem⟩
  refine ⟨x, hx0, fun t ht => ⟨(hsol t (hIcc ht)).2, ?_⟩⟩
  have := htube T (hIcc ⟨hT, le_rfl⟩) hT le_rfl t ht
  rw [mem_closedBall] at this
  exact this.trans (min_le_left _ _)

/-- **First return for a perturbed parabola.** If `u 0 = 0`, `u' = U` on `[0, T]`, and `u`, `U` are
within `ε` of `t - κ t²/2` and `1 - κ t`, where `T > 2/κ`, `ε < 1/4` and `ε < κ T²/2 - T`, then `u`
has a first positive zero `τ < T`. -/
theorem exists_firstZero_of_near_parabola {κ T ε : ℝ} (hκ : 0 < κ) (hT : 2 / κ < T)
    (hε : ε < 1 / 4) (hεT : ε < -(T - κ * T ^ 2 / 2)) {u U : ℝ → ℝ} (h0 : u 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (U t) t)
    (hu : ∀ t ∈ Icc 0 T, |u t - (t - κ * t ^ 2 / 2)| ≤ ε)
    (hU : ∀ t ∈ Icc 0 T, |U t - (1 - κ * t)| ≤ ε) :
    ∃ τ, 0 < τ ∧ τ < T ∧ u τ = 0 ∧ ∀ t ∈ Ioo 0 τ, 0 < u t := by
  set t1 := 1 / (2 * κ) with ht1
  have ht1pos : 0 < t1 := by positivity
  have hκt1 : κ * t1 = 1 / 2 := by rw [ht1]; field_simp
  have h2κ : 0 < 2 / κ := by positivity
  have ht1T : t1 < T := by
    have : t1 < 2 / κ := by
      rw [ht1, div_lt_div_iff₀ (by positivity) hκ]; nlinarith
    linarith
  have hT0 : 0 < T := ht1pos.trans ht1T
  have hcont : ContinuousOn u (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  -- positivity on `(0, t1]`
  have hpos1 : ∀ t ∈ Ioc 0 t1, 0 < u t := by
    refine pos_of_hasDerivAt_pos h0 (fun t ht => hd t ⟨ht.1, ht.2.trans ht1T.le⟩) ?_
    intro t ht
    have h1 := (abs_le.mp (hU t ⟨ht.1, ht.2.trans ht1T.le⟩)).1
    have : κ * t ≤ 1 / 2 := by rw [← hκt1]; exact mul_le_mul_of_nonneg_left ht.2 hκ.le
    linarith
  have huT : u T < 0 := by
    have := (abs_le.mp (hu T ⟨hT0.le, le_rfl⟩)).2
    linarith
  -- the first zero after `t1`
  set S := {t | t ∈ Icc t1 T ∧ u t ≤ 0} with hS
  have hSne : S.Nonempty := ⟨T, ⟨ht1T.le, le_rfl⟩, huT.le⟩
  have hSbdd : BddBelow S := ⟨t1, fun t ht => ht.1.1⟩
  have hScl : IsClosed S := by
    have : ContinuousOn u (Icc t1 T) := hcont.mono (Icc_subset_Icc ht1pos.le le_rfl)
    exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hScl.csInf_mem hSne hSbdd
  have hτt1 : t1 < τ := by
    rcases hτS.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hpos1 t1 ⟨ht1pos, le_rfl⟩
      rw [h] at this
      linarith [hτS.2]
  have hposS : ∀ t ∈ Ico t1 τ, 0 < u t := by
    intro t ht
    by_contra hneg
    have : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, le_of_not_gt hneg⟩
    exact absurd (csInf_le hSbdd this) (not_le.mpr ht.2)
  have huτ : u τ = 0 := by
    rcases hτS.2.lt_or_eq with h | h
    · exfalso
      have hc : ContinuousOn u (Icc t1 τ) := hcont.mono (Icc_subset_Icc ht1pos.le hτS.1.2)
      obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' hτt1.le hc
        ⟨h.le, (hposS t1 ⟨le_rfl, hτt1⟩).le⟩
      rcases hs.2.lt_or_eq with h' | h'
      · have := hposS s ⟨hs.1, h'⟩; linarith
      · rw [h'] at hus; linarith
    · exact h
  refine ⟨τ, ht1pos.trans hτt1, ?_, huτ, ?_⟩
  · rcases hτS.1.2.lt_or_eq with h | h
    · exact h
    · rw [h] at huτ; linarith
  · intro t ht
    rcases le_or_gt t t1 with h | h
    · exact hpos1 t ⟨ht.1, h⟩
    · exact hposS t ⟨h.le, ht.2⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The parabolic limit trajectory solves the limit rescaled system. -/
theorem hasDerivAt_parabola (A : V → ℝ → V → ℝ → V) (P : V → ℝ → V → ℝ → ℝ) (y w : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (y, w, t - -P y 0 w 0 * t ^ 2 / 2, 1 - -P y 0 w 0 * t))
      (rescaledField A P 0 (y, w, t - -P y 0 w 0 * t ^ 2 / 2, 1 - -P y 0 w 0 * t)) t := by
  set κ := -P y 0 w 0 with hκdef
  have h3 : HasDerivAt (fun t : ℝ => t - κ * t ^ 2 / 2) (1 - κ * t) t := by
    have := (hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).const_mul κ).div_const 2)
    exact this.congr_deriv (by norm_num; ring)
  have h4 : HasDerivAt (fun t : ℝ => 1 - κ * t) (P y 0 w 0) t := by
    have := ((hasDerivAt_id t).const_mul κ).const_sub 1
    exact this.congr_deriv (by simp [hκdef])
  have := (hasDerivAt_const t y).prodMk ((hasDerivAt_const t w).prodMk (h3.prodMk h4))
  convert this using 1
  simp [rescaledField]

/-- **Existence and first return for the rescaled systems.** If `A`, `P` are `C¹`,
`P(y, 0, w, 0) < 0` and `T > 2/κ`, then for all small `λ` the rescaled solution from `(y, w, 0, 1)`
exists on `[0, T]` and its depth has a first positive zero `τ < T`. -/
theorem eventually_firstReturn_rescaled [FiniteDimensional ℝ V]
    {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ} {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (hκ : P y 0 w 0 < 0)
    (hT : 2 / (-P y 0 w 0) < T) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), ∃ X : ℝ → V × V × ℝ × ℝ, X 0 = (y, w, 0, 1) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt X (rescaledField A P lam (X t)) t) ∧
      ∃ τ, 0 < τ ∧ τ < T ∧ (X τ).2.2.1 = 0 ∧ ∀ t ∈ Ioo 0 τ, 0 < (X t).2.2.1 := by
  set κ := -P y 0 w 0 with hκdef
  have hκ0 : 0 < κ := by linarith
  have hT0 : 0 ≤ T := ((by positivity : (0 : ℝ) < 2 / κ).trans hT).le
  set Y : ℝ → V × V × ℝ × ℝ := fun t => (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) with hYdef
  have hYc : Continuous Y := by simp only [hYdef]; fun_prop
  set ε := min (1 / 8) (-(T - κ * T ^ 2 / 2) / 2) with hεdef
  have hneg := parabola_neg hκ0 hT
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hεT : ε < -(T - κ * T ^ 2 / 2) := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [eventually_exists_solution_tube (contDiff_rescaledField hA hP) hT0 hYc
    (fun t _ => hasDerivAt_parabola A P y w t) ε hε] with lam ⟨X, hX0, hX⟩
  have hX0' : X 0 = (y, w, 0, 1) := by rw [hX0]; simp [hYdef]
  refine ⟨X, hX0', fun t ht => (hX t ht).1, ?_⟩
  have hcomp : ∀ t ∈ Icc 0 T, |(X t).2.2.1 - (t - κ * t ^ 2 / 2)| ≤ ε ∧
      |(X t).2.2.2 - (1 - κ * t)| ≤ ε := by
    intro t ht
    have h := (hX t ht).2
    rw [dist_eq_norm] at h
    have h2 := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (norm_prod_le_iff.mp h).2).2)
    simpa [hYdef, Real.norm_eq_abs] using h2
  exact exists_firstZero_of_near_parabola hκ0 hT hε1 hεT (by rw [hX0'])
    (fun t ht => hasDerivAt_depth (hX t ht).1) (fun t ht => (hcomp t ht).1)
    (fun t ht => (hcomp t ht).2)

/-- **The jet step with constructed base solutions.** Under the hypotheses of
`forcing_eq_zero_of_common_zero`, the base solutions and their first returns are constructed:
it suffices that, for each small `λ > 0`, some first return `τ` of the base solution `X` is a zero
of the depth of a solution `Xh` of the perturbed system from `(y, w, 0, 1)`. -/
theorem forcing_eq_zero_of_return [FiniteDimensional ℝ V]
    {A B : V → ℝ → V → ℝ → V} {P Q : V → ℝ → V → ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (hB : Continuous (unc4 B))
    (hQ : Continuous (unc4 Q)) (hκ : P y 0 w 0 < 0) (hT : 2 / (-P y 0 w 0) < T)
    (hret : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ X : ℝ → V × V × ℝ × ℝ, X 0 = (y, w, 0, 1) →
      (∀ t ∈ Icc 0 T, HasDerivAt X (rescaledField A P lam (X t)) t) →
      ∀ τ, 0 < τ → τ < T → (X τ).2.2.1 = 0 → (∀ t ∈ Ioo 0 τ, 0 < (X t).2.2.1) →
      ∃ Xh : ℝ → V × V × ℝ × ℝ, Xh 0 = (y, w, 0, 1) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt Xh
          (rescaledField (fun a x b v => A a x b v + x ^ (k - 1) • B a x b v)
            (fun a x b v => P a x b v + x ^ (k - 1) * Q a x b v) lam (Xh t)) t) ∧
        (Xh τ).2.2.1 = 0) :
    Q y 0 w 0 = 0 := by
  classical
  set Ah : V → ℝ → V → ℝ → V := fun a x b v => A a x b v + x ^ (k - 1) • B a x b v
  set Ph : V → ℝ → V → ℝ → ℝ := fun a x b v => P a x b v + x ^ (k - 1) * Q a x b v
  -- everything needed at one `λ`, as a property of a triple `(X, τ, Xh)`
  let S : ℝ → (ℝ → V × V × ℝ × ℝ) × ℝ × (ℝ → V × V × ℝ × ℝ) → Prop := fun lam q =>
    (q.1 0 = (y, w, 0, 1) ∧ ∀ t ∈ Icc 0 T, HasDerivAt q.1 (rescaledField A P lam (q.1 t)) t) ∧
    (q.2.2 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt q.2.2 (rescaledField Ah Ph lam (q.2.2 t)) t) ∧
    (0 < q.2.1 ∧ (q.1 q.2.1).2.2.1 = 0 ∧ (q.2.2 q.2.1).2.2.1 = 0 ∧
      ∀ t ∈ Ioo 0 q.2.1, 0 < (q.1 t).2.2.1)
  have hE : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ q, S lam q := by
    filter_upwards [(eventually_firstReturn_rescaled hA hP hκ hT).filter_mono nhdsWithin_le_nhds,
      hret] with lam ⟨X, hX0, hX, τ, hτ0, hτT, hXτ, hpos⟩ hr
    obtain ⟨Xh, hXh0, hXh, hXhτ⟩ := hr X hX0 hX τ hτ0 hτT hXτ hpos
    exact ⟨(X, τ, Xh), ⟨hX0, hX⟩, ⟨hXh0, hXh⟩, hτ0, hXτ, hXhτ, hpos⟩
  have hpick : ∀ lam : ℝ, ∃ q, (∃ q', S lam q') → S lam q := by
    intro lam
    by_cases h : ∃ q', S lam q'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(fun _ => 0, 0, fun _ => 0), fun h' => absurd h' h⟩
  choose! q hq using hpick
  have hS : ∀ᶠ lam in 𝓝[>] (0 : ℝ), S lam (q lam) := by
    filter_upwards [hE] with lam hl using hq lam hl
  exact forcing_eq_zero_of_common_zero hk hA hP hB hQ hκ hT (X := fun lam => (q lam).1)
    (Xh := fun lam => (q lam).2.2) (τ := fun lam => (q lam).2.1)
    (by filter_upwards [hS] with lam hl using hl.1)
    (by filter_upwards [hS] with lam hl using hl.2.1)
    (by filter_upwards [hS] with lam hl using hl.2.2)

end MathlibExt.Analysis.ODE.TubeExistence
