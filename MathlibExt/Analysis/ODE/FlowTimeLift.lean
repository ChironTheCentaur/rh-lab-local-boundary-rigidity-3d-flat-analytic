/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.FlowDifference

/-!
# Joint derivatives of a flow in space and time, as space derivatives of a time-1 flow
(BR1 smallness, piece P4)

For a vector field `V` on `E` and a weight `h : ℝ → ℝ`, the lifted field on `E × ℝ`

  `timeLift h V (q, a) = (h a • V q, 0)`

has time-1 flow `(q, a) ↦ (φ^V_{h a} q, a)` (`odeGlobalFlow_timeLift_one`). With `h a = a` on
`[-T-1, T+1]` (`timeWeight`), joint `(q, t)`-derivatives of `φ^V_t q` for `t ∈ [0, T]` become space
derivatives of one fixed time-1 flow, so the order-`k` flow difference bound `flowDiffBound` (which
is about space derivatives at fixed time) controls them.

## Main results
* `odeGlobalFlow_timeLift_one`, `timeLift_sub`, `norm_iteratedFDeriv_timeLift_le`.
* `timeWeight`, `timeWeight_eq`, `contDiff_timeWeight`, `exists_bound_timeWeight`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.ODE.FlowTimeLift

open Set Filter Topology NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Calculus.CompDifference

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lifted field `(q, a) ↦ (h a • V q, 0)` on `E × ℝ`. -/
def timeLift (h : ℝ → ℝ) (V : E → E) (p : E × ℝ) : E × ℝ := (h p.2 • V p.1, 0)

theorem timeLift_sub (h : ℝ → ℝ) (V W : E → E) (p : E × ℝ) :
    timeLift h V p - timeLift h W p = timeLift h (fun y => V y - W y) p := by
  simp [timeLift, smul_sub]

theorem contDiff_timeLift {h : ℝ → ℝ} {V : E → E} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h)
    (hV : ContDiff ℝ n V) : ContDiff ℝ n (timeLift h V) :=
  ((hh.comp contDiff_snd).smul (hV.comp contDiff_fst)).prodMk contDiff_const

/-- **Derivative bounds of the lift.** -/
theorem norm_iteratedFDeriv_timeLift_le {h : ℝ → ℝ} {U : E → E} {n : ℕ} (hh : ContDiff ℝ n h)
    (hU : ContDiff ℝ n U) {Kh β : ℝ} (_hβ : 0 ≤ β)
    (hKh : ∀ i ≤ n, ∀ a, ‖iteratedFDeriv ℝ i h a‖ ≤ Kh)
    (hUb : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i U y‖ ≤ β) :
    ∀ j ≤ n, ∀ p, ‖iteratedFDeriv ℝ j (timeLift h U) p‖ ≤ 2 ^ j * Kh * β := by
  intro j hjn p
  have hj : ((j : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hjn
  have h1 : ContDiff ℝ n (fun q : E × ℝ => h q.2) := hh.comp contDiff_snd
  have h2 : ContDiff ℝ n (fun q : E × ℝ => U q.1) := hU.comp contDiff_fst
  set S : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hbil : ContDiff ℝ n (fun q : E × ℝ => S (h q.2) (U q.1)) := by
    simp only [S, ContinuousLinearMap.lsmul_apply]; exact h1.smul h2
  have hsplit : timeLift h U = fun q => ContinuousLinearMap.inl ℝ E ℝ (S (h q.2) (U q.1)) := by
    funext q; simp [timeLift, S]
  rw [hsplit]
  have := (ContinuousLinearMap.inl ℝ E ℝ).norm_iteratedFDeriv_comp_left (hbil.contDiffAt (x := p))
      hj
  refine this.trans ?_
  refine (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)).trans
      ?_
  refine (S.norm_iteratedFDeriv_le_of_bilinear h1 h2 p hj).trans ?_
  have hS : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity) hS).trans ?_
  have hKh0 : 0 ≤ Kh := (norm_nonneg _).trans (hKh 0 (Nat.zero_le _) 0)
  have hsum : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun q : E × ℝ => h q.2) p‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun q : E × ℝ => U q.1) p‖ ≤ (j.choose i : ℝ) * (Kh * β) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hA : ‖iteratedFDeriv ℝ i (fun q : E × ℝ => h q.2) p‖ ≤ Kh :=
      (norm_iteratedFDeriv_comp_snd_le hh (hij.trans hjn) p).trans (hKh i (by omega) p.2)
    have hB : ‖iteratedFDeriv ℝ (j - i) (fun q : E × ℝ => U q.1) p‖ ≤ β :=
      (norm_iteratedFDeriv_comp_fst_le hU (by omega) p).trans (hUb (j - i) (by omega) p.1)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB (norm_nonneg _) hKh0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hsum).trans_eq ?_
  rw [← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [this]; ring

variable [CompleteSpace E]

/-- **The time-1 flow of the lift is the flow of `V` at time `h a`.** -/
theorem odeGlobalFlow_timeLift_one {V : E → E} {M K : ℝ≥0} (hM : ∀ x, ‖V x‖ ≤ M)
    (hK : LipschitzWith K V) {h : ℝ → ℝ} {M' K' : ℝ≥0}
    (hM' : ∀ p, ‖timeLift h V p‖ ≤ M') (hK' : LipschitzWith K' (timeLift h V)) (q : E) (a : ℝ)
    (s : ℝ) : odeGlobalFlow hM' hK' s (q, a) = (odeGlobalFlow hM hK (s * h a) q, a) := by
  refine (odeGlobalFlow_unique hM' hK' (γ := fun s => (odeGlobalFlow hM hK (s * h a) q, a))
    (by simp [odeGlobalFlow_zero]) (fun s => ?_) s).symm
  have h1 : HasDerivAt (fun s : ℝ => odeGlobalFlow hM hK (s * h a) q)
      (h a • V (odeGlobalFlow hM hK (s * h a) q)) s := by
    have := (odeGlobalFlow_hasDerivAt hM hK q (s * h a)).scomp s
      ((hasDerivAt_id s).mul_const (h a))
    simp only [id, one_mul] at this
    exact this
  exact h1.prodMk (hasDerivAt_const s a)

/-- The time weight: `a` on `[-T-1, T+1]`, compactly supported. -/
def timeWeight (T : ℝ) (hT : 0 ≤ T) (a : ℝ) : ℝ :=
  (⟨T + 1, T + 2, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ)) a * a

theorem timeWeight_eq {T : ℝ} (hT : 0 ≤ T) {a : ℝ} (ha : |a| ≤ T + 1) : timeWeight T hT a = a := by
  unfold timeWeight
  rw [ContDiffBump.one_of_mem_closedBall _ (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ha), one_mul]

theorem contDiff_timeWeight {T : ℝ} (hT : 0 ≤ T) : ContDiff ℝ (⊤ : ℕ∞) (timeWeight T hT) :=
  (ContDiffBump.contDiff _).mul contDiff_id

theorem timeWeight_eq_zero {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (ha : T + 2 ≤ ‖a‖) :
    timeWeight T hT a = 0 := by
  unfold timeWeight
  rw [ContDiffBump.zero_of_le_dist _ (by rw [Real.dist_eq, sub_zero]; exact ha), zero_mul]

theorem exists_bound_timeWeight {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∃ Kh : ℝ, 0 ≤ Kh ∧ ∀ i ≤ n, ∀ a, ‖iteratedFDeriv ℝ i (timeWeight T hT) a‖ ≤ Kh := by
  have hb : IsBoundedContDiff n (timeWeight T hT) :=
    isBoundedContDiff_of_compact_support (contDiff_timeWeight hT) (timeWeight_eq_zero hT) n
  clear hb
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := (isBoundedContDiff_of_compact_support (contDiff_timeWeight hT)
      (timeWeight_eq_zero hT) 0).2 0 le_rfl
    exact ⟨max C 0, le_max_right _ _, fun i hi a => by
      obtain rfl : i = 0 := by omega
      exact (hC a).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    obtain ⟨C, hC⟩ := (isBoundedContDiff_of_compact_support (contDiff_timeWeight hT)
      (timeWeight_eq_zero hT) (n + 1)).2 (n + 1) le_rfl
    refine ⟨max B C, hB0.trans (le_max_left _ _), fun i hi a => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hB i (by omega) a).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := by omega
      exact (hC a).trans (le_max_right _ _)

end

end MathlibExt.Analysis.ODE.FlowTimeLift
