/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/-!
# Exit Time from a Cube for a Conformal Geodesic Flow (AH66S, rung R4b)

For the geodesic flow `φ` of `g = e^{2μ} I` (`conformalGeodesicFlow`, AH66G) and the open cube
`Q_L = (-L/2, L/2)^d`, the exit time of `q = (x, v)` is
`τ(q) = inf {t ≥ 0 | x(t) ∉ Q_L}`.

## Main results
* `conformalGeodesicFlow_flip`: time reversal, `φ_t q = σ (φ_{-t} (σ q))` with
  `σ (x, v) = (x, -v)`, so backward exit times are forward exit times of `σ q`.
* `IsNonTrapping L T`: an explicit hypothesis, every unit-shell trajectory starting in the closed
  cube leaves the open cube by time `T`.
* Under it, for `x ∈ Q_L` on the unit shell: `0 < τ ≤ T` (`exitTime_pos`, `exitTime_le`),
  the trajectory stays in `Q_L` before `τ` (`mem_openCube_of_lt_exitTime`) and sits on the
  boundary of `Q_L` at `τ` (`exitTime_mem_frontier`).
* `isNonTrapping_flat`: for `μ = 0` and `R ≥ √d · L`, the flow is non-trapping with `T = √d · L`
  (straight lines leave the cube within its diameter).

## Scope
No convexity is assumed or proved, so `τ` need not be continuous. Non-trapping is a hypothesis
for curved `μ`, verified here only for the flat metric.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

variable {d : ℕ}

/-- The open cube `(-L/2, L/2)^d`. -/
def openCube (d : ℕ) (L : ℝ) : Set (Ed d) := {x | ∀ i, |x i| < L / 2}

lemma isOpen_openCube (L : ℝ) : IsOpen (openCube d L) := by
  have : openCube d L = ⋂ i, {x : Ed d | |x i| < L / 2} := by ext; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).abs continuous_const

/-- Velocity flip `σ (x, v) = (x, -v)`. -/
def velFlip (q : Phase d) : Phase d := (q.1, -q.2)

@[simp] lemma velFlip_velFlip (q : Phase d) : velFlip (velFlip q) = q := by simp [velFlip]

lemma conformalSpray_velFlip (μ : Ed d → ℝ) (q : Phase d) :
    conformalSpray μ (velFlip q) = -velFlip (conformalSpray μ q) := by
  simp [conformalSpray, velFlip]

lemma conformalEnergy_velFlip (μ : Ed d → ℝ) (q : Phase d) :
    conformalEnergy μ (velFlip q) = conformalEnergy μ q := by
  simp [conformalEnergy, velFlip]

lemma cutoffField_velFlip (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) :
    cutoffField μ hR (velFlip q) = -velFlip (cutoffField μ hR q) := by
  simp only [cutoffField, conformalEnergy_velFlip, conformalSpray_velFlip]
  simp [velFlip, smul_neg]

section Flow

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Time reversal:** `φ_t q = σ (φ_{-t} (σ q))`. -/
theorem conformalGeodesicFlow_flip (t : ℝ) (q : Phase d) :
    conformalGeodesicFlow hμ hR t q =
      velFlip (conformalGeodesicFlow hμ hR (-t) (velFlip q)) := by
  have hb := cutoffField_bounds hμ hR
  set γ : ℝ → Phase d := fun s => velFlip (conformalGeodesicFlow hμ hR (-s) (velFlip q))
  have hσ : ∀ p : Phase d, velFlip p = (ContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ (Ed d)) (-ContinuousLinearMap.id ℝ (Ed d))) p := fun _ => rfl
  have hd : ∀ s, HasDerivAt γ (cutoffField μ hR (γ s)) s := fun s => by
    have h1 := (conformalGeodesicFlow_hasDerivAt hμ hR (velFlip q) (-s)).scomp s
      (hasDerivAt_neg s)
    have h2 := (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (Ed d))
      (-ContinuousLinearMap.id ℝ (Ed d))).hasFDerivAt.comp_hasDerivAt s h1
    have hγ : γ = (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (Ed d))
        (-ContinuousLinearMap.id ℝ (Ed d))) ∘
          ((fun s => conformalGeodesicFlow hμ hR s (velFlip q)) ∘ Neg.neg) := by
      funext s; simp [γ, hσ]
    rw [hγ]
    refine h2.congr_deriv ?_
    change _ = cutoffField μ hR (velFlip (conformalGeodesicFlow hμ hR (-s) (velFlip q)))
    rw [cutoffField_velFlip, ← hσ]
    simp [velFlip]
  have h := odeGlobalFlow_unique hb.choose_spec.choose_spec.1 hb.choose_spec.choose_spec.2
    (x := q) (γ := γ) (by simp [γ, conformalGeodesicFlow_zero]) hd t
  exact h.symm

/-- **Exit time** from the open cube: `τ(q) = inf {t ≥ 0 | x(t) ∉ Q_L}` (`0` if never). -/
noncomputable def exitTime (L : ℝ) (q : Phase d) : ℝ :=
  sInf {t | 0 ≤ t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L}

/-- **Non-trapping** (hypothesis): every unit-speed trajectory starting in the closed cube leaves
the open cube by time `T`. -/
def IsNonTrapping (L T : ℝ) : Prop :=
  ∀ q : Phase d, q.1 ∈ closure (openCube d L) → conformalEnergy μ q = 1 →
    ∃ t ∈ Icc 0 T, (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L

lemma continuous_flow_fst (q : Phase d) :
    Continuous fun t => (conformalGeodesicFlow hμ hR t q).1 :=
  continuous_fst.comp (continuous_iff_continuousAt.2 fun t =>
    (conformalGeodesicFlow_hasDerivAt hμ hR q t).continuousAt)

lemma isClosed_exitSet (L : ℝ) (q : Phase d) :
    IsClosed {t | 0 ≤ t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L} :=
  (isClosed_le continuous_const continuous_id).inter
    ((isOpen_openCube L).isClosed_compl.preimage (continuous_flow_fst hμ hR q))

variable {L T : ℝ}

lemma bddBelow_exitSet (q : Phase d) :
    BddBelow {t | 0 ≤ t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L} :=
  ⟨0, fun _ hs => hs.1⟩

lemma exitTime_mem (hNT : IsNonTrapping hμ hR L T) {q : Phase d}
    (hq : q.1 ∈ closure (openCube d L)) (hE : conformalEnergy μ q = 1) :
    0 ≤ exitTime hμ hR L q ∧ (conformalGeodesicFlow hμ hR (exitTime hμ hR L q) q).1 ∉
      openCube d L := by
  obtain ⟨t, ht, hout⟩ := hNT q hq hE
  exact (isClosed_exitSet hμ hR L q).csInf_mem ⟨t, ht.1, hout⟩ (bddBelow_exitSet hμ hR q)

lemma exitTime_le (hNT : IsNonTrapping hμ hR L T) {q : Phase d}
    (hq : q.1 ∈ closure (openCube d L)) (hE : conformalEnergy μ q = 1) :
    exitTime hμ hR L q ≤ T := by
  obtain ⟨t, ht, hout⟩ := hNT q hq hE
  exact (csInf_le (bddBelow_exitSet hμ hR q) ⟨ht.1, hout⟩).trans ht.2

lemma exitTime_pos (hNT : IsNonTrapping hμ hR L T) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : conformalEnergy μ q = 1) :
    0 < exitTime hμ hR L q := by
  obtain ⟨h0, hout⟩ := exitTime_mem hμ hR hNT (subset_closure hq) hE
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, conformalGeodesicFlow_zero] at hout
    exact absurd hq hout

lemma mem_openCube_of_lt_exitTime {q : Phase d} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < exitTime hμ hR L q) : (conformalGeodesicFlow hμ hR t q).1 ∈ openCube d L := by
  by_contra hout
  exact absurd (csInf_le (bddBelow_exitSet hμ hR q) ⟨ht0, hout⟩) (not_le.2 ht)

/-- At the exit time the trajectory is on the boundary of the cube. -/
lemma exitTime_mem_frontier (hNT : IsNonTrapping hμ hR L T) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : conformalEnergy μ q = 1) :
    (conformalGeodesicFlow hμ hR (exitTime hμ hR L q) q).1 ∈ frontier (openCube d L) := by
  set τ := exitTime hμ hR L q
  have hτ := exitTime_pos hμ hR hNT hq hE
  have hout := (exitTime_mem hμ hR hNT (subset_closure hq) hE).2
  rw [(isOpen_openCube L).frontier_eq]
  refine ⟨?_, hout⟩
  have hc := (continuous_flow_fst hμ hR q).continuousWithinAt (s := Ico 0 τ) (x := τ)
  have hne : (𝓝[Ico 0 τ] τ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (show (0 : ℝ) ≠ τ from hτ.ne)]
    exact ⟨hτ.le, le_rfl⟩
  refine mem_closure_of_tendsto hc ?_
  exact eventually_mem_nhdsWithin.mono fun t ht => mem_openCube_of_lt_exitTime hμ hR ht.1 ht.2

end Flow

/-! ## Flat witness -/

lemma closure_openCube_subset (L : ℝ) :
    closure (openCube d L) ⊆ {x : Ed d | ∀ i, |x i| ≤ L / 2} := by
  refine closure_minimal (fun y hy i => (hy i).le) ?_
  have : {x : Ed d | ∀ i, |x i| ≤ L / 2} = ⋂ i, {x : Ed d | |x i| ≤ L / 2} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).abs continuous_const

lemma norm_le_of_mem_closure_openCube (hd : 0 < d) {L : ℝ} {x : Ed d}
    (hx : x ∈ closure (openCube d L)) : ‖x‖ ≤ Real.sqrt d * (L / 2) := by
  have hb := closure_openCube_subset L hx
  have hL : 0 ≤ L / 2 := (abs_nonneg _).trans (hb ⟨0, hd⟩)
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, (L / 2) ^ 2) := by
        gcongr with i
        rw [Real.norm_eq_abs]
        exact hb i
    _ = Real.sqrt d * (L / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]

lemma norm_lt_of_mem_openCube (hd : 0 < d) {L : ℝ} {x : Ed d} (hx : x ∈ openCube d L) :
    ‖x‖ < Real.sqrt d * (L / 2) := by
  have hL : 0 ≤ L / 2 := (abs_nonneg _).trans (hx ⟨0, hd⟩).le
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) < Real.sqrt (∑ _i : Fin d, (L / 2) ^ 2) := by
        apply Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
        refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_lt_pow_left₀ (hx i) (abs_nonneg _) two_ne_zero
    _ = Real.sqrt d * (L / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]

/-- **Flat witness:** for `μ = 0`, `d ≥ 1` and `R ≥ 3√d L / 2`, every unit-speed straight line
from the closed cube leaves the open cube by time `√d L`. -/
theorem isNonTrapping_flat (hd : 0 < d) {L R : ℝ} (hR : 0 < R)
    (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    IsNonTrapping (d := d) contDiff_zero_fun hR L (Real.sqrt d * L) := by
  intro q hq hE
  have hv : ‖q.2‖ = 1 := by
    have : ‖q.2‖ ^ 2 = 1 := by simpa [conformalEnergy] using hE
    have h0 := norm_nonneg q.2
    nlinarith
  have hx := norm_le_of_mem_closure_openCube hd hq
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (closure_openCube_subset L hq ⟨0, hd⟩); linarith
  have hs0 : 0 ≤ Real.sqrt d * L := mul_nonneg (Real.sqrt_nonneg _) hL
  have hline : ∀ s ∈ Icc 0 (Real.sqrt d * L), ‖q.1 + s • q.2‖ ≤ R := fun s hs => by
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + ‖s • q.2‖ := norm_add_le _ _
      _ = ‖q.1‖ + s := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.1]
      _ ≤ Real.sqrt d * (L / 2) + Real.sqrt d * L := add_le_add hx hs.2
      _ = 3 * Real.sqrt d * L / 2 := by ring
      _ ≤ R := hRL
  refine ⟨Real.sqrt d * L, ⟨hs0, le_rfl⟩, fun hin => ?_⟩
  have hflat := conformalGeodesicFlow_flat (x := q.1) (v := q.2) hR hv hline
    (Real.sqrt d * L) ⟨hs0, le_rfl⟩
  rw [show ((q.1, q.2) : Phase d) = q from rfl] at hflat
  rw [hflat] at hin
  have hlt := norm_lt_of_mem_openCube hd hin
  have hge : Real.sqrt d * L - ‖q.1‖ ≤ ‖q.1 + (Real.sqrt d * L) • q.2‖ := by
    have := norm_sub_norm_le ((Real.sqrt d * L) • q.2) (-q.1)
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs0, norm_neg, sub_neg_eq_add,
      add_comm] at this
    exact this
  linarith

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
