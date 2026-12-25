/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
public import MathlibExt.Analysis.Scattering.ConformalExitTime3D

/-!
# Exit Times for the Geodesic Flow of a General Metric (AH66H, rung G3)

For the Hamiltonian flow `hamFlow` of a smooth Hamiltonian that is even in the momentum,
`H(x, -ξ) = H(x, ξ)` (in particular the geodesic Hamiltonian `½ ⟨ξ, G(x) ξ⟩` of a general
metric), and the open cube `Q_L = (-L/2, L/2)^d`:

## Main results
* `hamFlow_flip`: time reversal `φ_t q = σ (φ_{-t} (σ q))` with `σ (x, ξ) = (x, -ξ)`.
* `hamExitTime`, `IsNonTrappingBandH` (every trajectory with energy in `[a, b]` starting in the
  open cube leaves it), and the exit-time lemmas: `hamExitTime_mem`, `hamExitTime_pos`,
  `mem_openCube_of_lt_hamExitTime`, `hamExitTime_mem_frontier`.
* `exists_backward_entry_ham`: under band non-trapping, every point of `Q_L × band` entered
  through the boundary at some time `τ > 0` ago and stayed inside since (the input of the
  Santaló flow-box cover).
* Metric layer: `metricHam_velFlip`, `metricFlow_flat_band` (straight lines `(x + t ξ, ξ)` on the
  whole band) and the flat witness `isNonTrappingBandH_flat`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-! ## Time reversal -/

/-- The flip `σ` as a continuous linear map. -/
noncomputable def velFlipCLM (d : ℕ) : Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (Ed d)) (-ContinuousLinearMap.id ℝ (Ed d))

lemma velFlipCLM_apply (q : Phase d) : velFlipCLM d q = velFlip q := rfl

/-- If `H ∘ σ = H`, then `DH(σ q) = DH(q) ∘ σ`. -/
lemma fderiv_velFlip_of_even {H : Phase d → ℝ} (hEven : ∀ q, H (velFlip q) = H q)
    (hHd : Differentiable ℝ H) (q : Phase d) :
    fderiv ℝ H (velFlip q) = (fderiv ℝ H q).comp (velFlipCLM d) := by
  have h1 := (hHd (velFlipCLM d (velFlip q))).hasFDerivAt.comp (velFlip q)
    (velFlipCLM d).hasFDerivAt
  have hfun : H ∘ ⇑(velFlipCLM d) = H := funext fun p => by
    simp only [Function.comp_apply, velFlipCLM_apply, hEven]
  rw [hfun] at h1
  rw [h1.fderiv, velFlipCLM_apply, velFlip_velFlip]

lemma hamField_velFlip {H : Phase d → ℝ} (hEven : ∀ q, H (velFlip q) = H q)
    (hHd : Differentiable ℝ H) (q : Phase d) :
    hamField H (velFlip q) = -velFlip (hamField H q) := by
  have hD := fderiv_velFlip_of_even hEven hHd q
  have hm : momGrad H (velFlip q) = -momGrad H q := by
    refine ext_inner_right ℝ fun b => ?_
    rw [inner_momGrad, inner_neg_left, inner_momGrad, hD]
    simp [velFlipCLM, ← map_neg]
  have hp : posGrad H (velFlip q) = posGrad H q := by
    refine ext_inner_right ℝ fun a => ?_
    rw [inner_posGrad, inner_posGrad, hD]
    simp [velFlipCLM]
  rw [hamField, hamField, hm, hp]
  simp [velFlip]

lemma hamCutoffField_velFlip {H : Phase d → ℝ} (hEven : ∀ q, H (velFlip q) = H q)
    (hHd : Differentiable ℝ H) {R : ℝ} (hR : 0 < R) (q : Phase d) :
    hamCutoffField H hR (velFlip q) = -velFlip (hamCutoffField H hR q) := by
  simp only [hamCutoffField, hEven, hamField_velFlip hEven hHd]
  simp [velFlip, smul_neg]

section Flow

variable {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
  (hc : IsCoerciveOn H R) (hEven : ∀ q, H (velFlip q) = H q)

include hEven in
/-- **Time reversal:** `φ_t q = σ (φ_{-t} (σ q))`. -/
theorem hamFlow_flip (t : ℝ) (q : Phase d) :
    hamFlow hH hR hc t q = velFlip (hamFlow hH hR hc (-t) (velFlip q)) := by
  have hHd : Differentiable ℝ H := hH.differentiable (by simp)
  set γ : ℝ → Phase d := fun s => velFlip (hamFlow hH hR hc (-s) (velFlip q))
  have hd : ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s := fun s => by
    have h1 := (hamFlow_hasDerivAt hH hR hc (velFlip q) (-s)).scomp s (hasDerivAt_neg s)
    have h2 := (velFlipCLM d).hasFDerivAt.comp_hasDerivAt s h1
    have hγ : γ = (velFlipCLM d) ∘ ((fun s => hamFlow hH hR hc s (velFlip q)) ∘ Neg.neg) := by
      funext s; simp [γ, velFlipCLM_apply]
    rw [hγ]
    refine h2.congr_deriv ?_
    change _ = hamCutoffField H hR (velFlip (hamFlow hH hR hc (-s) (velFlip q)))
    rw [hamCutoffField_velFlip hEven hHd]
    ext <;> simp [velFlip, velFlipCLM]
  exact (hamFlow_unique hH hR hc (γ := γ) (by simp [γ, hamFlow_zero]) hd t).symm

/-! ## Exit time from the cube -/

/-- **Exit time** from the open cube: `τ(q) = inf {t ≥ 0 | x(t) ∉ Q_L}` (`0` if never). -/
noncomputable def hamExitTime (L : ℝ) (q : Phase d) : ℝ :=
  sInf {t | 0 ≤ t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L}

/-- **Non-trapping in an energy band** (hypothesis): every trajectory with energy in `[a, b]`
starting in the open cube leaves it at some time `t ≥ 0`. -/
def IsNonTrappingBandH (L a b : ℝ) : Prop :=
  ∀ q : Phase d, q.1 ∈ openCube d L → H q ∈ Icc a b →
    ∃ t, 0 ≤ t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L

lemma continuous_hamFlow_fst (q : Phase d) : Continuous fun t => (hamFlow hH hR hc t q).1 :=
  continuous_fst.comp (continuous_iff_continuousAt.2 fun t =>
    (hamFlow_hasDerivAt hH hR hc q t).continuousAt)

lemma isClosed_hamExitSet (L : ℝ) (q : Phase d) :
    IsClosed {t | 0 ≤ t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L} :=
  (isClosed_le continuous_const continuous_id).inter
    ((isOpen_openCube L).isClosed_compl.preimage (continuous_hamFlow_fst hH hR hc q))

lemma bddBelow_hamExitSet (L : ℝ) (q : Phase d) :
    BddBelow {t | 0 ≤ t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L} :=
  ⟨0, fun _ hs => hs.1⟩

variable {L a b : ℝ}

lemma hamExitTime_mem (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : H q ∈ Icc a b) :
    0 ≤ hamExitTime hH hR hc L q ∧ (hamFlow hH hR hc (hamExitTime hH hR hc L q) q).1 ∉
      openCube d L := by
  obtain ⟨t, ht, hout⟩ := hNT q hq hE
  exact (isClosed_hamExitSet hH hR hc L q).csInf_mem ⟨t, ht, hout⟩
    (bddBelow_hamExitSet hH hR hc L q)

lemma hamExitTime_pos (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : H q ∈ Icc a b) : 0 < hamExitTime hH hR hc L q := by
  obtain ⟨h0, hout⟩ := hamExitTime_mem hH hR hc hNT hq hE
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, hamFlow_zero] at hout
    exact absurd hq hout

lemma mem_openCube_of_lt_hamExitTime {q : Phase d} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < hamExitTime hH hR hc L q) : (hamFlow hH hR hc t q).1 ∈ openCube d L := by
  by_contra hout
  exact absurd (csInf_le (bddBelow_hamExitSet hH hR hc L q) ⟨ht0, hout⟩) (not_le.2 ht)

lemma hamExitTime_mem_frontier (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : H q ∈ Icc a b) :
    (hamFlow hH hR hc (hamExitTime hH hR hc L q) q).1 ∈ frontier (openCube d L) := by
  set τ := hamExitTime hH hR hc L q
  have hτ := hamExitTime_pos hH hR hc hNT hq hE
  have hout := (hamExitTime_mem hH hR hc hNT hq hE).2
  rw [(isOpen_openCube L).frontier_eq]
  refine ⟨?_, hout⟩
  have hc' := (continuous_hamFlow_fst hH hR hc q).continuousWithinAt (s := Ico 0 τ) (x := τ)
  have hne : (𝓝[Ico 0 τ] τ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (show (0 : ℝ) ≠ τ from hτ.ne)]
    exact ⟨hτ.le, le_rfl⟩
  exact mem_closure_of_tendsto hc'
    (eventually_mem_nhdsWithin.mono fun t ht => mem_openCube_of_lt_hamExitTime hH hR hc ht.1 ht.2)

include hEven in
/-- **Backward entry:** under band non-trapping, every point of `Q_L × [a, b]` came in through the
boundary at a time `τ > 0` ago and stayed inside since. -/
theorem exists_backward_entry_ham (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q.1 ∈ openCube d L) (hE : H q ∈ Icc a b) : ∃ τ, 0 < τ ∧
      (hamFlow hH hR hc (-τ) q).1 ∈ frontier (openCube d L) ∧
      ∀ u ∈ Ioc 0 τ, (hamFlow hH hR hc u (hamFlow hH hR hc (-τ) q)).1 ∈ openCube d L := by
  set σq := velFlip q
  have hσE : H σq ∈ Icc a b := by rw [hEven]; exact hE
  set τ := hamExitTime hH hR hc L σq
  have hτ := hamExitTime_pos hH hR hc hNT (q := σq) hq hσE
  have hflip : ∀ u, hamFlow hH hR hc (-u) q = velFlip (hamFlow hH hR hc u σq) := fun u => by
    rw [hamFlow_flip hH hR hc hEven (-u) q, neg_neg]
  have hback : ∀ u, hamFlow hH hR hc u (hamFlow hH hR hc (-τ) q) =
      velFlip (hamFlow hH hR hc (τ - u) σq) := fun u => by
    rw [← hamFlow_add, show u + -τ = -(τ - u) by ring, hflip]
  refine ⟨τ, hτ, ?_, fun u hu => ?_⟩
  · rw [hflip]
    exact hamExitTime_mem_frontier hH hR hc hNT (q := σq) hq hσE
  · rw [hback]
    exact mem_openCube_of_lt_hamExitTime hH hR hc (by linarith [hu.2]) (by linarith [hu.1])

end Flow

/-! ## The metric layer -/

lemma metricHam_velFlip (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) :
    metricHam G (velFlip q) = metricHam G q := by
  simp [metricHam, velFlip]

/-- **Flat witness on the whole band:** for `G = I` and `½ |ξ|² ∈ [3/8, 5/8]`, the flow is the
straight line `(x + t ξ, ξ)` as long as the line stays in `closedBall 0 R`. -/
theorem metricFlow_flat_band {R : ℝ} (hR : 0 < R) {x ξ : Ed d}
    (hξ : metricHam (flatCometric d) (x, ξ) ∈ Icc (3 / 8 : ℝ) (5 / 8)) {T : ℝ}
    (hline : ∀ s ∈ Icc 0 T, ‖x + s • ξ‖ ≤ R) :
    ∀ s ∈ Icc 0 T, metricFlow (isCometric_flat d) hR s (x, ξ) = (x + s • ξ, ξ) := by
  intro s hs
  refine (hamFlow_eq_of_hamilton _ hR _ hξ (γ := fun s => (x + s • ξ, ξ)) (by simp)
    (fun s hs => ⟨hline s hs, ?_⟩) s hs).symm
  have hfield : hamField (metricHam (flatCometric d)) (x + s • ξ, ξ) = (ξ, 0) := by
    simp [hamField, momGrad_metricHam (isCometric_flat d), posGrad_flat, flatCometric]
  rw [hfield]
  exact ((hasDerivAt_id s).smul_const ξ |>.const_add x).prodMk (hasDerivAt_const s ξ)
    |>.congr_deriv (by simp)

/-- **Flat non-trapping witness:** for `G = I`, `d ≥ 1` and `R ≥ 3√d L / 2`, every trajectory
with energy in `[3/8, 5/8]` starting in the open cube leaves it. -/
theorem isNonTrappingBandH_flat (hd : 0 < d) {L R : ℝ} (hR : 0 < R)
    (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    IsNonTrappingBandH (contDiff_metricHam (isCometric_flat d).smooth) hR
      (isCoerciveOn_metricHam (isCometric_flat d) R) L (3 / 8) (5 / 8) := by
  intro q hq hE
  have hn : 0 < ‖q.2‖ := by
    rw [metricHam_flat] at hE
    by_contra h
    have : ‖q.2‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this] at hE; norm_num at hE
  have hx := norm_lt_of_mem_openCube hd hq
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (hq ⟨0, hd⟩).le; linarith
  set T := Real.sqrt d * L / ‖q.2‖
  have hT0 : 0 ≤ T := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) hn.le
  have hTn : T * ‖q.2‖ = Real.sqrt d * L := div_mul_cancel₀ _ hn.ne'
  have hline : ∀ s ∈ Icc 0 T, ‖q.1 + s • q.2‖ ≤ R := fun s hs => by
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + ‖s • q.2‖ := norm_add_le _ _
      _ = ‖q.1‖ + s * ‖q.2‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
      _ ≤ Real.sqrt d * (L / 2) + T * ‖q.2‖ :=
          add_le_add hx.le (mul_le_mul_of_nonneg_right hs.2 hn.le)
      _ = 3 * Real.sqrt d * L / 2 := by rw [hTn]; ring
      _ ≤ R := hRL
  refine ⟨T, hT0, fun hin => ?_⟩
  have hflat := metricFlow_flat_band hR (x := q.1) (ξ := q.2) hE hline T ⟨hT0, le_rfl⟩
  change (metricFlow (isCometric_flat d) hR T q).1 ∈ openCube d L at hin
  rw [show ((q.1, q.2) : Phase d) = q from rfl] at hflat
  rw [hflat] at hin
  have hlt := norm_lt_of_mem_openCube hd hin
  have hge : Real.sqrt d * L - ‖q.1‖ ≤ ‖q.1 + T • q.2‖ := by
    have := norm_sub_norm_le (T • q.2) (-q.1)
    rw [norm_smul, Real.norm_of_nonneg hT0, hTn, norm_neg, sub_neg_eq_add, add_comm] at this
    exact this
  have hsd : 0 ≤ Real.sqrt d * L := mul_nonneg (Real.sqrt_nonneg _) hL
  linarith

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
