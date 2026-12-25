/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Degree-2 step of curved 3D tensor tomography, CONDITIONAL on named mode hypotheses
(AH84, rung 5a)

For `g = e^{2μ} δ` on a convex domain `Ω ⊆ ℝ³` with `K ≤ 0`, Paternain–Salo–Uhlmann
(Math. Ann. 2015, arXiv:1404.7009) show: if `u = 0` on `∂SM` and `X u` has degree `2` in the
velocity, then `u` has degree `≤ 1`. Their proof splits `u` into fibre spherical harmonics
`u = Σ_k u_k`, writes `X = X₊ + X₋` (`X₊ : Ω_k → Ω_{k+1}`, `X₋ : Ω_k → Ω_{k-1}`), and uses
Lemma 5.1/5.3 (`n = 3`, `K ≤ 0`): `‖X₋ u_k‖² ≤ (1 + 1/((k+1)²(2k-1))) ‖X₊ u_k‖²` for `k ≥ 2`.

Neither Mathlib nor this repository has fibre spherical harmonics yet, so this file proves the
**assembly** from five named hypotheses about a family of fibre projections `proj k`
(intended: the orthogonal projection onto degree-`k` spherical harmonics on every sphere
`|ξ| = r` of every fibre). The conclusion `FibreDegreeLE 1 u Ω` does not mention `proj`.

## Named hypotheses (to be discharged; NOT proved here)
* `ModeDegree`: a continuous function has fibre degree `≤ m` over `Ω` iff its modes `k > m`
  vanish there (harmonics library).
* `ModeSplitX`: mode `j` of `X u` is `X₊ u_{j-1} + X₋ u_{j+1}` (harmonics library).
* `ModeRegular`: `X₊ u_k` is continuous and compactly supported (harmonics library).
* `ModeDecay`: `‖X₊ u_k‖ → 0` (harmonics library).
* `ModeEstimate`: PSU Lemma 5.1 for `n = 3` under `K ≤ 0` (mode estimates).
* `ModeInjective`: under `K ≤ 0`, `X₊ u_k = 0` with `u = 0` on the boundary forces `u_k = 0`,
  `k ≥ 2` (PSU Lemma 11.1(a); mode estimates).

## Main result
* `degree_le_one_of_geoX_degree_two` (conditional on the six hypotheses above).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set Filter Topology

/-- `g` has degree `≤ m` in the velocity over `Ω`: on every sphere `|ξ|² = r` over `x ∈ Ω`
it agrees with a polynomial of total degree `≤ m`. -/
def FibreDegreeLE (m : ℕ) (g : Phase 3 → ℝ) (Ω : Set (Ed 3)) : Prop :=
  ∀ x ∈ Ω, ∀ r : ℝ, ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ m ∧
    ∀ ξ : Ed 3, nsq ξ = r → g (x, ξ) = MvPolynomial.eval (fun i => ξ i) P

/-- The boundary class of the Pestov identity (`pestov_integrated_convex`), with support in a
velocity annulus: `u = 0` for `‖ξ‖ < a`, some `a > 0`. The annulus condition makes every fibre
mode of `u` again `C³` (modes of a `C³` function are in general not `C³` at `ξ = 0`); the rung 4
solution operator produces such `u` (it is `Cⁿ` whenever the datum is). `C³`, not `C²`: the mode
Pestov identity `pestov_mode` uses the third-order commutator `comm_lapV_geoX`. -/
def PestovAdmissible (Ω : Set (Ed 3)) (u : Phase 3 → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧ HasCompactSupport u ∧ (∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) ∧
    ∃ a > 0, ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0

/-- Liouville-weighted `L²` norm squared over `Ω × ℝ³`, with the cone weight `|ξ|²` (on the
sphere `|ξ| = r` the cone operators `X`, `∇ᵥ` are `r` times their unit-sphere versions, so
`∫ e^{3μ}|ξ|² g²` is the cone form of the `L²(SM)` norm of a degree-raising image `g = X u`). -/
def wNormSq (μ : Ed 3 → ℝ) (Ω : Set (Ed 3)) (g : Phase 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * g p ^ 2

/-- `X₊ u_k`: mode `k + 1` of `X` applied to mode `k`. -/
def modeXplus (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (k : ℕ)
    (u : Phase 3 → ℝ) : Phase 3 → ℝ :=
  proj (k + 1) (geoX μ (proj k u))

/-- `X₋ u_k`: mode `k - 1` of `X` applied to mode `k` (for `k ≥ 1`). -/
def modeXminus (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (k : ℕ)
    (u : Phase 3 → ℝ) : Phase 3 → ℝ :=
  proj (k - 1) (geoX μ (proj k u))

/-- The PSU constant `D₃(k)² = 1 + 1/((k+1)²(2k-1))` (Lemma 5.3, (5.4)). -/
def psuConst (k : ℕ) : ℝ := 1 + 1 / (((k : ℝ) + 1) ^ 2 * (2 * k - 1))

/-- **Hypothesis (harmonics library).** Fibre degree is read off the modes. -/
def ModeDegree (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) : Prop :=
  ∀ g : Phase 3 → ℝ, Continuous g → ∀ m : ℕ,
    (FibreDegreeLE m g Ω ↔ ∀ k, m < k → ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), proj k g p = 0)

/-- **Hypothesis (harmonics library).** `X` maps degree `k` to degrees `k ± 1`, and the mode
sum commutes with `X`: mode `j + 1` of `X u` is `X₊ u_j + X₋ u_{j+2}`. -/
def ModeSplitX (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    Prop :=
  ∀ u, PestovAdmissible Ω u → ∀ j : ℕ, ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)),
    proj (j + 1) (geoX μ u) p = modeXplus μ proj j u p + modeXminus μ proj (j + 2) u p

/-- **Hypothesis (harmonics library).** `X₊ u_k` is continuous and compactly supported. -/
def ModeRegular (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    Prop :=
  ∀ u, PestovAdmissible Ω u → ∀ k : ℕ,
    Continuous (modeXplus μ proj k u) ∧ HasCompactSupport (modeXplus μ proj k u)

/-- **Hypothesis (harmonics library).** `‖X₊ u_k‖² → 0`. -/
def ModeDecay (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    Prop :=
  ∀ u, PestovAdmissible Ω u →
    Tendsto (fun k => wNormSq μ Ω (modeXplus μ proj k u)) atTop (𝓝 0)

/-- **Hypothesis (mode estimates; PSU Lemma 5.1, `n = 3`).** Under `K ≤ 0`,
`‖X₋ u_k‖² ≤ (1 + 1/((k+1)²(2k-1))) ‖X₊ u_k‖²` for `k ≥ 2`. -/
def ModeEstimate (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    Prop :=
  (∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0) →
    ∀ u, PestovAdmissible Ω u → ∀ k : ℕ, 2 ≤ k →
      wNormSq μ Ω (modeXminus μ proj k u) ≤ psuConst k * wNormSq μ Ω (modeXplus μ proj k u)

/-- **Hypothesis (mode estimates; PSU Lemma 11.1(a)).** Under `K ≤ 0`, `X₊ u_k = 0` on `Ω × ℝ³`
with `u = 0` on the boundary forces `u_k = 0` there, `k ≥ 2` (the range the assembly uses; the
curvature hypothesis and `k ≥ 2` are what the mode estimate `ModeEstimate` needs, E2). -/
def ModeInjective (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ) (Ω : Set (Ed 3)) :
    Prop :=
  (∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0) →
  ∀ u, PestovAdmissible Ω u → ∀ k : ℕ, 2 ≤ k →
    (∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), modeXplus μ proj k u p = 0) →
      ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), proj k u p = 0

lemma wNormSq_nonneg (μ : Ed 3 → ℝ) (Ω : Set (Ed 3)) (g : Phase 3 → ℝ) :
    0 ≤ wNormSq μ Ω g :=
  integral_nonneg fun p => mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => sq_nonneg (p.2 i))) (sq_nonneg _)

lemma wNormSq_congr {μ : Ed 3 → ℝ} {Ω : Set (Ed 3)} (hΩ : MeasurableSet Ω)
    {g h : Phase 3 → ℝ} (hgh : ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), g p = -h p) :
    wNormSq μ Ω g = wNormSq μ Ω h := by
  refine setIntegral_congr_fun (hΩ.prod MeasurableSet.univ) fun p hp => ?_
  simp only [hgh p hp, neg_sq]

/-- The weight `1 + 1/k` telescopes the PSU constants: `D₃(k)² ≤ w(k)/w(k+2)`. -/
lemma psuConst_le (k : ℕ) (hk : 2 ≤ k) :
    psuConst k ≤ (1 + 1 / (k : ℝ)) / (1 + 1 / ((k : ℝ) + 2)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 2 * k - 1 := by linarith
  have h1 : 0 < ((k : ℝ) + 1) ^ 2 * (2 * k - 1) := mul_pos (by positivity) h2
  have hk0 : (0 : ℝ) < k := by linarith
  rw [psuConst, le_div_iff₀ (by positivity), one_add_div h1.ne', one_add_div hk0.ne',
    one_add_div (by positivity : (k : ℝ) + 2 ≠ 0), div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hk0 h1, mul_pos (mul_pos hk0 hk0) hk0]

lemma wNormSq_eq_zero {μ : Ed 3 → ℝ} (hμ : Continuous μ) {Ω : Set (Ed 3)} (hΩ : IsOpen Ω)
    {g : Phase 3 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (h0 : wNormSq μ Ω g = 0) :
    ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), g p = 0 := by
  have hU : IsOpen (Ω ×ˢ (univ : Set (Ed 3))) := hΩ.prod isOpen_univ
  have hn : Continuous (fun p : Phase 3 => nsq p.2) := by
    simp only [nsq, Fin.sum_univ_three]
    exact (((contDiff_snd_apply' 0 (n := 0)).continuous.pow 2).add
      ((contDiff_snd_apply' 1 (n := 0)).continuous.pow 2)).add
      ((contDiff_snd_apply' 2 (n := 0)).continuous.pow 2)
  have hn0 : ∀ ξ : Ed 3, 0 ≤ nsq ξ := fun ξ => Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  set G : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * nsq p.2 * g p ^ 2 with hG
  have hGc : Continuous G :=
    ((Real.continuous_exp.comp (continuous_const.mul (hμ.comp continuous_fst))).mul hn).mul
      (hg.pow 2)
  have hGs : HasCompactSupport G := by
    have : G = fun p => Real.exp (3 * μ p.1) * nsq p.2 * (g p * g p) := by funext p; simp [hG, sq]
    rw [this]; exact (hgc.mul_right).mul_left
  have hae : G =ᵐ[volume.restrict (Ω ×ˢ univ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hn0 _)) (sq_nonneg _))
      (hGc.integrable_of_hasCompactSupport hGs).integrableOn).1 h0
  have hG0 : EqOn G 0 (Ω ×ˢ univ) :=
    Measure.eqOn_open_of_ae_eq hae hU hGc.continuousOn continuousOn_const
  have hz : ∀ p ∈ Ω ×ˢ (univ : Set (Ed 3)), nsq p.2 ≠ 0 → g p = 0 := fun p hp hξ => by
    have := (mul_eq_zero.mp (hG0 hp)).resolve_left (mul_ne_zero (Real.exp_pos _).ne' hξ)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  intro p hp
  by_cases hξ : nsq p.2 = 0
  · -- `ξ = 0`: approach along `t e₀`, where the weight is positive
    have h0' : p.2 = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p.2 i))).mp hξ
      ext i; exact pow_eq_zero_iff two_ne_zero |>.mp (hs i (Finset.mem_univ _))
    set e : Ed 3 := EuclideanSpace.single 0 1
    have hc : Continuous (fun t : ℝ => g (p.1, t • e)) :=
      hg.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
    have hlim : Tendsto (fun t : ℝ => g (p.1, t • e)) (𝓝[≠] 0) (𝓝 (g (p.1, (0 : ℝ) • e))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[≠] 0] fun t : ℝ => g (p.1, t • e) :=
      eventually_nhdsWithin_of_forall fun t ht => (hz (p.1, t • e) ⟨hp.1, mem_univ _⟩ (by
        simpa [e, nsq, PiLp.single_apply] using ht)).symm
    have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
    rw [zero_smul] at this
    rw [show p = (p.1, 0) from Prod.ext rfl h0']; exact this
  · exact hz p hp hξ

/-- **Degree-2 step of tensor tomography for `e^{2μ}δ`, `K ≤ 0` (CONDITIONAL).**
If `Ω` is open and convex, `u ∈ C²` is compactly supported with `u = 0` on `∂Ω × ℝ³` and for
`‖ξ‖ < a` (some `a > 0`), and
`X u` has fibre degree `≤ 2` over `Ω`, then `u` has fibre degree `≤ 1` over `Ω`,
**assuming** the six named mode hypotheses for some family of fibre projections `proj`. -/
theorem degree_le_one_of_geoX_degree_two {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ)
    (hDeg : ModeDegree proj Ω) (hSplit : ModeSplitX μ proj Ω) (hReg : ModeRegular μ proj Ω)
    (hDecay : ModeDecay μ proj Ω) (hEst : ModeEstimate μ proj Ω)
    (hInj : ModeInjective μ proj Ω)
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 3 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) (ha : ∃ a > 0, ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0)
    (hf : FibreDegreeLE 2 (geoX μ u) Ω) :
    FibreDegreeLE 1 u Ω := by
  have hA : PestovAdmissible Ω u := ⟨hu, hc, hb, ha⟩
  have hX : Continuous (geoX μ u) := (contDiff_geoX hμ (hu.of_le (by norm_num))).continuous
  have hf0 := (hDeg _ hX 2).1 hf
  set a : ℕ → ℝ := fun k => wNormSq μ Ω (modeXplus μ proj k u) with ha
  set w : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 2) with hw
  have hw1 : ∀ k, 1 ≤ w k := fun k => by
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    simp only [hw]; linarith
  -- `a k = ‖X₋ u_{k+2}‖² ≤ D(k+2)² a (k+2)` for `k ≥ 2`
  have hstep : ∀ k, 2 ≤ k → a k ≤ psuConst (k + 2) * a (k + 2) := by
    intro k hk
    have heq : a k = wNormSq μ Ω (modeXminus μ proj (k + 2) u) := by
      refine wNormSq_congr hΩo.measurableSet fun p hp => ?_
      have h1 := hSplit u hA k p hp
      rw [hf0 (k + 1) (by omega) p hp] at h1
      linarith
    rw [heq]; exact hEst hK u hA (k + 2) (by omega)
  -- `b k = a k / w k` is nondecreasing along `k, k+2, ...`
  set b : ℕ → ℝ := fun k => a k / w k with hb'
  have hmono : ∀ k, 2 ≤ k → b k ≤ b (k + 2) := by
    intro k hk
    have hle := psuConst_le (k + 2) (by omega)
    have hw0 : ∀ j, 0 < w j := fun j => lt_of_lt_of_le one_pos (hw1 j)
    have ha2 : 0 ≤ a (k + 2) := wNormSq_nonneg _ _ _
    simp only [hb']
    rw [div_le_div_iff₀ (hw0 k) (hw0 (k + 2))]
    have hwk : w k = 1 + 1 / ((k + 2 : ℕ) : ℝ) := by simp [hw]
    have hwk2 : w (k + 2) = 1 + 1 / (((k + 2 : ℕ) : ℝ) + 2) := by simp [hw]
    have := mul_le_mul_of_nonneg_right hle ha2
    rw [← hwk, ← hwk2] at this
    calc a k * w (k + 2) ≤ psuConst (k + 2) * a (k + 2) * w (k + 2) :=
          mul_le_mul_of_nonneg_right (hstep k hk) (hw0 _).le
      _ ≤ w k / w (k + 2) * a (k + 2) * w (k + 2) :=
          mul_le_mul_of_nonneg_right this (hw0 _).le
      _ = a (k + 2) * w k := by field_simp [(hw0 (k + 2)).ne']
  have hiter : ∀ k, 2 ≤ k → ∀ J : ℕ, b k ≤ b (k + 2 * J) := by
    intro k hk J
    induction J with
    | zero => simp
    | succ J ih =>
      calc b k ≤ b (k + 2 * J) := ih
        _ ≤ b (k + 2 * J + 2) := hmono _ (by omega)
        _ = b (k + 2 * (J + 1)) := by ring_nf
  have hbt : ∀ k, Tendsto (fun J : ℕ => b (k + 2 * J)) atTop (𝓝 0) := by
    intro k
    have hsub : Tendsto (fun J : ℕ => k + 2 * J) atTop atTop :=
      tendsto_atTop_mono (fun J => by simp only [id]; omega) tendsto_id
    have ha0 := (hDecay u hA).comp hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha0 (fun J => ?_)
      (fun J => ?_)
    · exact div_nonneg (wNormSq_nonneg _ _ _) (zero_le_one.trans (hw1 _))
    · exact div_le_self (wNormSq_nonneg _ _ _) (hw1 _)
  have ha0 : ∀ k, 2 ≤ k → a k = 0 := by
    intro k hk
    have hbk : b k ≤ 0 := ge_of_tendsto (hbt k) (Filter.Eventually.of_forall (hiter k hk))
    have hpos : 0 < w k := lt_of_lt_of_le one_pos (hw1 k)
    have : a k ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hbk hpos.le
      simpa [hb', div_mul_cancel₀ _ hpos.ne'] using this
    exact le_antisymm this (wNormSq_nonneg _ _ _)
  refine (hDeg u hu.continuous 1).2 fun k hk p hp => ?_
  have hXp := wNormSq_eq_zero hμ.continuous hΩo (hReg u hA k).1 (hReg u hA k).2
    (ha0 k (by omega))
  exact hInj hK u hA k (by omega) hXp p hp

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
