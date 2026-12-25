/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeIdentity3D

/-!
# Mode estimate `‖X₋u_k‖² ≤ D₃(k)² ‖X₊u_k‖²` under `K ≤ 0` (AH84, rung 5, E1)

Paternain–Salo–Uhlmann (Math. Ann. 2015, arXiv:1404.7009), Lemma 5.3 / (5.4) for `n = 3`, with
boundary (`u = 0` on `∂SM`), in the cone coordinates of `CurvedPestovTensorTomography3D`.
From the mode Pestov identity `pestov_mode`
`(2k+2)‖A‖² − 2k‖B‖² = ‖∇ₕw‖² − ∫ curvForm(∇ᵥw)`
(`A = X₊w`, `B = X₋w`, norms `e^{3μ}|ξ|²`-weighted)
and the lower bound `‖∇ₕw‖² ≥ (k+2)/(k+1) ‖A‖² + (k−1)/k ‖B‖²` (pointwise
`|∇ₕw − ∇ᵥ(A/(k+1) − B/k)|² ≥ 0`, integrated with `divV_hgrad_mode`, the eigen-relations
and orthogonality), `K ≤ 0` gives `‖B‖² ≤ psuConst k · ‖A‖²` with
`psuConst k = 1 + 1/((k+1)²(2k−1)) = k²(2k+3)/((k+1)²(2k−1))`, exactly PSU's `D₃(k)²`.

## Main results
* `integrable_pestovMode`: the integrand of `pestov_mode` is integrable on `Ω × ℝ³`.
* `mode_estimate`: `wNormSq μ Ω B ≤ psuConst k * wNormSq μ Ω A` for `k ≥ 1`, under the
  hypotheses of `pestov_mode` and `curvForm ≤ 0` on `ξ`-orthogonal pairs.
* `modeEstimate_of_inputs`: the rung-5 Prop `ModeEstimate μ proj Ω` from the named Prop
  `ModeEstimateInputs` (mode regularity, eigenvalues, `X u_k = X₊ u_k + X₋ u_k`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set

lemma integrable_pestovMode {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3))
    {w : Phase 3 → ℝ} (hw2 : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (k : ℕ)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B) :
    Integrable (fun p => Real.exp (3 * μ p.1) *
      ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
        ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)))
      (volume.restrict (Ω ×ˢ univ)) := by
  set T : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
      ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
        ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)) with hT
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (contDiff_dμ_fst hμ j).continuous
  have hd2 : ∀ i j, Continuous (fun p : Phase 3 => d2μ μ i j p.1) := fun i j =>
    ((((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).comp continuous_fst
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hV : ∀ i, Continuous (fun p => vgrad w p i) := fun i => (contDiff_vgrad hw2 i).continuous
  have hH : ∀ i, Continuous (fun p => hgrad μ w p i) :=
    fun i => (contDiff_hgrad hμ hw2 i).continuous
  have hAc' : Continuous A := hA.continuous
  have hBc' : Continuous B := hB.continuous
  have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hEm : Continuous (fun p : Phase 3 => Real.exp (-μ p.1)) :=
    Real.continuous_exp.comp h3.neg
  have hTc : Continuous T := by
    simp only [hT, curvForm, nsq, dotμ, Fin.sum_univ_three]
    exact hE.mul (by fun_prop)
  have hK : IsCompact (tsupport w ∪ tsupport A ∪ tsupport B) :=
    (hc.isCompact.union hAc.isCompact).union hBc.isCompact
  have hTs : HasCompactSupport T := HasCompactSupport.intro hK fun p hp => by
    simp only [mem_union, not_or] at hp
    obtain ⟨⟨hpw, hpA⟩, hpB⟩ := hp
    obtain ⟨-, hv, hh⟩ := geoX_vgrad_hgrad_eq_zero (μ := μ) hpw
    have hv' : vgrad w p = 0 := funext hv
    simp [hT, image_eq_zero_of_notMem_tsupport hpA, image_eq_zero_of_notMem_tsupport hpB, hh,
      hv', curvForm]
  exact (hTc.integrable_of_hasCompactSupport hTs).integrableOn

lemma integrable_weighted_mul {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3))
    {f g : Phase 3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) :
    Integrable (fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (f p * g p)))
      (volume.restrict (Ω ×ˢ univ)) := by
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  have hc : Continuous (fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (f p * g p))) := by
    simp only [nsq, Fin.sum_univ_three]
    exact (Real.continuous_exp.comp (continuous_const.mul h3)).mul (by fun_prop)
  refine (hc.integrable_of_hasCompactSupport ?_).integrableOn
  exact HasCompactSupport.intro hfc.isCompact fun p hp => by
    simp [image_eq_zero_of_notMem_tsupport hp]

/-- **PSU Lemma 5.3 / (5.4), `n = 3`, with boundary (cone form).** Under the hypotheses of
`pestov_mode`, `K ≤ 0` (`curvForm ≤ 0` on `ξ`-orthogonal pairs) and `k ≥ 1`:
`‖X₋ w‖² ≤ (1 + 1/((k+1)²(2k−1))) ‖X₊ w‖²`, norms `wNormSq` (`e^{3μ}|ξ|²`-weighted).
-/
theorem mode_estimate {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {w : Phase 3 → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) (k : ℕ) (hk : 1 ≤ k)
    (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) :
    wNormSq μ Ω B ≤ psuConst k * wNormSq μ Ω A := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by norm_num)
  have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
  have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  -- the seven zero-integral integrands
  have E0 := pestov_mode hμ hΩo hΩc hw hc hb k hwe hA hB hAc hBc hAe hBe hsplit
  have I0 := integrable_pestovMode hμ Ω hw2 hc k hA hB hAc hBc
  have Fa := setIntegral_vflux Ω hμ hA1 (contDiff_hgrad hμ hw2) hAc
  have Fb := setIntegral_vflux Ω hμ hB1 (contDiff_hgrad hμ hw2) hBc
  have Gaa := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hA) hAc
  have Gbb := setIntegral_vflux Ω hμ hB1 (contDiff_vgrad hB) hBc
  have Gab := setIntegral_vflux Ω hμ hA1 (contDiff_vgrad hB) hAc
  have O := integral_mode_orthogonal Ω hμ (a := ((k : ℝ) + 1) * (k + 2))
    (b := ((k : ℝ) - 1) * k)
    (by nlinarith) hA hB hAc hBc hAe hBe
  have IO := integrable_weighted_mul hμ Ω hA.continuous hB.continuous hAc
  have Iqa := integrable_weighted_mul hμ Ω hA.continuous hA.continuous hAc
  have Iqb := integrable_weighted_mul hμ Ω hB.continuous hB.continuous hBc
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -1 / (k : ℝ) := ⟨_, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = 2 * k + 2 - ((k : ℝ) + 2) / (k + 1) := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : ℝ, cB = 2 * k + ((k : ℝ) - 1) / k := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Phase 3 → ℝ, R = fun p => Real.exp (3 * μ p.1) *
    (∑ i, (hgrad μ w p i - α * vgrad A p i - β * vgrad B p i) ^ 2 -
      curvForm μ p.1 p.2 (vgrad w p)) := ⟨_, rfl⟩
  have hRnn : ∀ p, 0 ≤ R p := fun p => by
    rw [hR]
    have := hK p.1 p.2 (vgrad w p) (sum_xi_vgrad w p)
    have : 0 ≤ ∑ i, (hgrad μ w p i - α * vgrad A p i - β * vgrad B p i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  -- the combination of zero-integral integrands
  obtain ⟨F, hF⟩ : ∃ F : Fin 7 → Phase 3 → ℝ, F = ![
    fun p => Real.exp (3 * μ p.1) * ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
        ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad A p i * hgrad μ w p i + A p * divV (hgrad μ w) p),
    fun p => Real.exp (3 * μ p.1) *
      (∑ i, vgrad B p i * hgrad μ w p i + B p * divV (hgrad μ w) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad A p i + A p * divV (vgrad A) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad B p i * vgrad B p i + B p * divV (vgrad B) p),
    fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad B p i + A p * divV (vgrad B) p),
    fun p => Real.exp (3 * μ p.1) * (nsq p.2 * (A p * B p))] := ⟨_, rfl⟩
  obtain ⟨c, hcc⟩ : ∃ c : Fin 7 → ℝ,
      c = ![-1, -2 * α, -2 * β, α ^ 2, β ^ 2, 2 * α * β, 2 * ((k : ℝ) + 2) / k] :=
    ⟨_, rfl⟩
  have hFi : ∀ i, Integrable (F i) (volume.restrict (Ω ×ˢ univ)) := by
    intro i; rw [hF]; fin_cases i
    exacts [I0, Fa.1, Fb.1, Gaa.1, Gbb.1, Gab.1, IO]
  have hF0 : ∀ i, ∫ p in Ω ×ˢ univ, F i p = 0 := by
    intro i; rw [hF]; fin_cases i
    exacts [E0, Fa.2, Fb.2, Gaa.2, Gbb.2, Gab.2, O]
  obtain ⟨Z, hZ⟩ : ∃ Z : Phase 3 → ℝ, Z = fun p => ∑ i, c i * F i p := ⟨_, rfl⟩
  have hZi : Integrable Z (volume.restrict (Ω ×ˢ univ)) := by
    rw [hZ]; exact integrable_finsetSum _ fun i _ => (hFi i).const_mul _
  have hZ0 : ∫ p in Ω ×ˢ univ, Z p = 0 := by
    rw [hZ]
    rw [integral_finsetSum _ fun i _ => (hFi i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hF0 i, mul_zero]
  have hpt : ∀ p, R p = Z p + (cA * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))) -
      cB * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p)))) := fun p => by
    rw [hR, hZ, hF, hcc, hcA, hcB, hα, hβ]
    simp only [Fin.sum_univ_seven, Matrix.cons_val, Fin.isValue]
    rw [divV_hgrad_mode hμ hw k hwe hA hB hAe hBe hsplit p, hAe p, hBe p]
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hRi : ∫ p in Ω ×ˢ univ, R p =
      cA * wNormSq μ Ω A - cB * wNormSq μ Ω B := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (f := Z) (g := fun p => cA * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))) -
        cB * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p)))) hZi
        ((Iqa.const_mul _).sub (Iqb.const_mul _)),
      integral_sub (f := fun p => cA * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * A p))))
        (g := fun p => cB * (Real.exp (3 * μ p.1) * (nsq p.2 * (B p * B p))))
        (Iqa.const_mul _) (Iqb.const_mul _), integral_const_mul, integral_const_mul, hZ0]
    simp only [wNormSq, zero_add]
    congr 2 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_) <;>
      simp only [sq] <;> ring
  have h0 : 0 ≤ cA * wNormSq μ Ω A - cB * wNormSq μ Ω B :=
    hRi ▸ integral_nonneg hRnn
  have hcB0 : 0 < cB := by
    rw [hcB]
    have : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) (by linarith)
    linarith
  have hcAB : cA = psuConst k * cB := by
    rw [hcA, hcB, psuConst]
    have h2 : (2 : ℝ) * k - 1 ≠ 0 := fun h => by linarith
    field_simp
    ring
  have hle : cB * wNormSq μ Ω B ≤ cB * (psuConst k * wNormSq μ Ω A) := by
    rw [hcAB] at h0
    linarith
  exact le_of_mul_le_mul_left hle hcB0

/-- **Hypothesis (until H3/H4 land).** For admissible `u` and `k ≥ 2`, the mode `w = u_k` and
its images `X₊ u_k`, `X₋ u_k` have the regularity and vertical-eigenvalue properties used by
`pestov_mode`, and `X u_k = X₊ u_k + X₋ u_k` everywhere (PSU (3.1) for one mode). -/
def ModeEstimateInputs (μ : Ed 3 → ℝ) (proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ)
    (Ω : Set (Ed 3)) : Prop :=
  ∀ u, PestovAdmissible Ω u → ∀ k : ℕ, 2 ≤ k →
    ContDiff ℝ 3 (proj k u) ∧ HasCompactSupport (proj k u) ∧
    (∀ x ∈ frontier Ω, ∀ ξ, proj k u (x, ξ) = 0) ∧
    IsVertEigen ((k : ℝ) * (k + 1)) (proj k u) ∧
    ContDiff ℝ 2 (modeXplus μ proj k u) ∧ ContDiff ℝ 2 (modeXminus μ proj k u) ∧
    HasCompactSupport (modeXplus μ proj k u) ∧ HasCompactSupport (modeXminus μ proj k u) ∧
    IsVertEigen (((k : ℝ) + 1) * (k + 2)) (modeXplus μ proj k u) ∧
    IsVertEigen (((k : ℝ) - 1) * k) (modeXminus μ proj k u) ∧
    ∀ p, geoX μ (proj k u) p = modeXplus μ proj k u p + modeXminus μ proj k u p

/-- `ModeEstimate` (the rung-5 named Prop) from `ModeEstimateInputs`, via `mode_estimate`. -/
theorem modeEstimate_of_inputs {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {proj : ℕ → (Phase 3 → ℝ) → Phase 3 → ℝ} {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hin : ModeEstimateInputs μ proj Ω) : ModeEstimate μ proj Ω := by
  intro hK u hu k hk
  obtain ⟨hw, hc, hb, hwe, hA, hB, hAc, hBc, hAe, hBe, hsplit⟩ := hin u hu k hk
  exact mode_estimate hμ hK hΩo hΩc hw hc hb k (by omega) hwe hA hB hAc hBc hAe hBe hsplit

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
