/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averages of nonnegative chord integrals (AH104, rung 2b)

Let `φ` be a measurable flow and `A` a set of finite measure on which `φ` preserves the measure, as
long as both ends are in `A`, and which every orbit visits only during a time interval of length at
most `2T`. If `F` is bounded, vanishes off `A`, and all its orbit integrals
`J q = ∫ F(φ_t q) dt` are nonnegative, then

  `∫_A J ≤ 2T ∫_A F`.

`F` itself may change sign. This replaces Santaló's formula: no boundary, no exit time and no
smoothness enter. The proof integrates `J / N`, with `N q` the time the orbit of `q` spends in `A`.

## Main results
* `setIntegral_chord_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FlowChordAverage

open MeasureTheory Set

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The time that the orbit of `q` spends in `A`. -/
def visitTime (φ : ℝ → X → X) (A : Set X) (q : X) : ℝ := volume.real {t | φ t q ∈ A}

variable {φ : ℝ → X → X} {A : Set X}

lemma measurable_visitTime (hφ : Measurable fun z : X × ℝ => φ z.2 z.1) (hA : MeasurableSet A) :
    Measurable (visitTime φ A) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) (hφ hA)).ennreal_toReal

omit [MeasurableSpace X] in
lemma visitTime_flow (hadd : ∀ s t q, φ (s + t) q = φ s (φ t q)) (s : ℝ) (q : X) :
    visitTime φ A (φ s q) = visitTime φ A q := by
  have : {t | φ t (φ s q) ∈ A} = (fun t => t + s) ⁻¹' {t | φ t q ∈ A} := by
    ext t; simp [hadd]
  rw [visitTime, this, visitTime, Measure.real, measure_preimage_add_right, Measure.real]

/-- **Averages of nonnegative chord integrals.** -/
theorem setIntegral_chord_le {ν : Measure X} [SFinite ν]
    (hφ : Measurable fun z : X × ℝ => φ z.2 z.1)
    (hadd : ∀ s t q, φ (s + t) q = φ s (φ t q)) (hA : MeasurableSet A) (hνA : ν A ≠ ⊤)
    (hinv : ∀ t, MeasurePreserving (φ t) (ν.restrict (A ∩ φ t ⁻¹' A))
      (ν.restrict (A ∩ φ (-t) ⁻¹' A)))
    {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ q ∈ A, ∀ t, φ t q ∈ A → |t| ≤ T)
    {F : X → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ q, |F q| ≤ B) (hFA : ∀ q, F q ≠ 0 → q ∈ A)
    {c : ℝ} (hc : 0 < c) (hFc : ∀ q, F q ≠ 0 → c ≤ visitTime φ A q)
    (hJ : ∀ q ∈ A, 0 ≤ ∫ t, F (φ t q)) :
    ∫ q in A, ∫ t, F (φ t q) ∂volume ∂ν ≤ 2 * T * ∫ q in A, F q ∂ν := by
  classical
  have : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hνA.lt_top⟩
  set N := visitTime φ A with hN
  have hNm : Measurable N := measurable_visitTime hφ hA
  set m : ℝ → ℝ := fun r => if c ≤ r then r⁻¹ else 0 with hm
  have hmm : Measurable m := Measurable.ite measurableSet_Ici measurable_inv measurable_const
  have hm0 : ∀ r, 0 ≤ m r := fun r => by
    simp only [hm]; split_ifs with h
    · exact inv_nonneg.2 (hc.le.trans h)
    · exact le_rfl
  have hmc : ∀ r, m r ≤ c⁻¹ := fun r => by
    simp only [hm]; split_ifs with h
    · exact inv_anti₀ hc h
    · exact (inv_pos.2 hc).le
  rcases isEmpty_or_nonempty X with hX | ⟨⟨q₀⟩⟩
  · simp [Subsingleton.elim ν 0]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB q₀)
  set g : X → ℝ := fun q => F q * m (N q) with hg
  have hgm : Measurable g := hF.mul (hmm.comp hNm)
  have hgB : ∀ q, ‖g q‖ ≤ B * c⁻¹ := fun q => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm0 _)]
    exact mul_le_mul (hB q) (hmc _) (hm0 _) hB0
  have hgA : ∀ q, q ∉ A → g q = 0 := fun q hq => by
    have : F q = 0 := by by_contra h; exact hq (hFA q h)
    simp [hg, this]
  set I := Icc (-T) T
  have hIt : ∀ q ∈ A, ∀ t, t ∉ I → φ t q ∉ A := fun q hq t ht h => ht (abs_le.1 (hT q hq t h))
  -- orbit integrals of functions that vanish off `A`
  have hwin : ∀ G : X → ℝ, (∀ q, q ∉ A → G q = 0) → ∀ q ∈ A,
      ∫ t, G (φ t q) = ∫ t in I, G (φ t q) := fun G hG q hq =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hG _ (hIt q hq t ht)).symm
  have hF0 : ∀ q, q ∉ A → F q = 0 := fun q hq => by by_contra h; exact hq (hFA q h)
  have hN2 : ∀ q ∈ A, N q ≤ 2 * T := fun q hq => by
    have h1 : {t | φ t q ∈ A} ⊆ I := fun t ht => by
      by_contra h; exact hIt q hq t h ht
    refine (measureReal_mono h1 (by simp [I])).trans ?_
    simp [I, Measure.real, hT0]; linarith
  have hgflow : ∀ t q, g (φ t q) = F (φ t q) * m (N q) := fun t q => by
    simp only [hg, hN, visitTime_flow hadd]
  -- pointwise comparison
  have hpt : ∀ q ∈ A, ∫ t, F (φ t q) ≤ 2 * T * ∫ t in I, g (φ t q) := fun q hq => by
    rw [← hwin g hgA q hq]
    simp only [hgflow, integral_mul_const]
    by_cases h : ∃ t, F (φ t q) ≠ 0
    · obtain ⟨t, ht⟩ := h
      have h1 : c ≤ N q := by rw [hN, ← visitTime_flow hadd t]; exact hFc _ ht
      have h2 : 0 < N q := hc.trans_le h1
      have h3 : m (N q) = (N q)⁻¹ := by simp [hm, h1]
      rw [h3, mul_comm (∫ t, F (φ t q)), ← mul_assoc]
      refine le_mul_of_one_le_left (hJ q hq) ?_
      rw [← div_eq_mul_inv, one_le_div h2]; exact hN2 q hq
    · push Not at h
      simp [h]
  have hG2 : Measurable fun z : X × ℝ => g (φ z.2 z.1) := hgm.comp hφ
  have hint : Integrable (fun z : X × ℝ => g (φ z.2 z.1))
      ((ν.restrict A).prod (volume.restrict I)) :=
    Integrable.of_bound hG2.aestronglyMeasurable (B * c⁻¹) (ae_of_all _ fun z => hgB _)
  have hFint : Integrable (fun z : X × ℝ => F (φ z.2 z.1))
      ((ν.restrict A).prod (volume.restrict I)) :=
    Integrable.of_bound (hF.comp hφ).aestronglyMeasurable B (ae_of_all _ fun z => hB _)
  set χ : X → ℝ := A.indicator fun _ => 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator hA
  have hφn : Measurable fun z : X × ℝ => φ (-z.2) z.1 :=
    hφ.comp (measurable_fst.prodMk measurable_snd.neg)
  have hint2 : Integrable (fun z : X × ℝ => χ (φ (-z.2) z.1) * g z.1)
      ((ν.restrict A).prod (volume.restrict I)) := by
    refine Integrable.of_bound ((hχm.comp hφn).mul (hgm.comp measurable_fst)).aestronglyMeasurable
      (1 * (B * c⁻¹)) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    refine mul_le_mul ?_ (hgB _) (norm_nonneg _) zero_le_one
    simp only [hχ, indicator]; split_ifs <;> simp
  -- the change of variables at a fixed time
  have hφt : ∀ t, Measurable (φ t) := fun t => hφ.comp (measurable_id.prodMk measurable_const)
  have hcv : ∀ t, ∫ q in A, g (φ t q) ∂ν = ∫ q in A, χ (φ (-t) q) * g q ∂ν := fun t => by
    have h1 : ∫ q in A, g (φ t q) ∂ν = ∫ q in A ∩ φ t ⁻¹' A, g (φ t q) ∂ν := by
      rw [← setIntegral_indicator (hφt t hA)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases h : φ t q ∈ A
      · simp [indicator, h]
      · simp [indicator, h, hgA _ h]
    have h2 : ∫ q in A, χ (φ (-t) q) * g q ∂ν = ∫ q in A ∩ φ (-t) ⁻¹' A, g q ∂ν := by
      rw [← setIntegral_indicator (hφt (-t) hA)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases h : φ (-t) q ∈ A <;> simp [hχ, indicator, h]
    rw [h1, h2, ← (hinv t).map_eq,
      integral_map (hφt t).aemeasurable hgm.aestronglyMeasurable]
  have hNI : ∀ q ∈ A, ∫ t in I, χ (φ (-t) q) = N q := fun q hq => by
    have h1 : ∫ t in I, χ (φ (-t) q) = ∫ t, χ (φ (-t) q) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have : φ (-t) q ∉ A := hIt q hq _ fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hχ, this]
    rw [h1, integral_neg_eq_self (fun t => χ (φ t q)) volume]
    have : (fun t => χ (φ t q)) = {t | φ t q ∈ A}.indicator 1 := by
      funext t; simp [hχ, indicator]
    rw [this, integral_indicator_one]
    · rfl
    · exact (hφ.comp (measurable_const.prodMk measurable_id)) hA
  calc ∫ q in A, ∫ t, F (φ t q) ∂volume ∂ν
      ≤ ∫ q in A, 2 * T * ∫ t in I, g (φ t q) ∂volume ∂ν := by
        refine setIntegral_mono_on ?_ (hint.integral_prod_left.const_mul _) hA hpt
        refine hFint.integral_prod_left.congr ?_
        filter_upwards [ae_restrict_mem hA] with q hq
        exact (hwin F hF0 q hq).symm
    _ = 2 * T * ∫ t in I, ∫ q in A, g (φ t q) ∂ν ∂volume := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = 2 * T * ∫ t in I, ∫ q in A, χ (φ (-t) q) * g q ∂ν := by simp only [hcv]
    _ = 2 * T * ∫ q in A, ∫ t in I, χ (φ (-t) q) * g q ∂volume ∂ν := by
        rw [← integral_integral_swap hint2]
    _ = 2 * T * ∫ q in A, F q ∂ν := by
        congr 1
        refine setIntegral_congr_fun hA fun q hq => ?_
        simp only [integral_mul_const, hNI q hq]
        by_cases h : F q = 0
        · simp [hg, h]
        · have h1 := hFc q h
          have h2 : N q ≠ 0 := (hc.trans_le h1).ne'
          simp only [hg, hm, ite_eq_left h1]; field_simp

end

end MathlibExt.Analysis.Scattering.FlowChordAverage
