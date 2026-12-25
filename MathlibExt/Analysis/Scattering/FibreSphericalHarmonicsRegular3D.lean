/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDegree3D
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularity of fibre modes (AH84 rung 5, piece H4a)

* `sphCoef Y u (x, ρ) = ∫_{S²} u (x, ρ s) Y(s) dσ(s)` is `Cⁿ` in `(x, ρ)` when `u` is
  (`contDiff_sphCoef`, via `ContDiff.parametric_integral` on the pushforward of `sphMeas`).
* `fibreProj_eq_sum_sphCoef`: off `ξ = 0`, `fibreProj k u (x, ξ) = Σ_b sphCoef Y_b u (x, ‖ξ‖) ·
  Y_b(ξ/‖ξ‖)`.
* `contDiff_fibreProj`: if `u ∈ Cⁿ` vanishes for `‖ξ‖ < a` (`a > 0`), so is every mode.
* `pestovAdmissible_fibreProj`: modes of a `PestovAdmissible` function are `PestovAdmissible`
  (for the E0 rung).
* `modeRegular_fibreProj`: `ModeRegular μ fibreProj Ω` for `μ ∈ C²`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

lemma contDiff_evalE {n : ℕ∞} (P : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ n (evalE P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : evalE (C c) = fun _ => c := funext fun x => by simp [evalE]
    rw [this]; exact contDiff_const
  | add P Q hP hQ =>
    have : evalE (P + Q) = fun x => evalE P x + evalE Q x := funext (evalE_add P Q)
    rw [this]; exact hP.add hQ
  | mul_X P i hP =>
    have : evalE (P * X i) = fun x => evalE P x * x i := funext fun x => by
      rw [evalE_mul, evalE_X]
    rw [this]
    exact hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The coefficient of `u` against `Y` on the fibre sphere of radius `q.2` over `q.1`. -/
def sphCoef (Y : MvPolynomial (Fin 3) ℝ) (u : Phase 3 → ℝ) (q : Ed 3 × ℝ) : ℝ :=
  ∫ s, u (q.1, q.2 • (s : Ed 3)) * evalE Y s ∂sphMeas

lemma contDiff_sphCoef {n : ℕ∞} {u : Phase 3 → ℝ} (hu : ContDiff ℝ n u)
    (Y : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ n (sphCoef Y u) := by
  set ν : Measure (Ed 3) := sphMeas.map (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3))
  have hemb : MeasurableEmbedding (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3)) :=
    MeasurableEmbedding.subtype_coe (isClosed_sphere).measurableSet
  have hae : ∀ᵐ a ∂ν, a ∈ sphere (0 : Ed 3) 1 := by
    exact (ae_map_iff hemb.measurable.aemeasurable (isClosed_sphere).measurableSet).mpr
      (Eventually.of_forall fun s => s.2)
  have hrestr : ν.restrict (sphere (0 : Ed 3) 1) = ν := Measure.restrict_eq_self_of_ae_mem hae
  have heq : sphCoef Y u = fun q : Ed 3 × ℝ =>
      ∫ a in sphere (0 : Ed 3) 1, u (q.1, q.2 • a) * evalE Y a ∂ν := by
    funext q
    rw [hrestr, hemb.integral_map]
    rfl
  rw [heq]
  refine ContDiff.parametric_integral (isCompact_sphere 0 1) subset_rfl (measure_ne_top _ _) ?_
  have h1 : ContDiff ℝ n (fun p : (Ed 3 × ℝ) × Ed 3 => u (p.1.1, p.1.2 • p.2)) :=
    hu.comp (contDiff_fst.comp contDiff_fst |>.prodMk
      ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  exact h1.mul ((contDiff_evalE Y).comp contDiff_snd)

/-- Basis formula for the modes off `ξ = 0`. -/
lemma fibreProj_eq_sum_sphCoef (k : ℕ) {u : Phase 3 → ℝ} (hu : Continuous u) {p : Phase 3}
    (hp : p.2 ≠ 0) :
    fibreProj k u p = ∑ b, sphCoef (harmBasis k b) u (p.1, ‖p.2‖) *
      evalE (harmBasis k b) (‖p.2‖⁻¹ • p.2) := by
  rw [fibreProj_of_ne hp, sphProj, sphProjPoly_eq_sum k (memLp_fibre hu p.1 ‖p.2‖), evalE_sum]
  simp only [evalE_smul, sphCoef]

/-- A mode vanishes wherever `u` vanishes on the whole fibre sphere. -/
lemma fibreProj_eq_zero_of_sphere (k : ℕ) {u : Phase 3 → ℝ} {p : Phase 3}
    (h0 : ∀ s ∈ sphere (0 : Ed 3) 1, u (p.1, ‖p.2‖ • s) = 0) : fibreProj k u p = 0 := by
  by_cases hp : p.2 = 0
  · have he : (EuclideanSpace.single 0 1 : Ed 3) ∈ sphere (0 : Ed 3) 1 := by simp
    have := h0 _ he
    rw [hp, norm_zero, zero_smul] at this
    simp [fibreProj, hp, this]
  · rw [fibreProj_of_ne hp, sphProj,
      sphProjPoly_congr k (h' := fun _ => (0 : ℝ)) fun s hs => h0 s hs,
      sphProjPoly_eq_sum k (memLp_of_continuousOn continuousOn_const)]
    simp [evalE]

/-- **Regularity of modes.** If `u ∈ Cⁿ` vanishes for `‖ξ‖ < a`, `a > 0`, so does every mode. -/
theorem contDiff_fibreProj {n : ℕ∞} {u : Phase 3 → ℝ} (hu : ContDiff ℝ n u) {a : ℝ}
    (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) (k : ℕ) :
    ContDiff ℝ n (fibreProj k u) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hpa : ‖p.2‖ < a
  · -- near `p` the mode is zero
    have hopen : IsOpen {q : Phase 3 | ‖q.2‖ < a} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hev : fibreProj k u =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hpa] with q hq
      refine fibreProj_eq_zero_of_sphere k fun s hs => hz _ _ ?_
      rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _),
        mul_one]
      exact hq
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hp0 : p.2 ≠ 0 := by
      intro h; rw [h, norm_zero] at hpa; exact hpa ha
    have hopen : IsOpen {q : Phase 3 | q.2 ≠ 0} :=
      isOpen_ne.preimage continuous_snd
    have hev : fibreProj k u =ᶠ[𝓝 p] fun q => ∑ b, sphCoef (harmBasis k b) u (q.1, ‖q.2‖) *
        evalE (harmBasis k b) (‖q.2‖⁻¹ • q.2) := by
      filter_upwards [hopen.mem_nhds hp0] with q hq
      exact fibreProj_eq_sum_sphCoef k hu.continuous hq
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hn : ContDiffAt ℝ n (fun q : Phase 3 => ‖q.2‖) p :=
      (contDiffAt_norm ℝ hp0).comp p contDiffAt_snd
    have hninv : ContDiffAt ℝ n (fun q : Phase 3 => ‖q.2‖⁻¹) p :=
      hn.inv (norm_ne_zero_iff.mpr hp0)
    refine ContDiffAt.sum fun b _ => ?_
    refine ContDiffAt.mul ?_ ?_
    · exact (contDiff_sphCoef hu _).contDiffAt.comp p (contDiffAt_fst.prodMk hn)
    · exact (contDiff_evalE _).contDiffAt.comp p (hninv.smul contDiffAt_snd)

/-- Modes of a compactly supported function are compactly supported. -/
lemma hasCompactSupport_fibreProj {u : Phase 3 → ℝ} (hc : HasCompactSupport u) (k : ℕ) :
    HasCompactSupport (fibreProj k u) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase 3) R) fun p hp => ?_
  refine fibreProj_eq_zero_of_sphere k fun s hs => ?_
  by_contra hne
  have hmem := hR (subset_tsupport _ (Function.mem_support.mpr hne))
  have hs1 : ‖(s : Ed 3)‖ = 1 := mem_sphere_zero_iff_norm.mp hs
  rw [mem_closedBall_zero_iff, Prod.norm_def, norm_smul, hs1, Real.norm_of_nonneg (norm_nonneg _),
    mul_one] at hmem
  rw [mem_closedBall_zero_iff, Prod.norm_def, not_le] at hp
  exact absurd hmem (not_le.mpr hp)

/-- **Modes stay admissible** (the class with annulus support). -/
theorem pestovAdmissible_fibreProj {Ω : Set (Ed 3)} {u : Phase 3 → ℝ}
    (hA : PestovAdmissible Ω u) (k : ℕ) : PestovAdmissible Ω (fibreProj k u) := by
  obtain ⟨hu, hc, hb, a, ha, hz⟩ := hA
  refine ⟨contDiff_fibreProj hu ha hz k, hasCompactSupport_fibreProj hc k, ?_, a, ha, ?_⟩
  · intro x hx ξ
    exact fibreProj_eq_zero_of_sphere k (p := (x, ξ)) fun s _ => hb x hx _
  · intro x ξ hξ
    refine fibreProj_eq_zero_of_sphere k (p := (x, ξ)) fun s hs => hz _ _ ?_
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    exact hξ

lemma dd_eq_zero_of_eventually {f : Phase 3 → ℝ} {q : Phase 3} (hf : f =ᶠ[𝓝 q] fun _ => 0)
    (e : Phase 3) : dd e f q = 0 := by
  simp [dd, hf.fderiv_eq]

lemma hasCompactSupport_geoX (μ : Ed 3 → ℝ) {v : Phase 3 → ℝ} (hc : HasCompactSupport v) :
    HasCompactSupport (geoX μ v) := by
  have hdd : ∀ e, HasCompactSupport (dd e v) := fun e => hc.fderiv_apply (𝕜 := ℝ) e
  unfold geoX sprayZ
  refine HasCompactSupport.mul_left ?_
  refine HasCompactSupport.add ?_ ?_
  · simp only [Fin.sum_univ_three]
    exact (((hdd _).mul_left).add ((hdd _).mul_left)).add ((hdd _).mul_left)
  · simp only [Fin.sum_univ_three]
    exact (((hdd _).mul_left).add ((hdd _).mul_left)).add ((hdd _).mul_left)

lemma geoX_eq_zero_of_annulus (μ : Ed 3 → ℝ) {v : Phase 3 → ℝ} {a : ℝ}
    (hz : ∀ x ξ, ‖ξ‖ < a → v (x, ξ) = 0) (x ξ : Ed 3) (hξ : ‖ξ‖ < a) :
    geoX μ v (x, ξ) = 0 := by
  have hopen : IsOpen {q : Phase 3 | ‖q.2‖ < a} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hev : v =ᶠ[𝓝 (x, ξ)] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds (show ‖(x, ξ).2‖ < a from hξ)] with q hq
    exact hz q.1 q.2 hq
  simp [geoX, sprayZ, dd_eq_zero_of_eventually hev]

/-- **H4a.** `fibreProj` satisfies `ModeRegular` for `μ ∈ C²`. -/
theorem modeRegular_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3)) :
    ModeRegular μ fibreProj Ω := by
  intro u hA k
  obtain ⟨hv, hvc, -, a, ha, hz⟩ := pestovAdmissible_fibreProj hA k
  have hG := contDiff_geoX hμ (hv.of_le (by norm_num))
  have hGc := hasCompactSupport_geoX μ hvc
  have hGz := geoX_eq_zero_of_annulus μ hz
  exact ⟨(contDiff_fibreProj hG ha hGz (k + 1)).continuous, hasCompactSupport_fibreProj hGc _⟩

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
