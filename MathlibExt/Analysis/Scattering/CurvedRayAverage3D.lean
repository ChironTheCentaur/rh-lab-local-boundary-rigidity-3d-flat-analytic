/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D
public import MathlibExt.Analysis.Scattering.ConformalSantalo3D
public import MathlibExt.Analysis.Scattering.FlowChordAverage

/-!
# Nonnegative ray transforms are bounded by the trace (AH104, rung 2b)

`g₀ = e^{2μ}δ` on a strictly convex `Ω ⊆ ℝ³` as in `exists_tensor_stability`. If the geodesic ray
transform `I f` of a symmetric tensor `f` supported in a compact `K ⊆ Ω` is **nonnegative**, then

  `∫_Ω ∫_{S²} I f ≤ C ∫_Ω e^{μ} tr f`,

with `C` depending only on `μ`, `Ω`, `K`. No derivative of `f` enters.

The flow lemma `FlowChordAverage.setIntegral_chord_le` is applied on the energy band over `Ω` with
the Liouville measure; the scaling of the geodesic flow in the velocity brings the result to the
unit sphere bundle.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedRayAverage3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band energyBump_eq_one_of_mem
  NoReturn)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation
  noReturn_of_convexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor homExt dirMap
  setIntegral_homExt)
open MathlibExt.Analysis.Scattering.FlowChordAverage
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum
  contDiff_tensorDatum tensorDatum_sphereLift)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift
  sphMeas integral_radial_mul_angular)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ### Scaling of the cut-off flow -/

section Scaling

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- Inside the energy band the cut-off flow scales like the geodesic flow. -/
theorem flow_smul {q : P3} (hq : conformalEnergy μ q = 1) {r : ℝ} (hr2 : r ^ 2 ∈ band) (t : ℝ) :
    conformalGeodesicFlow hμ hR t (q.1, r • q.2) =
      ((conformalGeodesicFlow hμ hR (r * t) q).1,
        r • (conformalGeodesicFlow hμ hR (r * t) q).2) := by
  set Lr : P3 →L[ℝ] P3 :=
    (ContinuousLinearMap.fst ℝ E3 E3).prod (r • ContinuousLinearMap.snd ℝ E3 E3) with hLr
  have hL : ∀ p : P3, Lr p = (p.1, r • p.2) := fun p => rfl
  have hfield : ∀ p : P3, conformalEnergy μ p = 1 →
      cutoffField μ hR (Lr p) = Lr (r • cutoffField μ hR p) := fun p hp => by
    have hE : conformalEnergy μ (Lr p) = r ^ 2 := by
      have := hp
      simp only [conformalEnergy, hL, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this ⊢
      calc _ = r ^ 2 * (Real.exp (2 * μ p.1) * ‖p.2‖ ^ 2) := by ring
        _ = r ^ 2 := by rw [this, mul_one]
    simp only [cutoffField]
    rw [hE, hp, energyBump_eq_one_of_mem hr2, energyBump_one, hL, conformalSpray_smul]
    refine Prod.ext ?_ ?_
    · simp [hL, smul_smul]; ring_nf
    · simp [hL, smul_smul]; ring_nf
  have hγ : ∀ u, HasDerivAt (fun u => Lr (conformalGeodesicFlow hμ hR (r * u) q))
      (cutoffField μ hR (Lr (conformalGeodesicFlow hμ hR (r * u) q))) u := fun u => by
    have h1 := conformalGeodesicFlow_hasDerivAt hμ hR q (r * u)
    have h2 : HasDerivAt (fun u => conformalGeodesicFlow hμ hR (r * u) q)
        (r • cutoffField μ hR (conformalGeodesicFlow hμ hR (r * u) q)) u := by
      have := h1.scomp u ((hasDerivAt_id u).const_mul r)
      rw [mul_one] at this; exact this
    rw [hfield _ (by rw [conformalGeodesicFlow_energy, hq])]
    exact Lr.hasFDerivAt.comp_hasDerivAt u h2
  have hK := (cutoffField_bounds hμ hR).choose_spec.choose_spec.2
  have := ODE_solution_unique_univ (v := fun _ => cutoffField μ hR) (s := fun _ => univ)
    (f := fun u => conformalGeodesicFlow hμ hR u (q.1, r • q.2))
    (g := fun u => Lr (conformalGeodesicFlow hμ hR (r * u) q)) (t₀ := 0)
    (fun _ => hK.lipschitzOnWith)
    (fun u => ⟨conformalGeodesicFlow_hasDerivAt hμ hR _ u, mem_univ _⟩)
    (fun u => ⟨hγ u, mem_univ _⟩) (by simp [conformalGeodesicFlow_zero, hL])
  exact congrFun this t

end Scaling

/-! ### The flow on the band over `Ω` -/

section Band

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

lemma measurable_flow : Measurable fun z : P3 × ℝ => conformalGeodesicFlow hμ hR z.2 z.1 :=
  (conformalGeodesicFlow_contDiff hμ hR 0).continuous.measurable

include hμ in
lemma measurableSet_bandOver {Ω : Set E3} (hΩ : MeasurableSet Ω) :
    MeasurableSet (bandOver μ Ω) :=
  (measurable_fst hΩ).inter
    ((continuous_conformalEnergy' hμ.continuous).measurable measurableSet_Icc)

/-- The flow maps the part of the band over `Ω` that comes back to it at time `t` onto the part
that was there at time `-t`, and preserves the Liouville measure. -/
theorem measurePreserving_flow {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R) (t : ℝ) :
    MeasurePreserving (conformalGeodesicFlow hμ hR t)
      ((liouvillePhase 3 μ).restrict
        (bandOver μ Ω ∩ conformalGeodesicFlow hμ hR t ⁻¹' bandOver μ Ω))
      ((liouvillePhase 3 μ).restrict
        (bandOver μ Ω ∩ conformalGeodesicFlow hμ hR (-t) ⁻¹' bandOver μ Ω)) := by
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hclR : closure Ω ⊆ closedBall 0 R := closure_minimal hΩR isClosed_closedBall
  set A := bandOver μ Ω with hA
  have hAm : MeasurableSet A := measurableSet_bandOver hμ hΩo.measurableSet
  have hm : ∀ t, Measurable (conformalGeodesicFlow hμ hR t) := fun t =>
    (measurable_flow hμ hR).comp (measurable_id.prodMk measurable_const)
  have hinv : ∀ t q, conformalGeodesicFlow hμ hR (-t) (conformalGeodesicFlow hμ hR t q) = q :=
    fun t q => by rw [← conformalGeodesicFlow_add, neg_add_cancel, conformalGeodesicFlow_zero]
  -- nonnegative times
  have pos : ∀ t, 0 ≤ t → MeasurePreserving (conformalGeodesicFlow hμ hR t)
      ((liouvillePhase 3 μ).restrict (A ∩ conformalGeodesicFlow hμ hR t ⁻¹' A))
      ((liouvillePhase 3 μ).restrict (A ∩ conformalGeodesicFlow hμ hR (-t) ⁻¹' A)) := by
    intro t ht
    refine ⟨hm t, Measure.ext fun C hC => ?_⟩
    rw [Measure.map_apply (hm t) hC, Measure.restrict_apply (hm t hC), Measure.restrict_apply hC]
    set S := conformalGeodesicFlow hμ hR t ⁻¹' C ∩ (A ∩ conformalGeodesicFlow hμ hR t ⁻¹' A)
    have hS : MeasurableSet S := (hm t hC).inter (hAm.inter (hm t hAm))
    have h1 := liouvillePhase_image_flow hμ hR hS ht (fun q hq s hs => by
      have hin : (conformalGeodesicFlow hμ hR s q).1 ∈ closure Ω := by
        by_contra hout
        exact noReturn_of_convexFoliation hμ hR hh hfol hΩ q (subset_closure hq.2.1.1) hq.2.1.2
          s t hs.1 hs.2 hout hq.2.2.1
      simpa using hclR hin)
    rw [← h1]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1, hq.2.2, by simp only [mem_preimage, hinv]; exact hq.2.1⟩
    · rintro ⟨hpC, hpA, hpA'⟩
      have hback : conformalGeodesicFlow hμ hR t (conformalGeodesicFlow hμ hR (-t) p) = p := by
        have := hinv (-t) p; rwa [neg_neg] at this
      exact ⟨conformalGeodesicFlow hμ hR (-t) p,
        ⟨by simpa only [mem_preimage, hback] using hpC, hpA',
          by simpa only [mem_preimage, hback] using hpA⟩, hback⟩
  rcases le_total 0 t with ht | ht
  · exact pos t ht
  · have h1 := pos (-t) (by linarith)
    rw [neg_neg] at h1
    refine ⟨hm t, ?_⟩
    rw [← h1.map_eq, Measure.map_map (hm t) (hm (-t))]
    have : conformalGeodesicFlow hμ hR t ∘ conformalGeodesicFlow hμ hR (-t) = id := by
      funext p; have := hinv (-t) p; rwa [neg_neg] at this
    rw [this, Measure.map_id]

/-- Points over a compact `K ⊆ Ω` spend at least a fixed time in the band over `Ω`. -/
theorem exists_visitTime_lower_bound {Ω K : Set E3} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {T : ℝ} (hT : ∀ q ∈ bandOver μ Ω, ∀ t,
      conformalGeodesicFlow hμ hR t q ∈ bandOver μ Ω → |t| ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : P3, q.1 ∈ K → conformalEnergy μ q ∈ band →
      c ≤ visitTime (conformalGeodesicFlow hμ hR) (bandOver μ Ω) q := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨M, K', hM, -⟩ := cutoffField_bounds hμ hR
  refine ⟨δ / (M + 1), by positivity, fun q hq hE => ?_⟩
  set c := δ / ((M : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hsub : Ico 0 c ⊆ {t | conformalGeodesicFlow hμ hR t q ∈ bandOver μ Ω} := fun t ht => by
    refine ⟨hδΩ (mem_thickening_iff.2 ⟨q.1, hq, ?_⟩), by rwa [conformalGeodesicFlow_energy]⟩
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
      (f := fun s => conformalGeodesicFlow hμ hR s q) (x := 0) (y := t)
      (fun s _ => (conformalGeodesicFlow_hasDerivAt hμ hR q s).hasDerivWithinAt)
      (fun s _ => hM _) convex_univ (mem_univ _) (mem_univ _)
    rw [conformalGeodesicFlow_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    rw [dist_eq_norm]
    have h2 : ‖(conformalGeodesicFlow hμ hR t q).1 - q.1‖ ≤ ‖conformalGeodesicFlow hμ hR t q - q‖ :=
      norm_fst_le (conformalGeodesicFlow hμ hR t q - q)
    have h3 : t * ((M : ℝ) + 1) < δ := by rw [← lt_div_iff₀ (by positivity)]; exact ht.2
    have h4 : (0 : ℝ) ≤ M := M.2
    nlinarith [ht.1]
  have hfin : volume {t | conformalGeodesicFlow hμ hR t q ∈ bandOver μ Ω} ≠ ⊤ := by
    refine ((measure_mono (t := Icc (-T) T) fun t ht => ?_).trans_lt measure_Icc_lt_top).ne
    exact abs_le.1 (hT q ⟨hKΩ hq, hE⟩ t ht)
  have := measureReal_mono hsub hfin
  rwa [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc0.le] at this

end Band

/-! ### The radial cut-off and the scaling of the ray transform -/

/-- The energy cut-off: `1` near `1`, supported in the band. -/
def cut : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma cut_one : cut 1 = 1 := cut.one_of_mem_closedBall (by simp [cut])

lemma cut_band {t : ℝ} (ht : cut t ≠ 0) : t ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  have : t ∈ Function.support cut := ht
  rw [cut.support_eq, Real.ball_eq_Ioo] at this
  simp only [cut, mem_Ioo] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma cut_eq_zero {t : ℝ} (ht : t ∉ Icc (3 / 4 : ℝ) (5 / 4)) : cut t = 0 := by
  by_contra h; exact ht (cut_band h)

lemma cut_sq_small {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) : cut (r ^ 2) = 0 :=
  cut_eq_zero fun h => by nlinarith [h.1]

lemma cut_sq_large {r : ℝ} (hr : 2 < r) : cut (r ^ 2) = 0 :=
  cut_eq_zero fun h => by nlinarith [h.2]

section Transform

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The line integral of the cut-off datum in terms of the ray transform. -/
theorem integral_tensorDatum_flow (f : Fin 3 → Fin 3 → E3 → ℝ) (x w : E3) :
    ∫ t, tensorDatum μ cut f (conformalGeodesicFlow hμ hR t (sphereLift μ (x, w))) =
      cut (‖w‖ ^ 2) * ‖w‖ * rayTensor hμ hR f x w := by
  have hE : ∀ t, conformalEnergy μ (conformalGeodesicFlow hμ hR t (sphereLift μ (x, w))) =
      ‖w‖ ^ 2 := fun t => by
    rw [conformalGeodesicFlow_energy, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
  simp only [tensorDatum, hE, integral_const_mul]
  by_cases h0 : cut (‖w‖ ^ 2) = 0
  · simp [h0]
  have hb := cut_band h0
  set r := ‖w‖ with hr
  have hr0 : 0 < r := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [hr, ← h] at hb; norm_num at hb
    · exact h
  set q := sphereLift μ (x, r⁻¹ • w) with hq
  have hq1 : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0]
    rw [← hr, inv_mul_cancel₀ hr0.ne', one_pow]
  have hqw : sphereLift μ (x, w) = (q.1, r • q.2) := by
    simp only [hq, sphereLift]
    rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hr0.ne', one_mul]
  set G : ℝ → ℝ := fun t => ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t q).1 *
    (conformalGeodesicFlow hμ hR t q).2 i * (conformalGeodesicFlow hμ hR t q).2 j with hG
  have h1 : ∀ t, (∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, w))).1 *
      (conformalGeodesicFlow hμ hR t (sphereLift μ (x, w))).2 i *
      (conformalGeodesicFlow hμ hR t (sphereLift μ (x, w))).2 j) = r ^ 2 * G (r * t) := by
    intro t
    rw [hqw, flow_smul hμ hR hq1 hb t]
    simp only [hG, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : rayTensor hμ hR f x w = ∫ t, G t := rfl
  rw [h2]
  simp only [h1, integral_const_mul]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hr0), smul_eq_mul]
  field_simp

end Transform

/-! ### Second moments of the sphere -/

lemma radial_pos {k : ℕ} (hk : k ≠ 0) : 0 < ∫ r in Ioi (0 : ℝ), r ^ k * cut (r ^ 2) := by
  have hcut : Continuous cut := cut.contDiff (n := 0).continuous
  set g : ℝ → ℝ := fun r => max r 0 ^ k * cut (r ^ 2) with hg
  have hgc : Continuous g := by fun_prop
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ k * cut (r ^ 2) = ∫ r, g r := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (f := g)]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have : max r 0 = r := max_eq_left (mem_Ioi.1 hr).le
      simp only [hg, this]
    · intro r hr
      have : max r 0 = 0 := max_eq_right (not_lt.1 hr)
      simp only [hg, this, zero_pow hk, zero_mul]
  rw [h1]
  refine hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1) ?_ ?_ ?_
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun r hr => ?_
    rw [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hr
    simp only [hg]; rw [← sq_abs r, cut_sq_large hr, mul_zero]
  · exact fun r => mul_nonneg (pow_nonneg (le_max_right _ _) _) cut.nonneg
  · simp [hg, cut_one]

lemma integral_sphere_comp_isometry (L : E3 ≃ₗᵢ[ℝ] E3) (Φ : E3 → ℝ) :
    ∫ s, Φ (L (s : E3)) ∂sphMeas = ∫ s, Φ (s : E3) ∂sphMeas := by
  have hc := radial_pos (k := 2) two_ne_zero
  have h1 := integral_radial_mul_angular (fun r => cut (r ^ 2)) fun x => Φ (L x)
  have h2 := integral_radial_mul_angular (fun r => cut (r ^ 2)) Φ
  have h3 : ∫ x : E3, cut (‖x‖ ^ 2) * Φ (L (‖x‖⁻¹ • x)) =
      ∫ x : E3, cut (‖x‖ ^ 2) * Φ (‖x‖⁻¹ • x) := by
    have := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      fun x : E3 => cut (‖x‖ ^ 2) * Φ (‖x‖⁻¹ • x)
    simpa using this
  rw [h1, h2] at h3
  exact mul_right_cancel₀ hc.ne' h3

/-- The second moment `∫_{S²} s₀²`. -/
def sphMoment : ℝ := ∫ s, (s : E3) 0 ^ 2 ∂sphMeas

lemma integrable_sphere {Φ : E3 → ℝ} (hΦ : Continuous Φ) :
    Integrable (fun s : sphere (0 : E3) 1 => Φ s) sphMeas :=
  (hΦ.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integral_sphere_mul (i j : Fin 3) :
    ∫ s, (s : E3) i * (s : E3) j ∂sphMeas = if i = j then sphMoment else 0 := by
  split_ifs with h
  · subst h
    have := integral_sphere_comp_isometry (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap 0 i)) fun x => x 0 ^ 2
    rw [sphMoment, ← this]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', sq]
  · have := integral_sphere_comp_isometry (LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin 3 =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) fun x => x i * x j
    simp only [LinearIsometryEquiv.piLpCongrRight_apply, ↓reduceIte, Ne.symm h,
      LinearIsometryEquiv.coe_neg, LinearIsometryEquiv.coe_refl, id_eq, neg_mul,
      integral_neg] at this
    linarith

lemma sphMoment_pos : 0 < sphMoment := by
  have h1 : ∫ s, (1 : ℝ) ∂sphMeas = 3 * sphMoment := by
    have h2 : ∀ s : sphere (0 : E3) 1, (1 : ℝ) = (s : E3) 0 * (s : E3) 0 +
        (s : E3) 1 * (s : E3) 1 + (s : E3) 2 * (s : E3) 2 := fun s => by
      have h3 : ‖(s : E3)‖ ^ 2 = 1 := by simp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h3
      simp only [Real.norm_eq_abs, sq_abs] at h3
      linarith
    have hi : ∀ i, Integrable (fun s : sphere (0 : E3) 1 => (s : E3) i * (s : E3) i) sphMeas :=
      fun i => integrable_sphere (Φ := fun x => x i * x i) (by fun_prop)
    rw [integral_congr_ae (ae_of_all _ h2)]
    have h01 : Integrable (fun s : sphere (0 : E3) 1 => (s : E3) 0 * (s : E3) 0 +
        (s : E3) 1 * (s : E3) 1) sphMeas := (hi 0).add (hi 1)
    rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1)]
    simp only [integral_sphere_mul, ↓reduceIte]; ring
  have h4 : 0 < ∫ s, (1 : ℝ) ∂sphMeas := by
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos sphMeas ⟨⟨EuclideanSpace.single 0 1,
      by simp⟩, mem_univ _⟩).ne' (measure_ne_top _ _)
  linarith

lemma integral_sphere_quad (B : Fin 3 → Fin 3 → ℝ) :
    ∫ s, ∑ i, ∑ j, B i j * (s : E3) i * (s : E3) j ∂sphMeas = sphMoment * ∑ i, B i i := by
  have hi : ∀ i j, Integrable (fun s : sphere (0 : E3) 1 => B i j * (s : E3) i * (s : E3) j)
      sphMeas := fun i j => integrable_sphere (Φ := fun x => B i j * x i * x j) (by fun_prop)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [mul_assoc, integral_const_mul, integral_sphere_mul]
  simp [mul_comm]

/-! ### The average of a nonnegative ray transform -/

section Average

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

include hμ in
/-- The Liouville integral over the band, in the chart `sphereLift`. -/
lemma setIntegral_band {Ω : Set E3} (hΩ : MeasurableSet Ω) (hΩR : Ω ⊆ closedBall 0 R)
    {G : P3 → ℝ} (hG : Continuous G) (hGE : ∀ q, G q ≠ 0 → conformalEnergy μ q ∈ band) :
    ∫ q in bandOver μ Ω, G q ∂(liouvillePhase 3 μ) =
      ∫ q in Ω ×ˢ univ, Real.exp (3 * μ q.1) * G (sphereLift μ q) := by
  have hμc := hμ.continuous
  have hwm : Measurable fun q : P3 => ENNReal.ofReal (liouvilleWeight 3 μ q.1) := by
    unfold liouvilleWeight; fun_prop
  have hSm : MeasurableSet (Ω ×ˢ (univ : Set E3)) := hΩ.prod MeasurableSet.univ
  have hBm := measurableSet_bandOver hμ hΩ
  -- integrals over the band are integrals over `Ω × ℝ³`
  have h1 : ∫ q in bandOver μ Ω, G q ∂(liouvillePhase 3 μ) =
      ∫ q in Ω ×ˢ univ, liouvilleWeight 3 μ q.1 * G q := by
    rw [liouvillePhase, setIntegral_withDensity_eq_setIntegral_toReal_smul hwm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hBm]
    refine (setIntegral_congr_fun hBm fun q _ => by
      rw [ENNReal.toReal_ofReal (liouvilleWeight_pos μ q.1).le, smul_eq_mul]).trans ?_
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm
      (fun q (hq : q ∈ bandOver μ Ω) => ⟨hq.1, mem_univ _⟩) fun q hq => ?_).symm
    have : G q = 0 := by
      by_contra h; exact hq.2 ⟨hq.1.1, hGE q h⟩
    rw [this, mul_zero]
  have hcpt : IsCompact (bandOver μ (closedBall (0 : E3) R)) :=
    isCompact_bandOver hμc (isCompact_closedBall _ _)
  have hint1 : IntegrableOn (fun q : P3 => liouvilleWeight 3 μ q.1 * G q) (Ω ×ˢ univ) := by
    have hc : Continuous fun q : P3 => liouvilleWeight 3 μ q.1 * G q := by
      unfold liouvilleWeight; fun_prop
    refine (hc.continuousOn.integrableOn_compact hcpt).of_forall_sdiff_eq_zero hSm fun q hq => ?_
    have : G q = 0 := by
      by_contra h; exact hq.2 ⟨hΩR hq.1.1, hGE q h⟩
    rw [this, mul_zero]
  have hLc : Continuous (sphereLift μ) :=
    (CurvedPestovFlowSolution3D.contDiff_sphereLift (n := 0) (hμ.of_le (by simp))).continuous
  have hint2 : IntegrableOn (fun q : P3 => Real.exp (3 * μ q.1) * G (sphereLift μ q))
      (Ω ×ˢ univ) := by
    have hc : Continuous fun q : P3 => Real.exp (3 * μ q.1) * G (sphereLift μ q) := by fun_prop
    refine (hc.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : E3) R).prod
      (isCompact_closedBall (0 : E3) 2))).of_forall_sdiff_eq_zero hSm fun q hq => ?_
    have : G (sphereLift μ q) = 0 := by
      by_contra h
      have hE := hGE _ h
      rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift] at hE
      refine hq.2 ⟨hΩR hq.1.1, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h2 : ‖q.2‖ ^ 2 ≤ 5 / 4 := hE.2
      nlinarith [norm_nonneg q.2]
    rw [this, mul_zero]
  rw [h1]
  rw [Measure.volume_eq_prod] at hint1 hint2 ⊢
  rw [setIntegral_prod _ hint1, setIntegral_prod _ hint2]
  refine setIntegral_congr_fun hΩ fun x _ => ?_
  simp only [Measure.restrict_univ, integral_const_mul]
  have h2 := Measure.integral_comp_smul (volume : Measure E3) (fun v => G (x, v))
    (Real.exp (-μ x))
  simp only [sphereLift]
  rw [h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc]
  congr 1
  rw [liouvilleWeight, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1; push_cast; ring

/-- **Nonnegative ray transforms are bounded by the trace.** With `μ`, `Ω`, `h`, `K` as in
`exists_tensor_stability` (no curvature hypothesis): there is one constant `C` such that every
continuous tensor `f` supported in `K` with `I f ≥ 0` over `Ω × S²` satisfies the bound below. -/
theorem exists_ray_average_bound {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {K : Set E3} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, Continuous (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      (∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor hμ hR f x s) →
        ∫ x in Ω, ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas ≤
          C * ∫ x in Ω, Real.exp (μ x) * ∑ i, f i i x := by
  have hμc := hμ.continuous
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  set A := bandOver μ Ω with hA
  have hAm : MeasurableSet A := measurableSet_bandOver hμ hΩo.measurableSet
  -- orbits visit the band over `Ω` only for `|t| ≤ T`
  have hTA : ∀ q ∈ A, ∀ t, conformalGeodesicFlow hμ hR t q ∈ A → |t| ≤ T := by
    intro q hq t ht
    by_contra hlt
    have h0 := eq_zero_of_le_abs hμ hR hh hfol hΩ hU (F := A.indicator fun _ => (1 : ℝ))
      (fun p hp => (mem_of_indicator_ne_zero hp).2) (fun p hp => (mem_of_indicator_ne_zero hp).1)
      (subset_closure hq.1) (not_le.1 hlt).le
    rw [indicator_of_mem ht] at h0
    exact one_ne_zero h0
  obtain ⟨c, hc, hvis⟩ := exists_visitTime_lower_bound hμ hR hΩo hK hKΩ hTA
  have hloc : IsLocallyFiniteMeasure (liouvillePhase 3 μ) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by unfold liouvilleWeight; fun_prop)
  have hfin : liouvillePhase 3 μ A ≠ ⊤ :=
    ((measure_mono fun q (hq : q ∈ bandOver μ Ω) =>
      (⟨hΩR hq.1, hq.2⟩ : q ∈ bandOver μ (closedBall (0 : E3) R))).trans_lt
      (isCompact_bandOver hμc (isCompact_closedBall (0 : E3) R)).measure_lt_top).ne
  -- lower bound for the weight
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (f := fun x => Real.exp (-(3 * μ x))) (by fun_prop)
  have hNe : ∀ x ∈ Ω, 1 ≤ N * Real.exp (3 * μ x) := fun x hx => by
    have h1 := (le_abs_self _).trans (hN x (hΩR hx))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (3 * μ x)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp [hR.le]))
  set c₁ := ∫ r in Ioi (0 : ℝ), r ^ 3 * cut (r ^ 2) with hc₁
  set c₂ := ∫ r in Ioi (0 : ℝ), r ^ 4 * cut (r ^ 2) with hc₂
  have hc₁0 : 0 < c₁ := radial_pos (by norm_num)
  have hc₂0 : 0 < c₂ := radial_pos (by norm_num)
  refine ⟨N * (c₁⁻¹ * (2 * T * (c₂ * sphMoment))),
    mul_nonneg hN0 (by have := sphMoment_pos; positivity), fun f hf hfK hI => ?_⟩
  have hfin1 : ∀ q : P3, q.1 ∈ closure Ω → ∀ t, T ≤ |t| →
      tensorDatum μ cut f (conformalGeodesicFlow hμ hR t q) = 0 := fun q hq t ht =>
    eq_zero_of_le_abs hμ hR hh hfol hΩ hU
      (fun p hp => (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).1)
      (fun p hp => hKΩ (tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK p hp).2) hq ht
  set F := tensorDatum μ cut f with hF
  have hFC : Continuous F := (contDiff_tensorDatum (n := 0) hμ (cut.contDiff)
    fun i j => contDiff_zero.2 (hf i j)).continuous
  have hFs : ∀ q, F q ≠ 0 → conformalEnergy μ q ∈ band ∧ q.1 ∈ K := fun q hq =>
    tensorDatum_support le_rfl le_rfl (fun _ => cut_band) hfK q hq
  obtain ⟨B, hB⟩ := (isCompact_bandOver hμc hK).exists_bound_of_continuousOn hFC.continuousOn
  have hB' : ∀ q, |F q| ≤ max B 0 := fun q => by
    by_cases h : F q = 0
    · rw [h, abs_zero]; exact le_max_right _ _
    · exact (hB q ⟨(hFs q h).2, (hFs q h).1⟩).trans (le_max_left _ _)
  -- the line integral is a continuous function over `Ω`
  set J : P3 → ℝ := CurvedPestovStability3D.chordIntegral hμ hR T F with hJdef
  have hJc : Continuous J := (CurvedPestovStability3D.contDiff_chordIntegral hμ hR 0 T
    (contDiff_zero.2 hFC)).continuous
  have hJ : ∀ q : P3, q.1 ∈ Ω → J q = ∫ t, F (conformalGeodesicFlow hμ hR t q) := fun q hq => by
    rw [hJdef, CurvedPestovStability3D.chordIntegral_eq hμ hR T hFC,
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hfin1 q (subset_closure hq) t ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  have hJE : ∀ q, J q ≠ 0 → conformalEnergy μ q ∈ band := fun q hq => by
    by_contra hE
    refine hq ?_
    rw [hJdef, CurvedPestovStability3D.chordIntegral_eq hμ hR T hFC]
    have : ∀ t, F (conformalGeodesicFlow hμ hR t q) = 0 := fun t => by
      by_contra h
      have := (hFs _ h).1
      rw [conformalGeodesicFlow_energy] at this; exact hE this
    simp [this]
  have hJL : ∀ x ∈ Ω, ∀ w, J (sphereLift μ (x, w)) =
      cut (‖w‖ ^ 2) * ‖w‖ * rayTensor hμ hR f x w := fun x hx w => by
    rw [hJ _ hx, hF, integral_tensorDatum_flow]
  have hJ1 : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → J (sphereLift μ (x, s)) = rayTensor hμ hR f x s :=
    fun x hx s hs => by rw [hJL x hx, hs, one_pow, cut_one, one_mul, one_mul]
  -- the flow estimate
  have key := setIntegral_chord_le (ν := liouvillePhase 3 μ) (φ := conformalGeodesicFlow hμ hR)
    (measurable_flow hμ hR) (conformalGeodesicFlow_add hμ hR) hAm hfin
    (measurePreserving_flow hμ hR hh hfol hΩ hΩR) hT0 hTA hFC.measurable hB'
    (fun q hq => ⟨hKΩ (hFs q hq).2, (hFs q hq).1⟩) hc
    (fun q hq => hvis q (hFs q hq).2 (hFs q hq).1) (fun q hq => by
      have hq1 : q = sphereLift μ (q.1, Real.exp (μ q.1) • q.2) := by
        simp [sphereLift, smul_smul, ← Real.exp_add]
      rw [hq1, hF, integral_tensorDatum_flow]
      set w := Real.exp (μ q.1) • q.2
      have hw : 0 ≤ rayTensor hμ hR f q.1 w := by
        have e : rayTensor hμ hR f q.1 w = rayTensor hμ hR f q.1 (‖w‖⁻¹ • w) := by
          by_cases h0 : w = 0
          · simp [h0]
          · have : ‖‖w‖⁻¹ • w‖ = 1 := by
              rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
            simp only [rayTensor, this, inv_one, one_smul]
        by_cases h0 : w = 0
        · have hE := hq.2
          rw [hq1, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift] at hE
          have : ‖w‖ ^ 2 = 0 := by simp [h0]
          have h34 : (3 / 4 : ℝ) ≤ ‖w‖ ^ 2 := hE.1
          linarith
        · rw [e]
          exact hI _ hq.1 _ (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
      exact mul_nonneg (mul_nonneg cut.nonneg (norm_nonneg _)) hw)
  -- both sides in polar coordinates
  have hcut : Continuous cut := cut.contDiff (n := 0).continuous
  have hLc : Continuous (sphereLift μ) :=
    (CurvedPestovFlowSolution3D.contDiff_sphereLift (n := 0) (hμ.of_le (by simp))).continuous
  have polar : ∀ (k : ℕ) (G g : P3 → ℝ), Continuous g → (∀ x ∈ Ω, ∀ w,
      Real.exp (3 * μ x) * G (sphereLift μ (x, w)) =
        cut (‖w‖ ^ 2) * ‖w‖ ^ k * g (x, ‖w‖⁻¹ • w)) → Continuous G →
      (∀ q, G q ≠ 0 → conformalEnergy μ q ∈ band) →
      ∫ q in A, G q ∂(liouvillePhase 3 μ) = (∫ r in Ioi (0 : ℝ), r ^ (k + 2) * cut (r ^ 2)) *
        ∫ x in Ω, ∫ s, g (x, (s : E3)) ∂sphMeas := by
    intro k G g hg hGg hG hGE
    rw [setIntegral_band hμ hΩo.measurableSet hΩR hG hGE]
    set ψ : ℝ → ℝ := fun r => cut (max r 0 ^ 2) * max r 0 ^ k with hψ
    have hψc : Continuous ψ := by fun_prop
    have := setIntegral_homExt hψc (a := 1 / 2) (b := 2) (by norm_num) (fun r hr => by
      simp only [hψ]; rw [cut_sq_small (le_max_right _ _) (max_lt hr (by norm_num)), zero_mul])
      (fun r hr => by
        simp only [hψ]; rw [cut_sq_large (lt_max_of_lt_left hr), zero_mul])
      hg hΩo.measurableSet hΩR
    have e1 : ∫ q in Ω ×ˢ univ, Real.exp (3 * μ q.1) * G (sphereLift μ q) =
        ∫ q in Ω ×ˢ univ, homExt ψ g q :=
      setIntegral_congr_fun (hΩo.measurableSet.prod MeasurableSet.univ) fun q hq => by
        simp only [homExt, dirMap, hψ, max_eq_left (norm_nonneg q.2)]
        exact hGg q.1 hq.1 q.2
    rw [e1, this]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have : max r 0 = r := max_eq_left (mem_Ioi.1 hr).le
    simp only [hψ, this]; ring
  have hdir : ∀ w : E3, cut (‖w‖ ^ 2) ≠ 0 → w ≠ 0 := fun w hw h0 => by
    have := (cut_band hw).1; rw [h0] at this; norm_num at this
  have hu : ∀ w : E3, w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun w h0 => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have pL := polar 1 J (fun q => Real.exp (3 * μ q.1) * J (sphereLift μ q)) (by fun_prop)
    (fun x hx w => by
      by_cases h : cut (‖w‖ ^ 2) = 0
      · simp only [hJL x hx, h, zero_mul, mul_zero]
      · have h1 := hu w (hdir w h)
        have e : rayTensor hμ hR f x (‖w‖⁻¹ • w) = rayTensor hμ hR f x w := by
          simp only [rayTensor, h1, inv_one, one_smul]
        rw [hJ1 x hx _ h1, hJL x hx, e]; ring) hJc hJE
  have pR := polar 2 F (fun q => Real.exp (μ q.1) * ∑ i, ∑ j, f i j q.1 * q.2 i * q.2 j)
    (by fun_prop) (fun x hx w => by
      have hx3 : Real.exp (3 * μ x) * Real.exp (-μ x) ^ 2 = Real.exp (μ x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hF, tensorDatum_sphereLift, ← hx3]
      by_cases h : cut (‖w‖ ^ 2) = 0
      · simp only [h, zero_mul, mul_zero]
      · have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (hdir w h)
        simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        field_simp) hFC (fun q hq => (hFs q hq).1)
  have eL : ∫ q in A, ∫ t, F (conformalGeodesicFlow hμ hR t q) ∂volume ∂(liouvillePhase 3 μ) =
      ∫ q in A, J q ∂(liouvillePhase 3 μ) :=
    setIntegral_congr_fun hAm fun q hq => (hJ q hq.1).symm
  rw [eL, pL, pR] at key
  have eR : ∫ x in Ω, ∫ s, Real.exp (μ x) * ∑ i, ∑ j, f i j x * (s : E3) i * (s : E3) j ∂sphMeas =
      sphMoment * ∫ x in Ω, Real.exp (μ x) * ∑ i, f i i x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩo.measurableSet fun x _ => ?_
    simp only [integral_const_mul, integral_sphere_quad]; ring
  simp only [] at key
  rw [eR] at key
  -- remove the weight on the left
  have hgc : Continuous fun q : P3 => Real.exp (3 * μ q.1) * J (sphereLift μ q) := by fun_prop
  have hSc : ∀ {g : P3 → ℝ}, Continuous g → Continuous fun x => ∫ s, g (x, (s : E3)) ∂sphMeas :=
    fun {g} hg => by
      have := continuous_parametric_integral_of_continuous (μ := sphMeas)
        (f := fun (x : E3) (s : sphere (0 : E3) 1) => g (x, (s : E3))) (by
          exact hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        (s := univ) isCompact_univ
      simpa using this
  have hio : ∀ {G : E3 → ℝ}, Continuous G → IntegrableOn G Ω := fun hG =>
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR
  have e0 : ∫ x in Ω, ∫ s, rayTensor hμ hR f x (s : E3) ∂sphMeas =
      ∫ x in Ω, ∫ s, J (sphereLift μ (x, (s : E3))) ∂sphMeas :=
    setIntegral_congr_fun hΩo.measurableSet fun x hx =>
      integral_congr_ae (ae_of_all _ fun s => (hJ1 x hx s (by simp)).symm)
  have e2 : ∫ x in Ω, ∫ s, J (sphereLift μ (x, (s : E3))) ∂sphMeas ≤
      N * ∫ x in Ω, ∫ s, Real.exp (3 * μ x) * J (sphereLift μ (x, (s : E3))) ∂sphMeas := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hio (hSc (hJc.comp hLc)))
      ((hio (hSc hgc)).const_mul _) hΩo.measurableSet fun x hx => ?_
    rw [integral_const_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (integral_nonneg fun s => ?_) (hNe x hx)
    rw [hJ1 x hx s (by simp)]; exact hI x hx s (by simp)
  rw [e0]
  refine e2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hN0
  rw [mul_assoc, le_inv_mul_iff₀ hc₁0]
  calc _ ≤ _ := key
    _ = _ := by ring

end Average

end

end MathlibExt.Analysis.Scattering.CurvedRayAverage3D
