/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSantalo3D

/-!
# Croke's Volume Corollary with Unit-Speed Travel Times (AH66H, rung G5-unit)

`volume_eq_of_travelTime_eq` (G5a, `MetricSantalo3D`) compares the travel times of the geodesic
flow of `g = G⁻¹` on a whole energy band. Here the data are the usual **unit-speed** ones: the
shell `H = ½ ⟨ξ, G ξ⟩ = 1/2`, on which `⟨ẋ, g ẋ⟩ = 1` (`metricFlow_unitSpeed_metric`).

The bridge is the scaling `ξ ↦ r ξ`: `H` is quadratic in `ξ`, so the trajectory of `(x, r ξ)` is
the trajectory of `(x, ξ)` run `r` times faster, with momentum scaled by `r` (`metricFlow_smul`).

## Main results
* `metricFlow_smul`: `φ_u(x, r ξ) = (x(r u), r ξ(r u))` while the slower trajectory stays in the
  ball where the cut-off is `1`.
* `isNonTrappingBandMetric_of_unit`: non-trapping on the unit shell implies non-trapping on the
  band `[3/8, 5/8]`.
* `travelTimeH_pos`: inward boundary data have a positive travel time.
* `metricTravelTime_smul`: `τ(x, r ξ) = τ(x, ξ) / r` for inward data.
* `volume_eq_of_unitTravelTime_eq` (**Croke**): two metrics that agree on `∂Q_L`, are non-trapping
  on the unit shell and have the same unit-speed travel time at every inward unit boundary datum
  give `Q_L` the same Riemannian volume.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-! ## Scaling the momentum -/

lemma metricHam_smul (G : Ed d → Ed d →L[ℝ] Ed d) (x ξ : Ed d) (r : ℝ) :
    metricHam G (x, r • ξ) = r ^ 2 * metricHam G (x, ξ) := by
  simp only [metricHam, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `∂_x H(x, r ξ) = r² ∂_x H(x, ξ)`: `H` is homogeneous of degree `2` in `ξ`. -/
lemma posGrad_metricHam_smul {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (x ξ : Ed d)
    (r : ℝ) : posGrad (metricHam G) (x, r • ξ) = r ^ 2 • posGrad (metricHam G) (x, ξ) := by
  have hd := (contDiff_metricHam hG.smooth).differentiable (by simp)
  set S : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod (r • ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
  have hS : ∀ q : Phase d, S q = (q.1, r • q.2) := fun q => rfl
  have hfun : metricHam G ∘ S = fun q => r ^ 2 * metricHam G q :=
    funext fun q => by simp only [Function.comp_apply, hS, metricHam_smul]
  have h1 := (hd (S (x, ξ))).hasFDerivAt.comp (x, ξ) S.hasFDerivAt
  rw [hfun] at h1
  have h3 := h1.unique ((hd (x, ξ)).hasFDerivAt.const_mul (r ^ 2))
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad, real_inner_smul_left, inner_posGrad]
  have := congrArg (fun A : Phase d →L[ℝ] ℝ => A (a, 0)) h3
  simpa [hS] using this

lemma hamField_metricHam_smul {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (x ξ : Ed d)
    (r : ℝ) : hamField (metricHam G) (x, r • ξ) =
      (r • (hamField (metricHam G) (x, ξ)).1, r ^ 2 • (hamField (metricHam G) (x, ξ)).2) := by
  simp only [hamField, momGrad_metricHam hG, map_smul, posGrad_metricHam_smul hG, smul_neg]

section Scaling

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Momentum scaling = time scaling**: if the trajectory of `q` stays in `closedBall 0 R` on
`[0, T]`, then `φ_u(x, r ξ) = (x(r u), r ξ(r u))` for `u ∈ [0, T / r]`, as long as both energies
are in the band `[3/8, 5/8]`. -/
theorem metricFlow_smul {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {r : ℝ}
    (hr : 0 < r) (hrq : r ^ 2 * metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {T : ℝ}
    (hball : ∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q).1‖ ≤ R) :
    ∀ u ∈ Icc 0 (T / r), metricFlow hG hR u (q.1, r • q.2) =
      ((metricFlow hG hR (r * u) q).1, r • (metricFlow hG hR (r * u) q).2) := by
  set γ : ℝ → Phase d := fun u =>
    ((metricFlow hG hR (r * u) q).1, r • (metricFlow hG hR (r * u) q).2)
  have hq' : metricHam G (q.1, r • q.2) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_smul]; exact hrq
  have hγ0 : γ 0 = (q.1, r • q.2) := by simp [γ, metricFlow_zero]
  have hru : ∀ u ∈ Icc 0 (T / r), r * u ∈ Icc 0 T := fun u hu =>
    ⟨mul_nonneg hr.le hu.1, by have := hu.2; rw [le_div_iff₀ hr] at this; linarith⟩
  have hγ : ∀ s ∈ Icc 0 (T / r), ‖(γ s).1‖ ≤ R ∧ HasDerivAt γ (hamField (metricHam G) (γ s)) s := by
    intro u hu
    refine ⟨hball _ (hru u hu), ?_⟩
    have hW := hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
      (isCoerciveOn_metricHam hG R) hq (hball _ (hru u hu))
    have hc : HasDerivAt (fun u => metricFlow hG hR (r * u) q)
        (r • hamField (metricHam G) (metricFlow hG hR (r * u) q)) u := by
      have := hW.scomp u ((hasDerivAt_id u).const_mul r)
      rw [mul_one] at this
      exact this
    set Lr : Phase d →L[ℝ] Phase d :=
      (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod (r • ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
    have hd' := Lr.hasFDerivAt.comp_hasDerivAt u hc
    have hfun : γ = Lr ∘ fun u => metricFlow hG hR (r * u) q := by
      funext u; simp [γ, Lr]
    rw [hfun]
    refine hd'.congr_deriv ?_
    change Lr (r • hamField (metricHam G) (metricFlow hG hR (r * u) q)) =
      hamField (metricHam G) (Lr (metricFlow hG hR (r * u) q))
    have hL : Lr (metricFlow hG hR (r * u) q) =
        ((metricFlow hG hR (r * u) q).1, r • (metricFlow hG hR (r * u) q).2) := rfl
    rw [hL, hamField_metricHam_smul hG]
    simp only [Lr, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
      smul_smul, sq]
  intro u hu
  exact (hamFlow_eq_of_hamilton (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
    hq' hγ0 hγ u hu).symm

/-- **Unit-shell non-trapping implies band non-trapping** (rescale `ξ`). -/
theorem isNonTrappingBandMetric_of_unit (hd : 0 < d) {L : ℝ} (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) :
    IsNonTrappingBandMetric hG hR L (3 / 8) (5 / 8) := by
  intro q hq hE
  set hH := contDiff_metricHam hG.smooth
  set hc := isCoerciveOn_metricHam hG R
  set e := metricHam G q
  set r := Real.sqrt (2 * e)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith [hE.1])
  have hr2 : r ^ 2 = 2 * e := Real.sq_sqrt (by linarith [hE.1])
  set q₁ : Phase d := (q.1, r⁻¹ • q.2)
  have hE₁ : metricHam G q₁ = 1 / 2 := by
    have h := metricHam_smul G q.1 q.2 r⁻¹
    change metricHam G q₁ = r⁻¹ ^ 2 * e at h
    rw [h, inv_pow, hr2]
    field_simp [show e ≠ 0 by linarith [hE.1]]
  have hE₁' : metricHam G q₁ ∈ Icc (1 / 2 : ℝ) (1 / 2) := ⟨hE₁.ge, hE₁.le⟩
  obtain ⟨h0, hout⟩ := hamExitTime_mem hH hR hc hNT (q := q₁) hq hE₁'
  set τ := hamExitTime hH hR hc L q₁
  have hball : ∀ s ∈ Icc 0 τ, ‖(metricFlow hG hR s q₁).1‖ ≤ R := by
    intro s hs
    have hcl : (metricFlow hG hR s q₁).1 ∈ closure (openCube d L) := by
      rcases hs.2.lt_or_eq with h | h
      · exact subset_closure (mem_openCube_of_lt_hamExitTime hH hR hc hs.1 h)
      · rw [h]
        exact frontier_subset_closure (hamExitTime_mem_frontier hH hR hc hNT (q := q₁) hq hE₁')
    have := norm_le_of_mem_closure_openCube hd hcl
    linarith
  have hsc := metricFlow_smul hG hR (q := q₁) (by rw [hE₁]; norm_num) hr
    (by rw [hE₁, hr2]; constructor <;> linarith [hE.1, hE.2]) hball (τ / r)
    ⟨div_nonneg h0 hr.le, le_rfl⟩
  have hq₁ : ((q₁.1, r • q₁.2) : Phase d) = q := by
    simp [q₁, smul_smul, mul_inv_cancel₀ hr.ne']
  refine ⟨τ / r, div_nonneg h0 hr.le, ?_⟩
  change (metricFlow hG hR (τ / r) q).1 ∉ openCube d L
  rw [← hq₁, hsc, mul_div_cancel₀ _ hr.ne']
  exact hout

end Scaling

/-! ## Travel times of inward data -/

/-- Inward boundary data in the band have a **positive travel time**: the trajectory enters the
cube immediately. -/
theorem travelTimeH_pos {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
    (hc : IsCoerciveOn H R) {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8) (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q ∈ inflowSetH H L a b) : 0 < travelTimeH hH hR hc L q := by
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hqR : ‖q.1‖ ≤ R := faceBase_mem_closedBall hL.le hRL hface
  have hW : (hamCutoffField H hR q).1 = momGrad H q :=
    momGrad_fst_hamCutoffField hR hqR ⟨ha.trans hE.1, hE.2.trans hb⟩
  set x : ℝ → Ed d := fun t => (hamFlow hH hR hc t q).1
  have hx0 : x 0 = q.1 := by simp [x, hamFlow_zero]
  have hxc : Continuous x := continuous_hamFlow_fst hH hR hc q
  have hcoord : ∀ j : Fin d, Continuous fun t => x t j := fun j =>
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hxc
  -- the normal coordinate moves inward
  set g : ℝ → ℝ := fun t => faceSign s * x t i
  have hg : HasDerivAt g (faceSign s * momGrad H q i) 0 := by
    have h0 := hamFlow_hasDerivAt hH hR hc q 0
    rw [hamFlow_zero] at h0
    have h1 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 h0)
    have h2 := ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1)
    have h3 := h2.const_mul (faceSign s)
    simpa [g, x, hW] using h3
  have hg0 : g 0 = L / 2 := by
    simp only [g, hx0, hface.1]
    rw [← mul_div_assoc, ← mul_assoc, faceSign_mul_self, one_mul]
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < L / 2 := by
    have hneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope g 0 t < 0 := hslope.eventually (gt_mem_nhds hinw)
    have hneg' := nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi 0) => ne_of_gt ht) hneg
    filter_upwards [hneg', self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, sub_zero] at ht
    have := (div_neg_iff.1 ht)
    have htpos' : 0 < t := htpos
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2 (not_lt.2 htpos'.le)
    · linarith [hg0]
  have hgt : ∀ᶠ t in 𝓝 (0 : ℝ), -(L / 2) < g t := by
    have hgc : Continuous g := continuous_const.mul (hcoord i)
    exact hgc.continuousAt.eventually (lt_mem_nhds (by rw [hg0]; linarith))
  have hother : ∀ j, j ≠ i → ∀ᶠ t in 𝓝 (0 : ℝ), |x t j| < L / 2 := fun j hj =>
    ((hcoord j).abs.continuousAt).eventually
      (gt_mem_nhds (by simpa [hx0] using hface.2 j hj))
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ openCube d L := by
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j : Fin d, |x t j| < L / 2 := by
      refine Filter.eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · subst hj
        filter_upwards [hlt, nhdsWithin_le_nhds hgt] with t h1 h2
        have h3 : |g t| < L / 2 := abs_lt.2 ⟨h2, h1⟩
        simpa [g, abs_mul, abs_faceSign] using h3
      · exact nhdsWithin_le_nhds (hother j hj)
    exact hall
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hin
  have hε' : 0 < ε := hε
  have hhalf : ε / 2 ∈ insideTimesH hH hR hc L q :=
    ⟨by linarith, fun u hu => hεsub ⟨hu.1, by linarith [hu.2]⟩⟩
  rw [insideTimesH_eq_Ioo hH hR hc hNT hE] at hhalf
  exact hhalf.1.trans hhalf.2

section Metric

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Travel-time scaling**: for inward data `q` and `(x, r ξ)` both in the band,
`τ(x, r ξ) = τ(x, ξ) / r`. -/
theorem metricTravelTime_smul (hd : 0 < d) {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT : IsNonTrappingBandMetric hG hR L (3 / 8) (5 / 8)) {q : Phase d}
    (hq : q ∈ inflowSetH (metricHam G) L (3 / 8) (5 / 8)) {r : ℝ} (hr : 0 < r)
    (hrq : ((q.1, r • q.2) : Phase d) ∈ inflowSetH (metricHam G) L (3 / 8) (5 / 8)) :
    metricTravelTime hG hR L (q.1, r • q.2) = metricTravelTime hG hR L q / r := by
  set hH := contDiff_metricHam hG.smooth
  set hc := isCoerciveOn_metricHam hG R
  set τ := metricTravelTime hG hR L q
  obtain ⟨hfr, hE, hτ0, hinside, hend⟩ := inflowChordH_of_mem hH hR hc hL hNT hq
  have hball : ∀ s ∈ Icc 0 τ, ‖(metricFlow hG hR s q).1‖ ≤ R := by
    intro s hs
    have hcl : (metricFlow hG hR s q).1 ∈ closure (openCube d L) := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, metricFlow_zero]; exact frontier_subset_closure hfr
      rcases hs.2.lt_or_eq with h' | h'
      · exact subset_closure (hinside s ⟨h, h'⟩)
      · rw [h']; exact frontier_subset_closure hend
    have := norm_le_of_mem_closure_openCube hd hcl
    linarith
  have hrE : r ^ 2 * metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    have := hrq.2; rwa [metricHam_smul] at this
  have hsc := metricFlow_smul hG hR hE hr hrE hball
  set τ' := metricTravelTime hG hR L (q.1, r • q.2)
  have hins' := insideTimesH_eq_Ioo hH hR hc hNT hrq.2
  have hτpos := travelTimeH_pos hH hR hc hL hRL le_rfl le_rfl hNT hq
  have hτr : 0 < τ / r := div_pos hτpos hr
  -- every time in `(0, τ / r)` is an inside time of the fast trajectory
  have hsub : ∀ t ∈ Ioo 0 (τ / r), t ∈ insideTimesH hH hR hc L (q.1, r • q.2) := by
    intro t ht
    refine ⟨ht.1, fun u hu => ?_⟩
    have huI : u ∈ Icc 0 (τ / r) := ⟨hu.1.le, hu.2.trans ht.2.le⟩
    change (metricFlow hG hR u (q.1, r • q.2)).1 ∈ openCube d L
    rw [hsc u huI]
    refine hinside _ ⟨mul_pos hr hu.1, ?_⟩
    have := hu.2.trans_lt ht.2
    rw [lt_div_iff₀ hr] at this; linarith
  have hge : τ / r ≤ τ' := by
    by_contra hlt; push Not at hlt
    have hτ'0 : 0 ≤ τ' := Real.sInf_nonneg fun _ hu => hu.1.le
    have hm := hsub ((τ' + τ / r) / 2) ⟨by linarith, by linarith⟩
    rw [hins'] at hm
    linarith [hm.2]
  refine le_antisymm ?_ hge
  by_contra hlt; push Not at hlt
  have hm : τ / r ∈ insideTimesH hH hR hc L (q.1, r • q.2) := by
    rw [hins']; exact ⟨hτr, hlt⟩
  have hout : (metricFlow hG hR (τ / r) (q.1, r • q.2)).1 ∉ openCube d L := by
    rw [hsc _ ⟨hτr.le, le_rfl⟩, mul_div_cancel₀ _ hr.ne']
    exact ((isOpen_openCube L).frontier_eq ▸ hend).2
  exact hout (hm.2 _ ⟨hτr, le_rfl⟩)

include hG in
/-- Scaling inward data keeps it inward. -/
lemma smul_mem_inflowSetH {L a b a' b' : ℝ} {q : Phase d}
    (hq : q ∈ inflowSetH (metricHam G) L a b) {r : ℝ} (hr : 0 < r)
    (hE : r ^ 2 * metricHam G q ∈ Icc a' b') :
    ((q.1, r • q.2) : Phase d) ∈ inflowSetH (metricHam G) L a' b' := by
  obtain ⟨⟨i, s, hface, hinw⟩, -⟩ := hq
  refine ⟨⟨i, s, hface, ?_⟩, by rw [metricHam_smul]; exact hE⟩
  rw [momGrad_metricHam hG] at hinw ⊢
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  nlinarith

end Metric

/-- Inward data of `G₁` are inward data of `G₂` when the cometrics agree on the boundary. -/
lemma inflowSetH_metricHam_congr {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) {L : ℝ} (hL : 0 < L)
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y) {a b : ℝ} {q : Phase d}
    (hq : q ∈ inflowSetH (metricHam G₁) L a b) : q ∈ inflowSetH (metricHam G₂) L a b := by
  obtain ⟨⟨i, s, hface, hinw⟩, hE⟩ := hq
  have hG := hbd _ (openFace_subset_frontier hL i s hface)
  refine ⟨⟨i, s, hface, ?_⟩, ?_⟩
  · rw [momGrad_metricHam hG₁, hG] at hinw; rwa [momGrad_metricHam hG₂]
  · simpa [metricHam, hG] using hE

/-- **Croke's volume corollary, unit-speed data** (G5-unit). Two smooth metrics `g₁ = G₁⁻¹`,
`g₂ = G₂⁻¹` on `ℝ^d` (`d ≥ 1`) that agree on the boundary of the cube `Q_L`, are non-trapping on
the unit shell `½ ⟨ξ, G ξ⟩ = 1/2` (unit `g`-speed) and have the same unit-speed travel time at
every inward unit boundary datum, give `Q_L` the same Riemannian volume:
`∫_{Q_L} √det g₁ = ∫_{Q_L} √det g₂` (written `1 / √det Gₖ`). -/
theorem volume_eq_of_unitTravelTime_eq (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (hτ : ∀ q ∈ inflowSetH (metricHam G₁) L (1 / 2) (1 / 2),
      metricTravelTime hG₁ hR L q = metricTravelTime hG₂ hR L q) :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  have hB₁ := isNonTrappingBandMetric_of_unit hG₁ hR hd hRL hNT₁
  have hB₂ := isNonTrappingBandMetric_of_unit hG₂ hR hd hRL hNT₂
  refine volume_eq_of_travelTime_eq hd hG₁ hG₂ hR hL hRL le_rfl (by norm_num) le_rfl hB₁ hB₂ hbd ?_
  filter_upwards [ae_mem_inflowSetH (contDiff_metricHam hG₁.smooth) L (3 / 8) (5 / 8)] with q hq
  set e := metricHam G₁ q
  have he : e ∈ Icc (3 / 8 : ℝ) (5 / 8) := hq.2
  set r := Real.sqrt (2 * e)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith [he.1])
  have hr2 : r ^ 2 = 2 * e := Real.sq_sqrt (by linarith [he.1])
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hE₁ : r⁻¹ ^ 2 * e = 1 / 2 := by
    rw [inv_pow, hr2]; field_simp [show e ≠ 0 by linarith [he.1]]
  set q₁ : Phase d := (q.1, r⁻¹ • q.2)
  have hq₁q : ((q₁.1, r • q₁.2) : Phase d) = q := by
    simp [q₁, smul_smul, mul_inv_cancel₀ hr.ne']
  have hEq₁ : metricHam G₁ q₁ = 1 / 2 := by rw [metricHam_smul]; exact hE₁
  have hunit : q₁ ∈ inflowSetH (metricHam G₁) L (1 / 2) (1 / 2) :=
    smul_mem_inflowSetH hG₁ hq hri (by rw [hE₁]; exact ⟨le_rfl, le_rfl⟩)
  have hband₁ : q₁ ∈ inflowSetH (metricHam G₁) L (3 / 8) (5 / 8) :=
    smul_mem_inflowSetH hG₁ hq hri (by rw [hE₁]; norm_num)
  have hq₂ := inflowSetH_metricHam_congr hG₁ hG₂ hL hbd hq
  have hband₂ := inflowSetH_metricHam_congr hG₁ hG₂ hL hbd hband₁
  have hrE₁ : ((q₁.1, r • q₁.2) : Phase d) ∈ inflowSetH (metricHam G₁) L (3 / 8) (5 / 8) :=
    hq₁q ▸ hq
  have hrE₂ : ((q₁.1, r • q₁.2) : Phase d) ∈ inflowSetH (metricHam G₂) L (3 / 8) (5 / 8) :=
    hq₁q ▸ hq₂
  have h₁ := metricTravelTime_smul hG₁ hR hd hL hRL hB₁ hband₁ hr hrE₁
  have h₂ := metricTravelTime_smul hG₂ hR hd hL hRL hB₂ hband₂ hr hrE₂
  rw [hq₁q] at h₁ h₂
  rw [h₁, h₂, hτ q₁ hunit]

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
