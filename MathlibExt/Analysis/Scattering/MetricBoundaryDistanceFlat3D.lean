/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDistance3D
public import MathlibExt.Analysis.Scattering.ConformalChordCalibration3D

/-!
# Flat Witness for the Boundary-Distance Hypotheses (AH66H, rung G5b-B6)

The named hypotheses of `unitTravelTime_eq_of_boundaryDist_eq` hold for the Euclidean metric
`G = g = I` on the cube, so the capstone is not vacuous:
* `riemDist_flat`: in the closed (convex) cube, `d_I(p, p') = ‖p' - p‖`;
* `metricChordsMinimize_flat`: unit inflow chords are minimizing;
* `hasBoundaryFirstVariation_flat`: both halves of the first-variation hypothesis, including the
  tangent alternative for targets on the face of the start point.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## The flat distance in the cube -/

/-- The Euclidean metric as a matrix field. -/
noncomputable abbrev flatMetric (d : ℕ) : AnisoMatR d := expConformalMetric fun _ => (0 : ℝ)

lemma flatMetric_mulVec (x v : Ed d) :
    (flatMetric d x).mulVec ((flatCometric d) x v).ofLp = v.ofLp := by
  simp [expConformalMetric, flatCometric]

lemma riemSpeed_flat (x v : Ed d) : riemSpeed (flatMetric d) x v = ‖v‖ := by
  rw [riemSpeed_expConformalMetric]; simp

lemma convex_openCube (L : ℝ) : Convex ℝ (openCube d L) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i; have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < L / 2 := by
        rcases ha.lt_or_eq with ha' | ha'
        · nlinarith [abs_nonneg (y i), mul_le_mul_of_nonneg_left hyi.le hb]
        · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hyi

/-- **Flat distance**: in the closed cube, the Euclidean `riemDist` is the Euclidean norm. -/
theorem riemDist_flat {L : ℝ} {p p' : Ed d} (hp : p ∈ closure (openCube d L))
    (hp' : p' ∈ closure (openCube d L)) :
    riemDist (closure (openCube d L)) (flatMetric d) p p' = ‖p' - p‖ := by
  set γ : ℝ → Ed d := fun s => p + s • (p' - p)
  have hγd : ∀ s, HasDerivAt γ (p' - p) s := fun s => by
    have := ((hasDerivAt_id s).smul_const (p' - p)).const_add p
    simpa [γ] using this
  have hγ : AdmissibleCurve (closure (openCube d L)) p p' γ := by
    refine ⟨by simp [γ], by simp [γ], fun s hs => ?_, by fun_prop⟩
    have hconv := (convex_openCube (d := d) L).closure
    have := hconv hp hp' (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    simp only [γ, smul_sub, sub_smul, one_smul]; abel
  have hlen : riemCurveLen (flatMetric d) γ 0 1 = ‖p' - p‖ := by
    rw [riemCurveLen]
    simp only [riemSpeed_flat, fun s => (hγd s).deriv]
    simp
  have hlow : ∀ δ : ℝ → Ed d, AdmissibleCurve (closure (openCube d L)) p p' δ →
      ‖p' - p‖ ≤ riemCurveLen (flatMetric d) δ 0 1 := by
    intro δ hδ
    rcases eq_or_ne p' p with h | h
    · rw [h, sub_self, norm_zero]; exact riemCurveLen_nonneg _ _
    set w : Ed d := ‖p' - p‖⁻¹ • (p' - p)
    have hn : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have hcal : IsCalibration (fun _ => (0 : ℝ)) (closure (openCube d L)) (innerSL ℝ w) := by
      refine ⟨(innerSL ℝ w).contDiff, fun x _ => ?_⟩
      rw [ContinuousLinearMap.fderiv, innerSL_apply_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne', Real.exp_zero]
    have := sub_le_riemCurveLen continuous_const hcal hδ
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_right, inner_smul_left,
      real_inner_self_eq_norm_sq] at this
    simp only [conj_trivial] at this
    convert this using 1
    field_simp
  refine le_antisymm ?_ ?_
  · rw [← hlen]; exact riemDist_le_riemCurveLen hγ
  · refine le_csInf ⟨_, γ, hγ, rfl⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact hlow δ hδ

/-! ## Flat unit trajectories -/

section Flat

variable {R : ℝ} (hR : 0 < R) {L : ℝ}

/-- For `‖ξ‖ = 1`, the flat flow from a point of the closed cube is the straight line for
`0 ≤ s ≤ √d L`, when `3 √d L / 2 ≤ R`. -/
lemma metricFlow_flat_unit (hd : 0 < d) (hRL : 3 * Real.sqrt d * L / 2 ≤ R)
    {x ξ : Ed d} (hx : x ∈ closure (openCube d L)) (hξ : ‖ξ‖ = 1) {s : ℝ}
    (hs : s ∈ Icc 0 (Real.sqrt d * L)) :
    metricFlow (isCometric_flat d) hR s (x, ξ) = (x + s • ξ, ξ) := by
  refine metricFlow_flat hR hξ (T := Real.sqrt d * L) (fun t ht => ?_) s hs
  have hxn := norm_le_of_mem_closure_openCube hd hx
  calc ‖x + t • ξ‖ ≤ ‖x‖ + ‖t • ξ‖ := norm_add_le _ _
    _ = ‖x‖ + t := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg ht.1]
    _ ≤ Real.sqrt d * (L / 2) + Real.sqrt d * L := add_le_add hxn ht.2
    _ = 3 * Real.sqrt d * L / 2 := by ring
    _ ≤ R := hRL

/-- **Flat travel time** of a straight unit chord: if the line `x + t η` is inside the open cube
for `0 < t < ℓ` and outside at `t = ℓ ≤ √d L`, the travel time of `(x, η)` is `ℓ`. -/
lemma metricTravelTime_flat_eq (hd : 0 < d) (hRL : 3 * Real.sqrt d * L / 2 ≤ R)
    {x η : Ed d} (hx : x ∈ closure (openCube d L)) (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ Real.sqrt d * L) (hin : ∀ t ∈ Ioo 0 ℓ, x + t • η ∈ openCube d L)
    (hout : x + ℓ • η ∉ openCube d L) :
    metricTravelTime (isCometric_flat d) hR L (x, η) = ℓ := by
  have hmem : ℓ ∈ {t | 0 < t ∧ (hamFlow (contDiff_metricHam (isCometric_flat d).smooth) hR
      (isCoerciveOn_metricHam (isCometric_flat d) R) t (x, η)).1 ∉ openCube d L} := by
    refine ⟨hℓ0, ?_⟩
    change (metricFlow (isCometric_flat d) hR ℓ (x, η)).1 ∉ _
    rw [metricFlow_flat_unit hR hd hRL hx hη ⟨hℓ0.le, hℓ⟩]; exact hout
  refine le_antisymm (csInf_le ⟨0, fun _ ht => ht.1.le⟩ hmem) (le_csInf ⟨ℓ, hmem⟩ ?_)
  rintro t ⟨ht0, ht⟩
  by_contra hlt; push Not at hlt
  change (metricFlow (isCometric_flat d) hR t (x, η)).1 ∉ _ at ht
  rw [metricFlow_flat_unit hR hd hRL hx hη ⟨ht0.le, hlt.le.trans hℓ⟩] at ht
  exact ht (hin t ⟨ht0, hlt⟩)

/-- Flat non-trapping on the unit shell. -/
lemma isNonTrappingBandMetric_flat_unit (hd : 0 < d) (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    IsNonTrappingBandMetric (isCometric_flat d) hR L (1 / 2) (1 / 2) := fun q hq hE =>
  isNonTrappingBandH_flat hd hR hRL q hq ⟨by linarith [hE.1], by linarith [hE.2]⟩

lemma norm_eq_one_of_unit {q : Phase d}
    (hE : metricHam (flatCometric d) q ∈ Icc (1 / 2 : ℝ) (1 / 2)) :
    ‖q.2‖ = 1 := by
  have h : 1 / 2 * ‖q.2‖ ^ 2 = 1 / 2 := by
    rw [← metricHam_flat]; exact le_antisymm hE.2 hE.1
  have h2 : ‖q.2‖ ^ 2 = 1 := by linarith
  have := norm_nonneg q.2
  nlinarith [sq_nonneg (‖q.2‖ - 1)]

/-- The flat exit point of a unit inflow datum is `x + τ ξ`, with `0 < τ ≤ √d L`. -/
lemma metricExitPoint_flat (hd : 0 < d) (hL : 0 < L) (hRL : 3 * Real.sqrt d * L / 2 ≤ R)
    {q : Phase d} (hq : q ∈ unitInflow (G := flatCometric d) L) :
    0 < metricTravelTime (isCometric_flat d) hR L q ∧
      metricTravelTime (isCometric_flat d) hR L q ≤ Real.sqrt d * L ∧
      metricExitPoint (isCometric_flat d) hR L q =
        q.1 + metricTravelTime (isCometric_flat d) hR L q • q.2 := by
  have hRL' : Real.sqrt d * L / 2 ≤ R := by
    have : 0 ≤ Real.sqrt d * L := mul_nonneg (Real.sqrt_nonneg _) hL.le; linarith
  have hNT := isNonTrappingBandMetric_flat_unit hR (L := L) hd hRL
  have hpos := travelTimeH_pos (contDiff_metricHam (isCometric_flat d).smooth) hR
    (isCoerciveOn_metricHam (isCometric_flat d) R) hL hRL' (by norm_num) (by norm_num) hNT hq
  have hξ := norm_eq_one_of_unit hq.2
  have hx : q.1 ∈ closure (openCube d L) :=
    frontier_subset_closure (openFace_subset_frontier hL _ _ hq.1.choose_spec.choose_spec.1)
  set T := Real.sqrt d * L
  have hT : (metricFlow (isCometric_flat d) hR T q).1 ∉ openCube d L := by
    rw [show q = (q.1, q.2) from rfl, metricFlow_flat_unit hR hd hRL hx hξ ⟨by positivity, le_rfl⟩]
    intro hin
    have hlt := norm_lt_of_mem_openCube hd hin
    have hxn := norm_le_of_mem_closure_openCube hd hx
    have hge : T - ‖q.1‖ ≤ ‖q.1 + T • q.2‖ := by
      have := norm_sub_norm_le (T • q.2) (-q.1)
      rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg (by positivity), norm_neg,
        sub_neg_eq_add, add_comm] at this
      exact this
    have : Real.sqrt d * (L / 2) = T / 2 := by ring
    linarith
  have hle : metricTravelTime (isCometric_flat d) hR L q ≤ T :=
    csInf_le ⟨0, fun _ ht => ht.1.le⟩ ⟨by positivity, hT⟩
  refine ⟨hpos, hle, ?_⟩
  rw [metricExitPoint, show q = (q.1, q.2) from rfl,
    metricFlow_flat_unit hR hd hRL hx hξ ⟨hpos.le, hle⟩]

/-- `h ↦ ‖a - h e‖` has derivative `-⟨a, e⟩ / ‖a‖` at `0` for `a ≠ 0`. -/
lemma hasDerivAt_norm_sub_smul {a : Ed d} (ha : a ≠ 0) (e : Ed d) :
    HasDerivAt (fun h : ℝ => ‖a - h • e‖) (-⟪a, e⟫ / ‖a‖) 0 := by
  have hf : HasDerivAt (fun h : ℝ => a - h • e) (-e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub a
  have h2 := hf.norm_sq
  have hne : ‖a - (0 : ℝ) • e‖ ^ 2 ≠ 0 := by simp [ha]
  have h3 := h2.sqrt hne
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  convert h3 using 1
  · funext h; rw [Real.sqrt_sq (norm_nonneg _)]
  · simp only [zero_smul, sub_zero, inner_neg_right, Real.sqrt_sq (norm_nonneg _)]
    field_simp

/-- Face partials of the flat distance `x' ↦ ‖y - x'‖` at a face point `x ≠ y`. -/
lemma hasDerivAt_flat_face {x y : Ed d} {i j : Fin d} {s : Bool} (hL : 0 < L)
    (hx : x ∈ openFace L i s) (hy : y ∈ closure (openCube d L)) (hne : y ≠ x) (hj : j ≠ i) :
    HasDerivAt (fun h : ℝ => riemDist (closure (openCube d L)) (flatMetric d)
      (x + h • EuclideanSpace.single j 1) y) (-((y - x) j / ‖y - x‖)) 0 := by
  have h := hasDerivAt_norm_sub_smul (sub_ne_zero.2 hne) (EuclideanSpace.single j (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  simp only [conj_trivial, one_mul] at h
  rw [← neg_div]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_openFace hx hj] with h' hh
  rw [riemDist_flat (frontier_subset_closure (openFace_subset_frontier hL i s hh)) hy]
  congr 1; abel

/-- **Flat chords minimize.** -/
theorem metricChordsMinimize_flat (hd : 0 < d) (hL : 0 < L)
    (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    MetricChordsMinimize (isCometric_flat d) hR (flatMetric d) L := by
  intro q hq
  have hRL' : Real.sqrt d * L / 2 ≤ R := by
    have : 0 ≤ Real.sqrt d * L := mul_nonneg (Real.sqrt_nonneg _) hL.le; linarith
  have hNT := isNonTrappingBandMetric_flat_unit hR (L := L) hd hRL
  rw [riemCurveLen_metricChord (isCometric_flat d) hR hd hL hRL' flatMetric_mulVec hNT hq]
  obtain ⟨hpos, -, hexit⟩ := metricExitPoint_flat hR hd hL hRL hq
  have hx : q.1 ∈ closure (openCube d L) :=
    frontier_subset_closure (openFace_subset_frontier hL _ _ hq.1.choose_spec.choose_spec.1)
  have hy := frontier_subset_closure (metricExitPoint_mem_frontier (isCometric_flat d) hR hL hNT hq)
  rw [riemDist_flat hx hy, hexit, add_sub_cancel_left, norm_smul, norm_eq_one_of_unit hq.2,
    mul_one, Real.norm_of_nonneg hpos.le]

/-- **Flat first variation**, both halves. -/
theorem hasBoundaryFirstVariation_flat (hd : 0 < d) (hL : 0 < L)
    (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    HasBoundaryFirstVariation (isCometric_flat d) hR (flatMetric d) L := by
  have hNT := isNonTrappingBandMetric_flat_unit hR (L := L) hd hRL
  refine ⟨fun q hq i s hface j hj => ?_, fun i s x hx y hy hne ω hω => ?_⟩
  · obtain ⟨hpos, -, hexit⟩ := metricExitPoint_flat hR hd hL hRL hq
    have hyc := frontier_subset_closure
      (metricExitPoint_mem_frontier (isCometric_flat d) hR hL hNT hq)
    have hξ := norm_eq_one_of_unit hq.2
    have hne : metricExitPoint (isCometric_flat d) hR L q ≠ q.1 := by
      rw [hexit]; intro h
      have : metricTravelTime (isCometric_flat d) hR L q • q.2 = 0 := by
        have := congrArg (· - q.1) h; simpa using this
      rw [smul_eq_zero] at this
      rcases this with h0 | h0
      · exact hpos.ne' h0
      · rw [h0, norm_zero] at hξ; exact zero_ne_one hξ
    have := hasDerivAt_flat_face hL hface hyc hne hj
    convert this using 1
    rw [hexit, add_sub_cancel_left, norm_smul, hξ, mul_one, Real.norm_of_nonneg hpos.le]
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  · have hxc : x ∈ closure (openCube d L) :=
      frontier_subset_closure (openFace_subset_frontier hL i s hx)
    have hyc := frontier_subset_closure hy
    set ℓ := ‖y - x‖
    have hℓ : 0 < ℓ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set η : Ed d := ℓ⁻¹ • (y - x)
    have hηn : ‖η‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hℓ.ne']
    have hηj : ∀ j, η j = (y - x) j / ℓ := fun j => by
      simp [η, div_eq_inv_mul]
    have hxη : x + ℓ • η = y := by
      simp only [η, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]; abel
    refine ⟨η, by rw [metricHam_flat]; simp [hηn], fun j hj => ?_, ?_⟩
    · rw [(hω j hj).unique (hasDerivAt_flat_face hL hx hyc hne hj), hηj]
    by_cases hti : η i = 0
    · right; simpa [flatCometric] using hti
    left
    -- the inflow sign
    have hσ := faceSign_mul_self s
    have hyi : |y i| ≤ L / 2 := closure_openCube_subset L hyc i
    have hyx : y i ≠ x i := by
      intro h; apply hti; rw [hηj]; simp [h]
    have hσy : faceSign s * y i < L / 2 := by
      have h1 : faceSign s * y i ≤ L / 2 := by
        calc faceSign s * y i ≤ |faceSign s * y i| := le_abs_self _
          _ = |y i| := by rw [abs_mul, abs_faceSign, one_mul]
          _ ≤ L / 2 := hyi
      refine lt_of_le_of_ne h1 fun h => hyx ?_
      have h2 : faceSign s * (faceSign s * y i) = faceSign s * (L / 2) := by rw [h]
      rw [← mul_assoc, hσ, one_mul] at h2
      rw [h2, hx.1]; ring
    have hσy' : -(L / 2) ≤ faceSign s * y i := by
      have := neg_abs_le (faceSign s * y i)
      rw [abs_mul, abs_faceSign, one_mul] at this; linarith
    have hσx : faceSign s * x i = L / 2 := by
      rw [hx.1, ← mul_div_assoc, ← mul_assoc, hσ, one_mul]
    have hinw : faceSign s * η i < 0 := by
      rw [hηj, mul_div_assoc', div_neg_iff]
      right; refine ⟨?_, hℓ⟩
      simp only [PiLp.sub_apply]; nlinarith
    have hmemU : (x, η) ∈ unitInflow (G := flatCometric d) L :=
      ⟨⟨i, s, hx, by rw [momGrad_metricHam (isCometric_flat d)]; simpa [flatCometric] using hinw⟩,
        by rw [metricHam_flat]; simp [hηn]⟩
    refine ⟨hmemU, ?_⟩
    have hℓle : ℓ ≤ Real.sqrt d * L := by
      calc ℓ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ Real.sqrt d * (L / 2) + Real.sqrt d * (L / 2) :=
            add_le_add (norm_le_of_mem_closure_openCube hd hyc)
              (norm_le_of_mem_closure_openCube hd hxc)
        _ = Real.sqrt d * L := by ring
    have hin : ∀ t ∈ Ioo 0 ℓ, x + t • η ∈ openCube d L := by
      intro t ht k
      set c := t / ℓ
      have hc0 : 0 < c := div_pos ht.1 hℓ
      have hc1 : c < 1 := (div_lt_one hℓ).2 ht.2
      have hk : (x + t • η) k = (1 - c) * x k + c * y k := by
        simp only [η, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c]
        field_simp; ring
      rw [hk]
      by_cases hki : k = i
      · subst hki
        have e : faceSign s * ((1 - c) * x k + c * y k) =
            (1 - c) * (faceSign s * x k) + c * (faceSign s * y k) := by ring
        have hval : |faceSign s * ((1 - c) * x k + c * y k)| < L / 2 := by
          rw [e, hσx, abs_lt]
          constructor <;> nlinarith [mul_lt_mul_of_pos_left hσy hc0,
            mul_le_mul_of_nonneg_left hσy' hc0.le]
        rwa [abs_mul, abs_faceSign, one_mul] at hval
      · have hxk := hx.2 k hki
        have hyk := closure_openCube_subset L hyc k
        calc |(1 - c) * x k + c * y k| ≤ (1 - c) * |x k| + c * |y k| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hc0]
          _ < L / 2 := by nlinarith
    have hout : x + ℓ • η ∉ openCube d L := by
      rw [hxη]; intro h
      exact ((isOpen_openCube L).frontier_eq ▸ hy).2 h
    rw [metricExitPoint, metricTravelTime_flat_eq hR hd hRL hxc hηn hℓ hℓle hin hout,
      metricFlow_flat_unit hR hd hRL hxc hηn ⟨hℓ.le, hℓle⟩, hxη]

/-- **Non-vacuity**: for the Euclidean metric, every hypothesis of
`unitTravelTime_eq_of_boundaryDist_eq` (with `G₁ = G₂ = I`) holds. -/
theorem boundaryDist_hypotheses_flat (hd : 0 < d) (hL : 0 < L)
    (hRL : 3 * Real.sqrt d * L / 2 ≤ R) :
    IsNonTrappingBandMetric (isCometric_flat d) hR L (1 / 2) (1 / 2) ∧
      MetricChordsMinimize (isCometric_flat d) hR (flatMetric d) L ∧
      HasBoundaryFirstVariation (isCometric_flat d) hR (flatMetric d) L :=
  ⟨isNonTrappingBandMetric_flat_unit hR hd hRL, metricChordsMinimize_flat hR hd hL hRL,
    hasBoundaryFirstVariation_flat hR hd hL hRL⟩

end Flat

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
