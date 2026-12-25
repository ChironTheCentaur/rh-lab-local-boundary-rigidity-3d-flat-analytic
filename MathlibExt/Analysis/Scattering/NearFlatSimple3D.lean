/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# Near-flat metrics: cube convexity and non-trapping (AH104 / BR1, simplicity rung S1)

STATUS: PARTIAL (rung S1 of the simplicity bundle `SimpleCubeHyps` of
`LocalBoundaryRigidityFlat3D`).

Let `G` be a cometric with `G = id` off a closed set `K` (the metric `g = G⁻¹` is Euclidean off
`K`). Off `K` the geodesic flow is the straight-line flow, so:

* `metricFlow_straight`: on a time interval where the trajectory stays in `closedBall 0 R` and off
  `K`, it is a straight line with constant covector.
* `isMetricCubeConvex_of_eq_id_off`: if `K ⊆ Q_L` the cube is convex for `g`
  (`IsMetricCubeConvex`), with **no smallness**: an excursion outside the closed cube is a
  straight segment between two points of the closed cube, and a trajectory that touches the
  boundary from inside is locally straight there, so it cannot touch.
* `isMetricPolarConvexOn_openCube_of_eq_id_off`: same for the polar convexity of
  `MetricExpDiffeo3D` on `U = Q_{L₂}`, `K ⊆ Q_{L₂}`.

With a `C¹` bound `‖G - id‖ ≤ δ`, `‖DG‖ ≤ δ` (`δ ≤ 1/2`, `δ M ≤ 1/2`, `M` a bound for `‖x‖` on the
cube):

* `deriv_inner_pos_mom`: `d/dt ⟨x, ξ⟩ = 1 - ⟨x, ∂ₓH⟩ ≥ 1/2` on the unit shell;
* `time_le_of_forall_mem_openCube`: a unit trajectory stays in `Q_L` for time at most `8 M`;
* `isNonTrappingBandMetric_of_near_flat`, `isMetricNonTrappingOn_openCube_of_near_flat`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearFlatSimple3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

variable {d : ℕ}

/-! ## Off `K` the flow is straight -/

section Flat

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R) {K : Set (Ed d)}

/-- Off `K`, `H_G` agrees near `q` with the flat Hamiltonian. -/
lemma metricHam_eventuallyEq_flat (hK : IsClosed K)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) {q : Phase d} (hq : q.1 ∉ K) :
    metricHam G =ᶠ[𝓝 q] metricHam (flatCometric d) := by
  have hmem : {p : Phase d | p.1 ∉ K} ∈ 𝓝 q :=
    (hK.isOpen_compl.preimage continuous_fst).mem_nhds hq
  filter_upwards [hmem] with p hp
  simp [metricHam, hGK p.1 hp, flatCometric]

/-- Off `K`, the position gradient of `H_G` vanishes. -/
lemma posGrad_eq_zero_of_not_mem (hK : IsClosed K)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) {q : Phase d} (hq : q.1 ∉ K) :
    posGrad (metricHam G) q = 0 := by
  have h := posGrad_flat q
  unfold posGrad at h ⊢
  rw [(metricHam_eventuallyEq_flat hK hGK hq).fderiv_eq]
  exact h

include hG hR in
/-- **Straight lines off `K`.** On `[a, b]`, if the trajectory of a band datum stays in
`closedBall 0 R` and off `K`, it is the straight line from its value at `a`. -/
theorem metricFlow_straight (hK : IsClosed K)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) {q : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {a b : ℝ}
    (hin : ∀ t ∈ Icc a b, ‖(metricFlow hG hR t q).1‖ ≤ R ∧ (metricFlow hG hR t q).1 ∉ K) :
    ∀ t ∈ Icc a b, metricFlow hG hR t q =
      ((metricFlow hG hR a q).1 + (t - a) • (metricFlow hG hR a q).2,
        (metricFlow hG hR a q).2) := by
  set y := fun t => metricFlow hG hR t q with hy
  have hcont : Continuous y := (metricFlow_contDiff hG hR 0).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hmom : ∀ t ∈ Icc a b, HasDerivAt (fun s => (y s).2) 0 t := by
    intro t ht
    have h := metricFlow_momentum hG hR hq (hin t ht).1
    rwa [posGrad_eq_zero_of_not_mem hK hGK (hin t ht).2, neg_zero] at h
  have hξ : ∀ t ∈ Icc a b, (y t).2 = (y a).2 :=
    constant_of_has_deriv_right_zero (continuous_snd.comp hcont).continuousOn
      (fun t ht => (hmom t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hpos : ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (y s).1 - (s - a) • (y a).2) 0 t := by
    intro t ht
    have h1 := metricFlow_velocity hG hR hq (hin t ht).1
    rw [hGK _ (hin t ht).2, ContinuousLinearMap.id_apply] at h1
    have h2 : HasDerivAt (fun s : ℝ => (s - a) • (y a).2) (y a).2 t := by
      simpa using ((hasDerivAt_id t).sub_const a).smul_const (y a).2
    have h3 := h1.sub h2
    change HasDerivAt _ ((y t).2 - (y a).2) t at h3
    rwa [hξ t ht, sub_self] at h3
  have hx := constant_of_has_deriv_right_zero
    ((continuous_fst.comp hcont).sub ((continuous_id.sub continuous_const).smul
      continuous_const)).continuousOn
    (fun t ht => (hpos t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  refine Prod.ext ?_ (hξ t ht)
  have h : (y t).1 - (t - a) • (y a).2 = (y a).1 - (a - a) • (y a).2 := hx t ht
  rw [sub_self, zero_smul, sub_zero, sub_eq_iff_eq_add] at h
  change (y t).1 = (y a).1 + (t - a) • (y a).2
  rw [h]

include hG hR in
/-- Near a time `a` where the trajectory is off `K` and stays in the ball, it is straight on
some `[a - η, a + η]`. -/
lemma exists_straight_nhds (hK : IsClosed K)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) {q : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {a : ℝ}
    (ha : (metricFlow hG hR a q).1 ∉ K)
    (hball : ∀ᶠ s in 𝓝 a, ‖(metricFlow hG hR s q).1‖ ≤ R) :
    ∃ η > 0, ∀ η' ∈ Ioc 0 η, ∀ t ∈ Icc (a - η') (a + η'), metricFlow hG hR t q =
      ((metricFlow hG hR (a - η') q).1 + (t - (a - η')) • (metricFlow hG hR (a - η') q).2,
        (metricFlow hG hR (a - η') q).2) := by
  have hcont : Continuous fun t => (metricFlow hG hR t q).1 :=
    continuous_fst.comp ((metricFlow_contDiff hG hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hK' : ∀ᶠ s in 𝓝 a, (metricFlow hG hR s q).1 ∉ K :=
    hcont.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds ha)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (hK'.and hball)
  refine ⟨ε / 2, half_pos hε, fun η' hη' => metricFlow_straight hG hR hK hGK hq fun t ht => ?_⟩
  have : dist t a < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hη'.2]
  exact ⟨(hεs this).2, (hεs this).1⟩

end Flat

/-! ## Touching the boundary of a convex open set along a straight line -/

/-- If a curve is straight on `[a - η, a + η]`, lies in the open convex set `S` at `a - η` and in
its closure at `a + η`, then it lies in `S` at `a`. -/
lemma mem_of_straight {S : Set (Ed d)} (hSc : Convex ℝ S) (hSo : IsOpen S) {x : ℝ → Ed d}
    {a η : ℝ} (hη : 0 < η) {v : Ed d}
    (hline : ∀ t ∈ Icc (a - η) (a + η), x t = x (a - η) + (t - (a - η)) • v)
    (h1 : x (a - η) ∈ S) (h2 : x (a + η) ∈ closure S) : x a ∈ S := by
  have hseg := hSc.openSegment_interior_closure_subset_interior (hSo.interior_eq.symm ▸ h1) h2
  rw [hSo.interior_eq] at hseg
  apply hseg
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hline a ⟨by linarith, by linarith⟩, hline (a + η) ⟨by linarith, by linarith⟩]
  module

/-! ## Cube convexity, with no smallness -/

section Convex

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R) {K : Set (Ed d)}

lemma continuous_metricFlow_fst' (q : Phase d) : Continuous fun t => (metricFlow hG hR t q).1 :=
  continuous_fst.comp ((metricFlow_contDiff hG hR 0).continuous.comp
    (continuous_const.prodMk continuous_id))

include hG hR in
/-- **Closed half of cube convexity.** If `G = id` off a closed `K ⊆ Q_L`, a unit segment in
`closedBall 0 R` with both ends in the closed cube stays in it. -/
theorem cubeConvex_closed (hK : IsClosed K) {L : ℝ} (hKQ : K ⊆ openCube d L)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) :
    ∀ y θ : Ed d, metricHam G (y, θ) = 1 / 2 → ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t (y, θ)).1‖ ≤ R) →
      y ∈ closure (openCube d L) → (metricFlow hG hR T (y, θ)).1 ∈ closure (openCube d L) →
      ∀ t ∈ Icc 0 T, (metricFlow hG hR t (y, θ)).1 ∈ closure (openCube d L) := by
  intro y θ hθ T _ hball hy hyT t₀ ht₀
  by_contra hout
  set x : ℝ → Ed d := fun t => (metricFlow hG hR t (y, θ)).1 with hxdef
  have hxc : Continuous x := continuous_metricFlow_fst' hG hR _
  set C := closure (openCube d L) with hCdef
  have hCc : IsClosed C := isClosed_closure
  have hq : metricHam G (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  have hx0 : x 0 ∈ C := by simp only [hxdef, metricFlow_zero]; exact hy
  set A := Icc 0 t₀ ∩ x ⁻¹' C with hAdef
  have hAc : IsCompact A := isCompact_Icc.inter_right (hCc.preimage hxc)
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, hx0⟩
  set a := sSup A with hadef
  have haA : a ∈ A := hAc.sSup_mem hAne
  have hat : a < t₀ := lt_of_le_of_ne haA.1.2 (fun h => hout (h ▸ haA.2))
  set B := Icc t₀ T ∩ x ⁻¹' C with hBdef
  have hBc : IsCompact B := isCompact_Icc.inter_right (hCc.preimage hxc)
  have hBne : B.Nonempty := ⟨T, ⟨ht₀.2, le_rfl⟩, hyT⟩
  set b := sInf B with hbdef
  have hbB : b ∈ B := hBc.sInf_mem hBne
  have htb : t₀ < b := lt_of_le_of_ne hbB.1.1 (fun h => hout (h.symm ▸ hbB.2))
  have hmid : ∀ s ∈ Ioo a b, x s ∉ C := by
    intro s hs hsC
    rcases le_total s t₀ with h | h
    · have : s ≤ a := le_csSup hAc.bddAbove ⟨⟨by linarith [haA.1.1, hs.1], h⟩, hsC⟩
      linarith [hs.1]
    · have : b ≤ s := csInf_le hBc.bddBelow ⟨⟨h, by linarith [hbB.1.2, hs.2]⟩, hsC⟩
      linarith [hs.2]
  have hO : IsOpen (x ⁻¹' openCube d L) := (isOpen_openCube L).preimage hxc
  have hab : a < b := hat.trans htb
  have hend_a : x a ∉ K := by
    intro haK
    have hn : x ⁻¹' openCube d L ∈ 𝓝[>] a :=
      mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hKQ haK))
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem (inter_mem hn (Ioo_mem_nhdsGT hab))
    exact hmid s hs.2 (subset_closure hs.1)
  have hend_b : x b ∉ K := by
    intro hbK
    have hn : x ⁻¹' openCube d L ∈ 𝓝[<] b :=
      mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hKQ hbK))
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem (inter_mem hn (Ioo_mem_nhdsLT hab))
    exact hmid s hs.2 (subset_closure hs.1)
  have hoff : ∀ s ∈ Icc a b, ‖(metricFlow hG hR s (y, θ)).1‖ ≤ R ∧
      (metricFlow hG hR s (y, θ)).1 ∉ K := by
    intro s hs
    refine ⟨hball s ⟨by linarith [haA.1.1, hs.1], by linarith [hbB.1.2, hs.2]⟩, ?_⟩
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact h ▸ hend_a
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · exact h'.symm ▸ hend_b
    exact fun hK' => hmid s ⟨h, h'⟩ (subset_closure (hKQ hK'))
  have hl := metricFlow_straight hG hR hK hGK hq hoff
  have e1 : x t₀ = x a + (t₀ - a) • (metricFlow hG hR a (y, θ)).2 :=
    congrArg Prod.fst (hl t₀ ⟨hat.le, htb.le⟩)
  have e2 : x b = x a + (b - a) • (metricFlow hG hR a (y, θ)).2 :=
    congrArg Prod.fst (hl b ⟨hab.le, le_rfl⟩)
  have hconv : Convex ℝ C := (convex_openCube L).closure
  have hba : 0 < b - a := sub_pos.2 hab
  have key := hconv.add_smul_sub_mem haA.2 hbB.2 (t := (t₀ - a) / (b - a))
    ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).2 (by linarith)⟩
  apply hout
  change x t₀ ∈ C
  rw [e1]
  rw [e2, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hba.ne'] at key
  exact key

/-- The open faces lie outside the open cube. -/
lemma not_mem_openCube_of_mem_openFace {L : ℝ} {i : Fin d} {s : Bool} {x : Ed d}
    (hx : x ∈ openFace L i s) : x ∉ openCube d L := by
  intro h
  have := h i
  rw [hx.1] at this
  cases s <;> simp [faceSign, abs_div] at this <;>
    linarith [abs_nonneg L, le_abs_self L, neg_abs_le L]

lemma mem_closure_of_mem_openFace {L : ℝ} (hL : 0 < L) {i : Fin d} {s : Bool} {x : Ed d}
    (hx : x ∈ openFace L i s) : x ∈ closure (openCube d L) := by
  refine mem_closure_openCube_of_abs_le ⟨0, fun j => by simp; linarith⟩ fun j => ?_
  by_cases hj : j = i
  · subst hj; rw [hx.1]; cases s <;> simp [faceSign, abs_div, abs_of_pos hL]
  · exact (hx.2 j hj).le

include hG hR in
/-- **Inflow half of cube convexity.** -/
theorem cubeConvex_inflow (hK : IsClosed K) {L : ℝ} (hL : 0 < L) (hKQ : K ⊆ openCube d L)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) :
    ∀ q ∈ inflowSetH (metricHam G) L (1 / 2) (1 / 2), ∀ T : ℝ,
      (∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t q).1‖ ≤ R) →
      (metricFlow hG hR T q).1 ∈ closure (openCube d L) →
      ∀ t ∈ Ioo 0 T, (metricFlow hG hR t q).1 ∈ openCube d L := by
  rintro q ⟨⟨i, s, hface, hin⟩, hH⟩ T hball hT t ht
  have hH' : metricHam G q = 1 / 2 := le_antisymm hH.2 hH.1
  have hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hH']; norm_num
  set x : ℝ → Ed d := fun t => (metricFlow hG hR t q).1 with hxdef
  have hxc : Continuous x := continuous_metricFlow_fst' hG hR _
  have hq1C : q.1 ∈ closure (openCube d L) := mem_closure_of_mem_openFace hL hface
  have hT0 : 0 < T := ht.1.trans ht.2
  have hclosed : ∀ t ∈ Icc 0 T, x t ∈ closure (openCube d L) := by
    have h := cubeConvex_closed hG hR hK hKQ hGK q.1 q.2 hH' T hT0.le hball hq1C hT
    simpa using h
  have hq1K : q.1 ∉ K := fun h => not_mem_openCube_of_mem_openFace hface (hKQ h)
  -- the start: straight and strictly inward
  have hv : faceSign s * q.2 i < 0 := by
    rwa [momGrad_metricHam hG, hGK _ hq1K, ContinuousLinearMap.id_apply] at hin
  have hx0 : x 0 = q.1 := by simp [hxdef, metricFlow_zero]
  obtain ⟨ε₀, hε₀, hε₀s⟩ := Metric.eventually_nhds_iff.1
    (hxc.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds
      (show x 0 ∈ Kᶜ by rw [hx0]; exact hq1K)))
  have hinward : ∀ᶠ u in 𝓝[>] (0 : ℝ), q.1 + u • q.2 ∈ openCube d L := by
    have hvi : q.2 i ≠ 0 := fun h => by rw [h, mul_zero] at hv; exact lt_irrefl _ hv
    have hpos : 0 < L / |q.2 i| := div_pos hL (abs_pos.2 hvi)
    have hall : ∀ j, ∀ᶠ u in 𝓝[>] (0 : ℝ), |(q.1 + u • q.2) j| < L / 2 := by
      intro j
      by_cases hj : j = i
      · subst hj
        filter_upwards [Ioo_mem_nhdsGT hpos] with u hu
        have hu1 : u * |q.2 j| < L := by
          have := (lt_div_iff₀ (abs_pos.2 hvi)).1 hu.2; linarith
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hface.1]
        rw [abs_lt]
        cases s <;> simp only [faceSign] at hv ⊢ <;> simp at hv ⊢ <;>
          constructor <;> nlinarith [hu.1, hu1, abs_nonneg (q.2 j), le_abs_self (q.2 j),
            neg_abs_le (q.2 j)]
      · have hc : Continuous fun u : ℝ => |(q.1 + u • q.2) j| := by fun_prop
        have h0 : |(q.1 + (0 : ℝ) • q.2) j| < L / 2 := by simpa using hface.2 j hj
        exact mem_nhdsWithin_of_mem_nhds
          (hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds h0))
    exact (Filter.eventually_all.2 hall).mono fun u hu => hu
  obtain ⟨ε₁, hε₁, hε₁s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hinward
  set ε := min (ε₀ / 2) (min (ε₁ / 2) (T / 2)) with hεdef
  have hεpos : 0 < ε := lt_min (half_pos hε₀) (lt_min (half_pos hε₁) (half_pos hT0))
  have hεT : ε < T := by
    have : ε ≤ T / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hline0 : ∀ u ∈ Icc 0 ε, x u = q.1 + u • q.2 := by
    have hl := metricFlow_straight hG hR hK hGK hq (a := 0) (b := ε) fun u hu =>
      ⟨hball u ⟨hu.1, by linarith [hu.2]⟩, hε₀s (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hu.1, hu.2, min_le_left (ε₀ / 2) (min (ε₁ / 2) (T / 2))])⟩
    intro u hu
    have := congrArg Prod.fst (hl u hu)
    simpa [hxdef, metricFlow_zero] using this
  have hstart : ∀ u ∈ Ioc 0 ε, x u ∈ openCube d L := by
    intro u hu
    rw [hline0 u ⟨hu.1.le, hu.2⟩]
    exact hε₁s ⟨hu.1, by
      have : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hu.2]⟩
  -- the first time after `ε` that the trajectory leaves the open cube
  by_contra hout
  have htε : ε < t := by
    by_contra h; push Not at h; exact hout (hstart t ⟨ht.1, h⟩)
  set D := Icc ε t ∩ x ⁻¹' (openCube d L)ᶜ with hDdef
  have hDc : IsCompact D :=
    isCompact_Icc.inter_right ((isOpen_openCube L).isClosed_compl.preimage hxc)
  have hDne : D.Nonempty := ⟨t, ⟨htε.le, le_rfl⟩, hout⟩
  set a := sInf D with hadef
  have haD : a ∈ D := hDc.sInf_mem hDne
  have hεa : ε < a := lt_of_le_of_ne haD.1.1 (fun h => haD.2 (h ▸ hstart ε ⟨hεpos, le_rfl⟩))
  have hbefore : ∀ u ∈ Ico ε a, x u ∈ openCube d L := by
    intro u hu
    by_contra hu'
    have : a ≤ u := csInf_le hDc.bddBelow ⟨⟨hu.1, by linarith [hu.2, haD.1.2]⟩, hu'⟩
    linarith [hu.2]
  have haT : a < T := haD.1.2.trans_lt ht.2
  have haC : x a ∈ closure (openCube d L) := hclosed a ⟨by linarith, haT.le⟩
  have haK : x a ∉ K := fun h => haD.2 (hKQ h)
  have hballa : ∀ᶠ u in 𝓝 a, ‖(metricFlow hG hR u q).1‖ ≤ R := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < a by linarith) haT] with u hu
    exact hball u hu
  obtain ⟨η, hη, hηs⟩ := exists_straight_nhds hG hR hK hGK hq haK hballa
  set η' := min η (min ((a - ε) / 2) ((T - a) / 2)) with hη'def
  have hη'pos : 0 < η' := lt_min hη (lt_min (by linarith) (by linarith))
  have hη'1 : η' ≤ (a - ε) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'2 : η' ≤ (T - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl := hηs η' ⟨hη'pos, min_le_left _ _⟩
  refine haD.2 (mem_of_straight (convex_openCube L) (isOpen_openCube L) hη'pos
    (x := x) (v := (metricFlow hG hR (a - η') q).2) (fun u hu => congrArg Prod.fst (hl u hu))
    (hbefore _ ⟨by linarith, by linarith⟩) (hclosed _ ⟨by linarith, by linarith⟩))

include hG hR in
/-- **Cube convexity of a metric that is Euclidean near the boundary.** No smallness. -/
theorem isMetricCubeConvex_of_eq_id_off (hK : IsClosed K) {L : ℝ} (hL : 0 < L)
    (hKQ : K ⊆ openCube d L) (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d)) :
    IsMetricCubeConvex hG hR L where
  closed := cubeConvex_closed hG hR hK hKQ hGK
  inflow := cubeConvex_inflow hG hR hK hL hKQ hGK

include hG hR in
/-- **Polar convexity of a cube** (the hypothesis of `isMetricSimpleOn_of_noConjugatePoints`),
for `G = id` off a closed `K ⊆ Q_{L}`, with `closure Q_L ⊆ closedBall 0 R`. No smallness. -/
theorem isMetricPolarConvexOn_openCube_of_eq_id_off (hK : IsClosed K) {L : ℝ}
    (hKQ : K ⊆ openCube d L) (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ (Ed d))
    (hQR : ∀ z ∈ closure (openCube d L), ‖z‖ ≤ R) :
    IsMetricPolarConvexOn hG hR (openCube d L) := by
  intro p hp ξ hξ hseg hend s hs
  set N := metricNorm G p ξ with hNdef
  have hN : 0 < N := metricNorm_pos hG hξ
  set q : Phase d := (p, metricDir G p ξ) with hqdef
  have hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hξ]; norm_num
  set x : ℝ → Ed d := fun t => (metricFlow hG hR t q).1 with hxdef
  have hxc : Continuous x := continuous_metricFlow_fst' hG hR _
  have hexp : ∀ u ∈ Ioc (0 : ℝ) 1, metricExp hG hR p (u • ξ) = x (u * N) :=
    fun u hu => metricExp_smul hG hR p ξ hu.1
  have hx0 : x 0 = p := by simp [hxdef, hqdef, metricFlow_zero]
  have hxC : ∀ t ∈ Icc 0 N, x t ∈ closure (openCube d L) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hx0]; exact subset_closure hp
    have hu : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
    have := hseg _ hu
    rwa [hexp _ hu, div_mul_cancel₀ _ hN.ne'] at this
  have hxN : x N ∈ openCube d L := by
    have := hend
    rw [show ξ = (1 : ℝ) • ξ by simp, hexp 1 ⟨one_pos, le_rfl⟩, one_mul] at this
    exact this
  rw [hexp s hs]
  set t := s * N with htdef
  have ht0 : 0 < t := mul_pos hs.1 hN
  rcases eq_or_lt_of_le (show t ≤ N by nlinarith [hs.2]) with htN | htN
  · rw [htN]; exact hxN
  by_contra hout
  set D := Icc 0 t ∩ x ⁻¹' (openCube d L)ᶜ with hDdef
  have hDc : IsCompact D :=
    isCompact_Icc.inter_right ((isOpen_openCube L).isClosed_compl.preimage hxc)
  have hDne : D.Nonempty := ⟨t, ⟨ht0.le, le_rfl⟩, hout⟩
  set a := sInf D with hadef
  have haD : a ∈ D := hDc.sInf_mem hDne
  have ha0 : 0 < a := lt_of_le_of_ne haD.1.1 (fun h => haD.2 (by rw [← h, hx0]; exact hp))
  have hbefore : ∀ u ∈ Ico 0 a, x u ∈ openCube d L := by
    intro u hu
    by_contra hu'
    have : a ≤ u := csInf_le hDc.bddBelow ⟨⟨hu.1, by linarith [hu.2, haD.1.2]⟩, hu'⟩
    linarith [hu.2]
  have haN : a < N := haD.1.2.trans_lt htN
  have haK : x a ∉ K := fun h => haD.2 (hKQ h)
  have hballa : ∀ᶠ u in 𝓝 a, ‖(metricFlow hG hR u q).1‖ ≤ R := by
    filter_upwards [Icc_mem_nhds ha0 haN] with u hu
    exact hQR _ (hxC u hu)
  obtain ⟨η, hη, hηs⟩ := exists_straight_nhds hG hR hK hGK hq haK hballa
  set η' := min η (min (a / 2) ((N - a) / 2)) with hη'def
  have hη'pos : 0 < η' := lt_min hη (lt_min (by linarith) (by linarith))
  have hη'1 : η' ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'2 : η' ≤ (N - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl := hηs η' ⟨hη'pos, min_le_left _ _⟩
  exact haD.2 (mem_of_straight (convex_openCube L) (isOpen_openCube L) hη'pos
    (x := x) (v := (metricFlow hG hR (a - η') q).2) (fun u hu => congrArg Prod.fst (hl u hu))
    (hbefore _ ⟨by linarith, by linarith⟩) (hxC _ ⟨by linarith, by linarith⟩))

end Convex

/-! ## Non-trapping from a `C¹` bound -/

section NonTrapping

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- `⟨∂ₓH(x, ξ), a⟩ = ½ ⟨ξ, DG(x)[a] ξ⟩`. -/
lemma inner_posGrad_metricHam (q : Phase d) (a : Ed d) :
    ⟪posGrad (metricHam G) q, a⟫ = 1 / 2 * ⟪q.2, fderiv ℝ G q.1 a q.2⟫ := by
  rw [inner_posGrad]
  have hline : HasDerivAt (fun s : ℝ => q + s • (a, (0 : Ed d))) (a, (0 : Ed d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, (0 : Ed d))).const_add q
  have h1 := ((contDiff_metricHam hG.smooth).differentiable (by simp) q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • (a, (0 : Ed d)) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  have hxl : HasDerivAt (fun s : ℝ => q.1 + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q.1
  have hdiff : Differentiable ℝ G := hG.smooth.differentiable (by simp)
  have hGd : HasDerivAt (fun s : ℝ => G (q.1 + s • a)) (fderiv ℝ G q.1 a) 0 :=
    (hdiff q.1).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hxl (by simp)
  have hGv : HasDerivAt (fun s : ℝ => G (q.1 + s • a) q.2) (fderiv ℝ G q.1 a q.2) 0 := by
    simpa using hGd.clm_apply (hasDerivAt_const (0 : ℝ) q.2)
  have h2 : HasDerivAt (fun s : ℝ => metricHam G (q + s • (a, (0 : Ed d))))
      (1 / 2 * ⟪q.2, fderiv ℝ G q.1 a q.2⟫) 0 := by
    have hfun : (fun s : ℝ => metricHam G (q + s • (a, (0 : Ed d)))) =
        fun s => 1 / 2 * ⟪q.2, G (q.1 + s • a) q.2⟫ := by
      funext s; simp [metricHam]
    rw [hfun]
    exact (((hasDerivAt_const (0 : ℝ) q.2).inner ℝ hGv).const_mul (1 / 2)).congr_deriv
      (by simp)
  exact h1.unique h2

include hG in
lemma abs_inner_posGrad_le (q : Phase d) (a : Ed d) :
    |⟪posGrad (metricHam G) q, a⟫| ≤ 1 / 2 * (‖fderiv ℝ G q.1‖ * ‖a‖ * ‖q.2‖ ^ 2) := by
  rw [inner_posGrad_metricHam hG, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  calc |⟪q.2, fderiv ℝ G q.1 a q.2⟫| ≤ ‖q.2‖ * ‖fderiv ℝ G q.1 a q.2‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖q.2‖ * (‖fderiv ℝ G q.1 a‖ * ‖q.2‖) := by gcongr; exact (fderiv ℝ G q.1 a).le_opNorm _
    _ ≤ ‖q.2‖ * ((‖fderiv ℝ G q.1‖ * ‖a‖) * ‖q.2‖) := by
        gcongr; exact (fderiv ℝ G q.1).le_opNorm a
    _ = ‖fderiv ℝ G q.1‖ * ‖a‖ * ‖q.2‖ ^ 2 := by ring

/-- On the unit shell, `‖G x - id‖ ≤ 1/2` forces `‖ξ‖² ≤ 2`. -/
lemma norm_sq_le_two_of_unit {x ξ : Ed d} {δ : ℝ}
    (hG0 : ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ)
    (hδ : δ ≤ 1 / 2) (h1 : ⟪ξ, G x ξ⟫ = 1) : ‖ξ‖ ^ 2 ≤ 2 := by
  have hsplit : ⟪ξ, G x ξ⟫ = ‖ξ‖ ^ 2 + ⟪ξ, (G x - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫ := by
    simp [inner_sub_right]
  have hb : |⟪ξ, (G x - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫| ≤ δ * ‖ξ‖ ^ 2 := by
    calc _ ≤ ‖ξ‖ * ‖(G x - ContinuousLinearMap.id ℝ (Ed d)) ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ * ‖ξ‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ξ‖ * (δ * ‖ξ‖) := by gcongr
      _ = δ * ‖ξ‖ ^ 2 := by ring
  have := neg_abs_le ⟪ξ, (G x - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫
  nlinarith [sq_nonneg ‖ξ‖]

include hG hR in
/-- **A unit trajectory stays in a set bounded by `M` for time at most `8 M`**, if
`‖G - id‖ ≤ δ ≤ 1/2`, `‖DG‖ ≤ δ`, `δ M ≤ 1/2` and `M ≤ R`. The quantity `⟨x, ξ⟩` grows at rate
`≥ 1/2` and is bounded by `2 M`. -/
theorem time_le_of_forall_mem {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hδ : δ ≤ 1 / 2) {S : Set (Ed d)} {M : ℝ} (hM : ∀ z ∈ S, ‖z‖ ≤ M) (hMR : M ≤ R)
    (hδM : δ * M ≤ 1 / 2) {q : Phase d} (hq : metricHam G q = 1 / 2) {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ t ∈ Icc 0 T, (metricFlow hG hR t q).1 ∈ S) : T ≤ 8 * M := by
  have hqb : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  set y := fun t => metricFlow hG hR t q with hy
  have hcont : Continuous y := (metricFlow_contDiff hG hR 0).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG0 0)
  have hξ : ∀ t, ‖(y t).2‖ ^ 2 ≤ 2 := fun t => by
    have h := metricFlow_unitSpeed hG hR hq t
    rw [real_inner_comm] at h
    exact norm_sq_le_two_of_unit (hG0 _) hδ h
  have hξ2 : ∀ t, ‖(y t).2‖ ≤ 2 := fun t => by nlinarith [hξ t, norm_nonneg (y t).2]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hin 0 ⟨le_rfl, hT⟩))
  set f := fun t => ⟪(y t).1, (y t).2⟫ with hf
  have hderiv : ∀ t ∈ Icc 0 T, ∃ f', HasDerivAt f f' t ∧ 1 / 2 ≤ f' := by
    intro t ht
    have hx := hM _ (hin t ht)
    have hvel := metricFlow_velocity hG hR hqb (hx.trans hMR)
    have hmom := metricFlow_momentum hG hR hqb (hx.trans hMR)
    refine ⟨_, hvel.inner ℝ hmom, ?_⟩
    have hu := metricFlow_unitSpeed hG hR hq t
    have hb := abs_inner_posGrad_le hG (metricFlow hG hR t q) (metricFlow hG hR t q).1
    rw [inner_neg_right, real_inner_comm (posGrad _ _), hu]
    have h1 : 1 / 2 * (‖fderiv ℝ G (metricFlow hG hR t q).1‖ * ‖(metricFlow hG hR t q).1‖ *
        ‖(metricFlow hG hR t q).2‖ ^ 2) ≤ 1 / 2 * (δ * M * 2) := by
      gcongr
      · exact hG1 _
      · exact hξ t
    have := le_abs_self ⟪posGrad (metricHam G) (metricFlow hG hR t q), (metricFlow hG hR t q).1⟫
    linarith
  set g := fun t => f t - t / 2 with hg
  have hgd : ∀ t ∈ Icc 0 T, ∃ g', HasDerivAt g g' t ∧ 0 ≤ g' := by
    intro t ht
    obtain ⟨f', hf', hf'1⟩ := hderiv t ht
    exact ⟨f' - 1 / 2, hf'.sub ((hasDerivAt_id t).div_const 2 |>.congr_deriv (by simp)),
      by linarith⟩
  have hmono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro t ht
      obtain ⟨g', hg', -⟩ := hgd t ht
      exact hg'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨g', hg', -⟩ := hgd t (Ioo_subset_Icc_self ht)
      exact hg'.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨g', hg', hg'0⟩ := hgd t (Ioo_subset_Icc_self ht)
      rw [hg'.deriv]; exact hg'0
  have h0T := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hfb : ∀ t ∈ Icc 0 T, |f t| ≤ 2 * M := by
    intro t ht
    calc |f t| ≤ ‖(y t).1‖ * ‖(y t).2‖ := abs_real_inner_le_norm _ _
      _ ≤ M * 2 := mul_le_mul (hM _ (hin t ht)) (hξ2 t) (norm_nonneg _) hM0
      _ = 2 * M := by ring
  have hf0 := hfb 0 ⟨le_rfl, hT⟩
  have hfT := hfb T ⟨hT, le_rfl⟩
  simp only [hg] at h0T
  have := abs_le.1 hf0
  have := abs_le.1 hfT
  linarith

lemma norm_le_of_mem_openCube (hd : 0 < d) {L : ℝ} {z : Ed d} (hz : z ∈ openCube d L) :
    ‖z‖ ≤ Real.sqrt d * (L / 2) :=
  norm_le_of_mem_closure_openCube hd (subset_closure hz)

include hG hR in
/-- **Band non-trapping on the cube** from the `C¹` bound. -/
theorem isNonTrappingBandMetric_of_near_flat (hd : 0 < d) {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hδ : δ ≤ 1 / 2) {L : ℝ} (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hδL : δ * (Real.sqrt d * (L / 2)) ≤ 1 / 2) :
    IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2) := by
  intro q hq hH
  have hH' : metricHam G q = 1 / 2 := le_antisymm hH.2 hH.1
  by_contra hno
  push Not at hno
  have hM0 : 0 ≤ Real.sqrt d * (L / 2) := (norm_nonneg _).trans (norm_le_of_mem_openCube hd hq)
  have := time_le_of_forall_mem hG hR hG0 hG1 hδ (S := openCube d L)
    (fun z hz => norm_le_of_mem_openCube hd hz) hLR hδL hH' (T := 8 * (Real.sqrt d * (L / 2)) + 1)
    (by linarith) (fun t ht => hno t ht.1)
  linarith

include hG hR in
/-- **Non-trapping on the open cube** (`IsMetricNonTrappingOn`) from the `C¹` bound, with the
explicit time `8 M + 1`, `M = √d L / 2`. -/
theorem isMetricNonTrappingOn_openCube_of_near_flat (hd : 0 < d) {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hδ : δ ≤ 1 / 2) {L : ℝ} (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hδL : δ * (Real.sqrt d * (L / 2)) ≤ 1 / 2) :
    IsMetricNonTrappingOn hG hR (openCube d L) (8 * (Real.sqrt d * (L / 2)) + 1) := by
  intro p hp θ hθ
  by_contra hno
  push Not at hno
  have hM0 : 0 ≤ Real.sqrt d * (L / 2) := (norm_nonneg _).trans (norm_le_of_mem_openCube hd hp)
  have := time_le_of_forall_mem hG hR hG0 hG1 hδ (S := openCube d L)
    (fun z hz => norm_le_of_mem_openCube hd hz) hLR hδL hθ (T := 8 * (Real.sqrt d * (L / 2)) + 1)
    (by linarith) (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, metricFlow_zero]; exact hp
      · exact hno t ⟨h, ht.2⟩)
  linarith

end NonTrapping

end MathlibExt.Analysis.Scattering.NearFlatSimple3D
