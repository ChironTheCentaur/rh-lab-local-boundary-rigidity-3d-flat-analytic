/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncMetricExp3D

/-!
# Short geodesics between nearby boundary points are chords (BR2 J9c)

Let `H` be a boundary normal form whose boundary is strictly convex at `y`:
`⟪∂ₙH(y, 0) w, w⟫ < 0` for `w ≠ 0`. Along a geodesic the depth `x₀` has `ẍ₀ = ½ ⟪∂ₙH ẋ', ẋ'⟫`, so
near `y` it is concave, and strictly so wherever `ẋ₀ = 0` (unit speed forces `ẋ' ≠ 0` there).

* `depth_pos_of_concave`: a real function with `f(0) = f(N) = 0`, `f'' ≤ 0`, and `f'' < 0` where
  `f' = 0`, has `f'(0) > 0` and `f > 0` on `(0, N)`.
* `exists_dNor_neg`: strict convexity at the single point `y` holds uniformly near `(y, 0)`.
* `isChord_metricFlow`: a unit geodesic of `bncCometric H` from a boundary point near `y` that
  returns to the boundary at time `N` and stays near `y` meanwhile, read in boundary normal form,
  is a chord (`IsChord`): it enters `{x₀ > 0}` and stays there until `N`.

Standard (e.g. Lassas–Sharafutdinov–Uhlmann 2003); a machine check, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap MeasureTheory
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncMetricFlow3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/-! ## Concave depth -/

/-- **Concave depth.** If `f(0) = f(N) = 0`, `f' = u`, `u' = a ≤ 0` on `[0, N]`, and `a < 0` where
`u = 0`, then `u(0) > 0` and `f > 0` on `(0, N)`. -/
theorem depth_pos_of_concave {f u a : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hf : ∀ t ∈ Icc 0 N, HasDerivAt f (u t) t) (hu : ∀ t ∈ Icc 0 N, HasDerivAt u (a t) t)
    (ha : ∀ t ∈ Icc 0 N, a t ≤ 0) (hdeg : ∀ t ∈ Icc 0 N, u t = 0 → a t < 0)
    (h0 : f 0 = 0) (hN0 : f N = 0) : 0 < u 0 ∧ ∀ t ∈ Ioo 0 N, 0 < f t := by
  have hIcc : ∀ s ∈ interior (Icc (0 : ℝ) N), s ∈ Icc 0 N := fun s hs =>
    interior_subset hs
  have hanti : AntitoneOn u (Icc 0 N) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 N)
      (fun s hs => (hu s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (hIcc s hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hu s (hIcc s hs)).deriv]; exact ha s (hIcc s hs)
  have hN2 : N / 2 ∈ Ioo 0 N := ⟨by linarith, by linarith⟩
  have hu0 : 0 < u 0 := by
    by_contra hle
    push Not at hle
    have hfanti : AntitoneOn f (Icc 0 N) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 N)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (hIcc s hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hf s (hIcc s hs)).deriv]
      exact (hanti ⟨le_rfl, hN.le⟩ (hIcc s hs) (hIcc s hs).1).trans hle
    have hf0 : ∀ s ∈ Icc 0 N, f s = 0 := fun s hs =>
      le_antisymm ((hfanti ⟨le_rfl, hN.le⟩ hs hs.1).trans h0.le)
        (hN0.symm.le.trans (hfanti hs ⟨hN.le, le_rfl⟩ hs.2))
    have hu0' : ∀ s ∈ Ioo 0 N, u s = 0 := by
      intro s hs
      have hev : f =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz using hf0 z hz
      exact (hf s (Ioo_subset_Icc_self hs)).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    have hev : u =ᶠ[𝓝 (N / 2)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hN2.1 hN2.2] with z hz using hu0' z hz
    have ha0 : a (N / 2) = 0 :=
      (hu _ (Ioo_subset_Icc_self hN2)).unique
        ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hev)
    have := hdeg _ (Ioo_subset_Icc_self hN2) (hu0' _ hN2)
    linarith
  refine ⟨hu0, fun t ht => ?_⟩
  have hlt := MetricGeodesicFlow3D.lt_of_deriv_monotone (f := fun s => -f s) (w := fun s => -u s)
    (c := fun _ => 1) (T := N) (M := 0)
    (fun s hs => by rw [one_mul]; exact (hf s hs).neg) (fun _ _ => one_pos)
    (fun s hs z hz hsz => neg_le_neg (hanti hs hz hsz)) (by simp [h0]) (by simp [hN0])
    (Or.inr (by simpa using hu0)) ht
  simpa using hlt

/-! ## Strict convexity near a point -/

section Bnc

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncChordReparam
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {H : V2 → ℝ → (V2 →L[ℝ] V2)}

/-- **Uniform strict convexity.** If `⟪∂ₙH(y, 0) w, w⟫ < 0` for every `w ≠ 0`, the same holds at
every `(a, r)` near `(y, 0)`. -/
theorem exists_dNor_neg (hH : IsBncMetric H) {y : V2}
    (hy : ∀ w : V2, w ≠ 0 → ⟪dNor H y 0 w, w⟫ < 0) :
    ∃ ε > 0, ∀ a : V2, ∀ r : ℝ, dist a y < ε → |r| < ε → ∀ w : V2, w ≠ 0 →
      ⟪dNor H a r w, w⟫ < 0 := by
  have hF : Continuous fun z : (V2 × ℝ) × V2 => ⟪dNor H z.1.1 z.1.2 z.2, z.2⟫ :=
    (((contDiff_dNor hH.smooth).continuous.comp continuous_fst).clm_apply continuous_snd).inner
      continuous_snd
  have hev : ∀ᶠ p in 𝓝 ((y, 0) : V2 × ℝ), ∀ w ∈ sphere (0 : V2) 1,
      ⟪dNor H p.1 p.2 w, w⟫ < 0 := by
    refine (isCompact_sphere (0 : V2) 1).eventually_forall_of_forall_eventually fun w hw => ?_
    have hw0 : w ≠ 0 := ne_zero_of_mem_unit_sphere ⟨w, hw⟩
    exact (hF.tendsto ((y, 0), w)).eventually (Iio_mem_nhds (hy w hw0))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun a r ha hr w hw => ?_⟩
  have hp : dist ((a, r) : V2 × ℝ) (y, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact max_lt ha hr
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖w‖⁻¹ • w ∈ sphere (0 : V2) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hεP hp _ hu
  have hw' : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hw', map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  exact mul_neg_of_pos_of_neg hn (mul_neg_of_pos_of_neg hn h)

lemma bncVel_bncState (H : V2 → ℝ → (V2 →L[ℝ] V2)) (q : Phase 3) :
    bncVel (bncState H q) = bncCometric H q.1 q.2 := emb_tanPart _

/-- **J9c, chord inside.** Let `⟪∂ₙH(a, r) w, w⟫ < 0` for `w ≠ 0` and `(a, r)` within `ε` of
`(y, 0)`. A unit geodesic of `bncCometric H` from a boundary point (`x₀ = 0`) that stays within
`ε` of `(y, 0)` and in `closedBall 0 R` up to time `N > 0`, and is on the boundary at `N`, read in
boundary normal form, is a chord on `[0, N]`. -/
theorem isChord_metricFlow (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2} {ε : ℝ}
    (hε : ∀ a : V2, ∀ r : ℝ, dist a y < ε → |r| < ε → ∀ w : V2, w ≠ 0 →
      ⟪dNor H a r w, w⟫ < 0)
    {q : Phase 3} (hq : metricHam (bncCometric H) q = 1 / 2) (hq0 : q.1 0 = 0) {N : ℝ}
    (hN : 0 < N)
    (hin : ∀ t ∈ Icc 0 N, ‖(metricFlow (isCometric_bncCometric hH) hR t q).1‖ ≤ R ∧
      dist (tanPart (metricFlow (isCometric_bncCometric hH) hR t q).1) y < ε ∧
      |(metricFlow (isCometric_bncCometric hH) hR t q).1 0| < ε)
    (hNb : (metricFlow (isCometric_bncCometric hH) hR N q).1 0 = 0) :
    IsChord H (fun t => bncState H (metricFlow (isCometric_bncCometric hH) hR t q)) N := by
  have hGb := isCometric_bncCometric hH
  set γ := fun t => bncState H (metricFlow hGb hR t q) with hγdef
  have hband : metricHam (bncCometric H) q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  have hγ : IsGeodesicOn H γ N := isGeodesicOn_metricFlow hH hR hband fun t ht => (hin t ht).1
  have hd : ∀ t ∈ Icc 0 N, HasDerivAt (fun s => (γ s).2.2.1) (γ t).2.2.2 t ∧
      HasDerivAt (fun s => (γ s).2.2.2)
        (geoP H (γ t).1 (γ t).2.2.1 (γ t).2.1 (γ t).2.2.2) t := by
    intro t ht
    have h := hγ t ht
    rw [geoField_apply] at h
    exact ⟨h.snd.snd.fst, h.snd.snd.snd⟩
  have hneg : ∀ t ∈ Icc 0 N, (γ t).2.1 ≠ 0 →
      geoP H (γ t).1 (γ t).2.2.1 (γ t).2.1 (γ t).2.2.2 < 0 := by
    intro t ht hb
    rw [geoP]
    exact mul_neg_of_pos_of_neg (by norm_num) (hε _ _ (hin t ht).2.1 (hin t ht).2.2 _ hb)
  have hvel : ∀ t, bncVel (γ t) ≠ 0 := by
    intro t h0
    have hE := metricFlow_ham hGb hR q t
    rw [hq] at hE
    simp only [hγdef, bncVel_bncState] at h0
    simp only [metricHam, h0, inner_zero_right, mul_zero] at hE
    norm_num at hE
  obtain ⟨hu0, hpos⟩ := depth_pos_of_concave hN (fun t ht => (hd t ht).1)
    (fun t ht => (hd t ht).2)
    (fun t ht => by
      by_cases hb : (γ t).2.1 = 0
      · simp [geoP, hb]
      · exact (hneg t ht hb).le)
    (fun t ht hu => by
      refine hneg t ht fun hb => hvel t ?_
      rw [bncVel, hb, hu]; ext i; fin_cases i <;> simp [emb])
    (by simp [hγdef, bncState, metricFlow_zero, hq0]) (by simpa [hγdef, bncState] using hNb)
  exact ⟨hN, hγ, by simp [hγdef, bncState, metricFlow_zero, hq0], hu0,
    by simpa [hγdef, bncState] using hNb, hpos⟩

lemma sub_emb_eq (x : Ed 3) (y : V2) : x - emb y 0 = emb (tanPart x - y) (x 0) := by
  ext i; fin_cases i <;> simp [emb, tanPart]

lemma norm_emb_sq (w : V2) (r : ℝ) : ‖emb w r‖ ^ 2 = r ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb, real_inner_self_eq_norm_sq]; ring

/-- A point within `δ` of the boundary point `(y, 0)` has tangential part within `δ` of `y` and
depth less than `δ` in absolute value. -/
lemma tan_depth_lt {x : Ed 3} {y : V2} {δ : ℝ} (h : ‖x - emb y 0‖ < δ) :
    dist (tanPart x) y < δ ∧ |x 0| < δ := by
  rw [sub_emb_eq] at h
  have h2 := norm_emb_sq (tanPart x - y) (x 0)
  have hn := norm_nonneg (emb (tanPart x - y) (x 0))
  constructor
  · rw [dist_eq_norm]
    nlinarith [norm_nonneg (tanPart x - y), sq_nonneg (x 0)]
  · have : |x 0| ^ 2 = x 0 ^ 2 := sq_abs _
    nlinarith [abs_nonneg (x 0), sq_nonneg ‖tanPart x - y‖]

/-- The `bncMat H`-length of the straight boundary segment from `a` to `b`. -/
lemma segLen_le (hH : IsBncMetric H) {y : V2} {K : ℝ}
    (hK : ∀ z ∈ closedBall (emb y 0) 1, ∀ u, riemSpeed (bncMat H) z u ≤ K * ‖u‖)
    {a b : V2} (ha : dist a y < 1 / 2) (hb : dist b y < 1 / 2) :
    riemCurveLen (bncMat H) (fun s => emb a 0 + s • emb (b - a) 0) 0 1 ≤ K * ‖b - a‖ := by
  set v := emb (b - a) 0
  have hc : Continuous fun s : ℝ => riemSpeed (bncMat H) (emb a 0 + s • v) v :=
    (continuous_riemSpeed (continuous_bncMat hH)).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc.intervalIntegrable _ _)
    intervalIntegrable_const fun s hs => by
      have hseg : a + s • (b - a) ∈ ball y (1 / 2) :=
        (convex_ball y (1 / 2)).add_smul_sub_mem (mem_ball.2 ha) (mem_ball.2 hb) hs
      have hz : emb a 0 + s • v ∈ closedBall (emb y 0) 1 := by
        rw [emb_add_smul, mem_closedBall, dist_eq_norm, emb_sub_emb, norm_emb_zero,
          ← dist_eq_norm]
        exact (mem_ball.1 hseg).le.trans (by norm_num)
      have := hK _ hz v
      rw [norm_emb_zero] at this; exact this
  simp only [riemCurveLen, deriv_segment]
  convert hm using 1; simp

/-- **J9c.** Let the boundary normal form `H` be strictly convex at `y`. Then there are a simple
ball `U = ball (y, 0) δ` of `bncCometric H` and `σ > 0` such that for boundary points `a ≠ b`
within `σ` of `y`: the `U`-geodesic from `(b, 0)` to `(a, 0)` (`exp_{(b,0)} ζ = (a, 0)`), read in
boundary normal form, is a chord, and its length `|ζ|` is the boundary distance `d(a, b)` in the
half box `halfBox y ρ`. -/
theorem exists_bdist_eq_chord (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2}
    (hy : ‖emb y 0‖ < R) (hconv : ∀ w : V2, w ≠ 0 → ⟪dNor H y 0 w, w⟫ < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, IsMetricSimpleOn (isCometric_bncCometric hH) hR (ball (emb y 0) δ) ∧
      ∃ σ > 0, σ < δ ∧ ∀ a b : V2, dist a y < σ → dist b y < σ → a ≠ b →
        ∃ ζ ∈ metricPolarDomain (isCometric_bncCometric hH) hR (emb b 0) (ball (emb y 0) δ),
          metricExp (isCometric_bncCometric hH) hR (emb b 0) ζ = emb a 0 ∧
          bdist (halfBox y ρ) H a b = metricNorm (bncCometric H) (emb b 0) ζ ∧
          IsChord H (fun t => bncState H (metricFlow (isCometric_bncCometric hH) hR t
            (emb b 0, metricDir (bncCometric H) (emb b 0) ζ)))
            (metricNorm (bncCometric H) (emb b 0) ζ) := by
  have hGb := isCometric_bncCometric hH
  set p := emb y 0 with hp
  obtain ⟨ε, hε, hεn⟩ := exists_dNor_neg hH hconv
  -- speed bounds for `bncMat H` near `p`
  have hgc := continuous_bncMat hH
  have hq : ∀ u : Ed 3, u ≠ 0 → 0 < quadF (bncMat H) p u := by
    intro u hu
    rw [quadF_bncMat]
    by_cases ht : tanPart u = 0
    · have h0 : u 0 ≠ 0 := by
        intro h0; apply hu; rw [← emb_tanPart u, ht, h0]; ext i; fin_cases i <;> simp [emb]
      rw [ht, map_zero, inner_zero_left, zero_add]; positivity
    · have := hH.pos (tanPart p) (p 0) _ ht; positivity
  obtain ⟨c, hc, hcS⟩ := exists_speed_lower hgc hq ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨r2, hr2, hr2b⟩ := exists_ball_speed hgc p hcS one_pos
  obtain ⟨K, hK⟩ := exists_speed_upper hgc p 1
  -- the simple ball
  have hev := (eventually_isMetricSimpleOn_ball hGb hR hy).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min ε ρ) (min r2 (1 / 2)) by positivity))
  obtain ⟨δ, ⟨hU, -⟩, hδ0, hδm⟩ := hev.exists
  have hδε : δ ≤ ε := hδm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδρ : δ ≤ ρ := hδm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδr : δ ≤ r2 := hδm.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδh : δ ≤ 1 / 2 := hδm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set U := ball p δ with hUdef
  set σ := min (δ / 2) (c * δ / (4 * (|K| + 1))) with hσdef
  have hσ : 0 < σ := by positivity
  have hσδ : σ < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ0, hU, σ, hσ, hσδ, fun a b ha hb hab => ?_⟩
  have hmemU : ∀ z : V2, dist z y < σ → emb z 0 ∈ U := fun z hz => by
    rw [hUdef, mem_ball, dist_eq_norm, hp, emb_sub_emb, norm_emb_zero, ← dist_eq_norm]
    exact hz.trans hσδ
  have haU := hmemU a ha
  have hbU := hmemU b hb
  have hne : emb a 0 ≠ emb b 0 := fun h => hab (by simpa using congrArg tanPart h)
  obtain ⟨ζ, hζ, hζa⟩ := (hU.bijOn _ hbU).surjOn ⟨haU, hne⟩
  set N := metricNorm (bncCometric H) (emb b 0) ζ with hNdef
  set θ := metricDir (bncCometric H) (emb b 0) ζ
  set q : Phase 3 := (emb b 0, θ)
  have hN : 0 < N := metricNorm_pos hGb hζ.1
  have hθ : metricHam (bncCometric H) q = 1 / 2 := metricHam_metricDir hGb hζ.1
  have hend : (metricFlow hGb hR N q).1 = emb a 0 := hζa
  have hinU : ∀ t ∈ Icc 0 N, (metricFlow hGb hR t q).1 ∈ U := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hbU
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hζ.2 _ hs
      rwa [metricExp_smul hGb hR _ _ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  have hnear : ∀ t ∈ Icc 0 N, dist (tanPart (metricFlow hGb hR t q).1) y < δ ∧
      |(metricFlow hGb hR t q).1 0| < δ := fun t ht => by
    have := hinU t ht
    rw [hUdef, mem_ball, dist_eq_norm] at this
    exact tan_depth_lt this
  have hchord : IsChord H (fun t => bncState H (metricFlow hGb hR t q)) N :=
    isChord_metricFlow hH hR (ε := ε)
      (fun a' r ha' hr w hw => hεn a' r ha' hr w hw) hθ (by simp [q]) hN
      (fun t ht => ⟨hU.subset_ball (hinU t ht) |> mem_closedBall_zero_iff.1,
        (hnear t ht).1.trans_le hδε, (hnear t ht).2.trans_le hδε⟩)
      (by rw [hend]; simp)
  -- the geodesic lies in the half box
  have hdepth : ∀ t ∈ Icc 0 N, 0 ≤ (metricFlow hGb hR t q).1 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; simp [q]
    rcases ht.2.lt_or_eq with h' | h'
    · exact (hchord.2.2.2.2.2 t ⟨h, h'⟩).le
    · rw [h', hend]; simp
  have hbox : ∀ t ∈ Icc 0 N, (metricFlow hGb hR t q).1 ∈ halfBox y ρ := fun t ht =>
    ⟨(hnear t ht).1.trans_le hδρ, hdepth t ht,
      (le_abs_self _).trans_lt ((hnear t ht).2.trans_le hδρ)⟩
  have hg : ∀ x v, (bncMat H x).mulVec (bncCometric H x v).ofLp = v.ofLp :=
    bncMat_mulVec_bncCometric hH
  have hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hGb hR t q).1‖ ≤ R := fun t ht =>
    mem_closedBall_zero_iff.1 (hU.subset_ball (hinU t ht))
  -- the reversed geodesic: an admissible curve of length `N`
  set γ₀ : ℝ → Ed 3 := fun s => (metricFlow hGb hR (N * (1 - s)) q).1
  have hγ₀ : AdmissibleCurve (halfBox y ρ) (emb a 0) (emb b 0) γ₀ := by
    refine ⟨by simp [γ₀, hend], by simp [γ₀, metricFlow_zero, q], fun s hs => ?_, ?_⟩
    · exact hbox _ ⟨mul_nonneg hN.le (by linarith [hs.2]), by nlinarith [hs.1]⟩
    · have hlin : ContDiff ℝ 1 fun s : ℝ => (q, N * (1 - s)) :=
        contDiff_const.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact (contDiff_metricFlow_fst hGb hR 1).comp hlin
  have hlen₀ : riemCurveLen (bncMat H) γ₀ 0 1 = N :=
    riemCurveLen_reverse_geodesic hGb hR hg hθ hN.le hball
  -- `N = r_b(a)` is at most the straight segment
  have hcal : metricPolarCalib hGb hR U (emb b 0) (emb a 0) = N := by
    rw [← hζa]; exact metricPolarCalib_metricExp hGb hR hU hbU hζ
  have haσ : dist a y < 1 / 2 := ha.trans (hσδ.trans_le hδh)
  have hbσ : dist b y < 1 / 2 := hb.trans (hσδ.trans_le hδh)
  have hseg : AdmissibleCurve U (emb a 0) (emb b 0) (fun s => emb a 0 + s • emb (b - a) 0) := by
    refine ⟨by simp, by
      change emb a 0 + (1 : ℝ) • emb (b - a) 0 = emb b 0; rw [one_smul, ← emb_sub_emb]; abel,
      fun s hs => ?_, by fun_prop⟩
    have := (convex_ball p δ).add_smul_sub_mem haU hbU hs
    rwa [emb_sub_emb] at this
  have hNK : N ≤ |K| * ‖b - a‖ := by
    rw [← hcal]
    refine (metricPolarCalib_le_riemCurveLen hGb hR hgc hg hU subset_rfl hbU hne hseg).trans ?_
    exact (segLen_le hH hK haσ hbσ).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  have hba : ‖b - a‖ < 2 * σ := by
    rw [← dist_eq_norm]; linarith [dist_triangle_right b a y]
  have hNc : N < c * (δ - ‖emb a 0 - p‖) := by
    rw [hp, emb_sub_emb, norm_emb_zero, ← dist_eq_norm]
    have h1 : σ ≤ c * δ / (4 * (|K| + 1)) := min_le_right _ _
    have h2 : σ ≤ δ / 2 := min_le_left _ _
    have h3 : |K| * ‖b - a‖ ≤ |K| * (2 * σ) := mul_le_mul_of_nonneg_left hba.le (abs_nonneg K)
    have h4 : |K| * (2 * σ) ≤ (|K| + 1) * (2 * σ) := by nlinarith [abs_nonneg K]
    have h5 : (|K| + 1) * (2 * σ) ≤ c * δ / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (|K| + 1) by positivity)
      calc (|K| + 1) * (2 * σ) = 2 * (|K| + 1) * σ := by ring
        _ ≤ 2 * (|K| + 1) * (c * δ / (4 * (|K| + 1))) := this
        _ = c * δ / 2 := by field_simp; ring
    have h6 : c * δ / 2 < c * (δ - dist a y) := by nlinarith
    linarith
  -- `d(a, b) = N`
  have hlow : N ≤ bdist (halfBox y ρ) H a b := by
    refine le_riemDist_of_forall _ ⟨γ₀, hγ₀⟩ fun γ hγ => ?_
    by_cases hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U
    · rw [← hcal]
      exact metricPolarCalib_le_riemCurveLen hGb hR hgc hg hU subset_rfl hbU hne
        ⟨hγ.1, hγ.2.1, hin, hγ.2.2.2⟩
    · push Not at hin
      obtain ⟨t, ht, htU⟩ := hin
      have hout : δ ≤ ‖γ t - p‖ := by
        by_contra hlt; push Not at hlt
        exact htU (by rw [hUdef, mem_ball, dist_eq_norm]; exact hlt)
      have hxr : ‖emb a 0 - p‖ < δ := by
        have := haU; rwa [hUdef, mem_ball, dist_eq_norm] at this
      have := exit_length hgc hc
        (fun z hz u => (hr2b z (closedBall_subset_closedBall hδr hz) u).1) hxr hγ.2.2.2 hγ.1
        ⟨t, ht, hout⟩
      linarith
  have hup : bdist (halfBox y ρ) H a b ≤ N := by
    rw [← hlen₀]; exact riemDist_le_riemCurveLen hγ₀
  exact ⟨ζ, hζ, hζa, le_antisymm hup hlow, hchord⟩

/-- **J9d, first variation.** In the setting of `exists_bdist_eq_chord` (stated here as the
hypothesis `hbd`), a boundary normal geodesic `γ` on `[0, s]` from `(a, w, 0, λ)`, `λ > 0`, that
stays in the simple ball `U` and is on the boundary at `s`, with both ends within `σ` of `y`,
minimizes: its length `s |(w, λ)|_g` is `d(a, b)`, and `a' ↦ d(a', b)` has derivative
`-⟪H(a, 0) w, ·⟫ / |(w, λ)|_g` at `a`. -/
theorem chordMinimizes_of_inU (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2} {ρ δ σ : ℝ}
    (hU : IsMetricSimpleOn (isCometric_bncCometric hH) hR (ball (emb y 0) δ))
    (hbd : ∀ a b : V2, dist a y < σ → dist b y < σ → a ≠ b →
      ∃ ζ ∈ metricPolarDomain (isCometric_bncCometric hH) hR (emb b 0) (ball (emb y 0) δ),
        metricExp (isCometric_bncCometric hH) hR (emb b 0) ζ = emb a 0 ∧
        bdist (halfBox y ρ) H a b = metricNorm (bncCometric H) (emb b 0) ζ)
    {γ : ℝ → V2 × V2 × ℝ × ℝ} {s : ℝ} (hs : 0 < s) (hγ : IsGeodesicOn H γ s) {a w : V2}
    {lam : ℝ} (h0 : γ 0 = (a, w, 0, lam)) (hlam : 0 < lam) (hsb : (γ s).2.2.1 = 0)
    (hin : ∀ t ∈ Icc 0 s, bncPos (γ t) ∈ ball (emb y 0) δ) (ha : dist a y < σ)
    (hb : dist (γ s).1 y < σ) :
    a ≠ (γ s).1 ∧ ChordMinimizes (halfBox y ρ) H γ s := by
  have hGb := isCometric_bncCometric hH
  set U := ball (emb y 0) δ with hUdef
  set b := (γ s).1
  set ξ₀ := bncMom H (γ 0) with hξ₀
  have hξ₀e : ξ₀ = emb (H a 0 w) lam := by rw [hξ₀, h0]; rfl
  have hp0 : bncPos (γ 0) = emb a 0 := by rw [h0]; rfl
  have hps : bncPos (γ s) = emb b 0 := by
    change emb (γ s).1 (γ s).2.2.1 = emb b 0; rw [hsb]
  have hξ₀0 : ξ₀ ≠ 0 := by
    rw [hξ₀, h0]; exact bncMom_ne_zero_of_pos hlam
  set σ₀ := metricNorm (bncCometric H) (emb a 0) ξ₀ with hσ₀
  have hσ₀b : σ₀ = bSpeed H a w lam := by
    rw [hσ₀, ← hp0, hξ₀, h0]; exact metricNorm_bnc_boundary hH a w lam
  have hσ₀p : 0 < σ₀ := metricNorm_pos hGb hξ₀0
  have hballR : ∀ t ∈ Icc 0 s, ‖bncPos (γ t)‖ ≤ R := fun t ht =>
    mem_closedBall_zero_iff.1 (hU.subset_ball (hin t ht))
  have hexp := metricExp_bnc hH hR hγ hξ₀0 hballR
  rw [hp0] at hexp
  -- the exponential vector of the chord
  set ξ := s • ξ₀
  have hξdom : ξ ∈ metricPolarDomain hGb hR (emb a 0) U := by
    refine ⟨smul_ne_zero hs.ne' hξ₀0, fun s' hs' => ?_⟩
    have hts : s' * s ∈ Icc 0 s := ⟨mul_nonneg hs'.1.le hs.le, by nlinarith [hs'.2]⟩
    rw [smul_smul, hexp _ hts]; exact hin _ hts
  have haU : emb a 0 ∈ U := by rw [← hp0]; exact hin 0 ⟨le_rfl, hs.le⟩
  have hexpξ : metricExp hGb hR (emb a 0) ξ = emb b 0 := by
    rw [hexp s ⟨hs.le, le_rfl⟩, hps]
  have hab : a ≠ b := by
    intro h
    have := ((hU.bijOn _ haU).mapsTo hξdom).2
    rw [hexpξ, h] at this; exact this rfl
  refine ⟨hab, ?_⟩
  -- unit data at `a` and the reversed geodesic from `b`
  set θ := metricDir (bncCometric H) (emb a 0) ξ
  set T := metricNorm (bncCometric H) (emb a 0) ξ
  set qa : Phase 3 := (emb a 0, θ)
  have hθ : metricHam (bncCometric H) qa = 1 / 2 := metricHam_metricDir hGb hξdom.1
  have hT : T = s * σ₀ := metricNorm_smul _ _ hs.le
  have hTp : 0 < T := by rw [hT]; positivity
  have hθe : θ = σ₀⁻¹ • ξ₀ := by
    change metricDir (bncCometric H) (emb a 0) (s • ξ₀) = _
    rw [metricDir_smul hGb _ _ hs]; rfl
  have hendT : (metricFlow hGb hR T qa).1 = emb b 0 := hexpξ
  obtain ⟨hrN, hrD, hrE, hrC⟩ := metricExp_reverse hGb hR hθ hTp
  set ζ' := T • (-(metricFlow hGb hR T qa).2)
  rw [hendT] at hrN hrD hrE hrC
  have hpath : ∀ τ ∈ Icc 0 T, (metricFlow hGb hR τ qa).1 ∈ U := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact haU
    · have hs' : τ / T ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hTp, (div_le_one hTp).2 hτ.2⟩
      have := hξdom.2 _ hs'
      rwa [metricExp_smul hGb hR _ _ hs'.1, div_mul_cancel₀ _ hTp.ne'] at this
  have hζ'dom : ζ' ∈ metricPolarDomain hGb hR (emb b 0) U := by
    have hne : ζ' ≠ 0 := by
      intro h; have := hrN; rw [h, metricNorm_zero] at this; linarith
    refine ⟨hne, fun s' hs' => ?_⟩
    rw [metricExp_smul hGb hR _ _ hs'.1, hrN, hrD]
    have hflip := metricFlow_reverse hGb hR T (s' * T) qa
    have hv : velFlip (metricFlow hGb hR T qa) = (emb b 0, -(metricFlow hGb hR T qa).2) := by
      rw [velFlip, hendT]
    rw [hv] at hflip
    rw [hflip]
    exact hpath _ ⟨by nlinarith [hs'.2], by nlinarith [hs'.1]⟩
  -- the distance is the length of the chord
  have hbσ : dist b y < σ := hb
  obtain ⟨ζ, hζ, hζa, hd⟩ := hbd a b ha hbσ hab
  have hbU : emb b 0 ∈ U := by rw [← hendT]; exact hpath T ⟨hTp.le, le_rfl⟩
  have hζζ : ζ = ζ' := (hU.bijOn _ hbU).injOn hζ hζ'dom (by rw [hζa, hrE])
  have hlen : bdist (halfBox y ρ) H a b = s * bSpeed H a w lam := by
    rw [hd, hζζ, hrN, hT, hσ₀b]
  refine ⟨by rw [h0]; exact hlen, ?_⟩
  -- first variation
  have hcal : ∀ᶠ a' in 𝓝 a, bdist (halfBox y ρ) H a' b =
      metricPolarCalib hGb hR U (emb b 0) (emb a' 0) := by
    have hopen : IsOpen (ball y σ ∩ {b}ᶜ) := isOpen_ball.inter isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds ⟨mem_ball.2 ha, hab⟩] with a' ha'
    obtain ⟨ζ₁, hζ₁, hζ₁a, hd₁⟩ := hbd a' b ha'.1 hbσ ha'.2
    rw [hd₁, ← hζ₁a, metricPolarCalib_metricExp hGb hR hU hbU hζ₁]
  have hF := hasFDerivAt_metricPolarCalib hGb hR hU hbU hζ'dom
  rw [hrE] at hF
  have hF2 : HasFDerivAt (metricPolarCalib hGb hR U (emb b 0))
      (innerSL ℝ (metricEndCovector hGb hR (emb b 0) ζ')) (embT a) := by
    rw [embT_apply]; exact hF
  have hcomp := hF2.comp a (embT.hasFDerivAt (x := a))
  have hend : metricEndCovector hGb hR (emb b 0) ζ' = -θ := by
    rw [metricEndCovector]; exact hrC
  rw [hend] at hcomp
  have hL : (innerSL ℝ (-θ)).comp embT =
      -(bSpeed H a w lam)⁻¹ • innerSL ℝ (H a 0 w) := by
    ext z
    simp only [comp_apply, embT_apply, innerSL_apply_apply, smul_apply,
      smul_eq_mul, inner_neg_left, hθe, hξ₀e, inner_smul_left, RCLike.conj_to_real, inner_emb,
      mul_zero, zero_add, hσ₀b]
    ring
  rw [hL] at hcomp
  rw [h0]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hcal] with a' ha'
  rw [ha', Function.comp_apply, embT_apply]

lemma isGeodesicOn_mono {γ : ℝ → V2 × V2 × ℝ × ℝ} {S S' : ℝ} (hγ : IsGeodesicOn H γ S)
    (h : S' ≤ S) : IsGeodesicOn H γ S' := fun t ht => hγ t ⟨ht.1, ht.2.trans h⟩

lemma eventually_lt_of_hasDerivAt_neg {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u t < u 0 := by
  have h := (hu.tendsto_slope_zero_right).eventually (Iio_mem_nhds hd)
  filter_upwards [h, self_mem_nhdsWithin] with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : 0 < t := htp
  have := (mul_neg_iff.1 ht)
  rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
  · linarith
  · exact absurd (inv_pos.2 htp') (not_lt.2 h1.le)

lemma bncMom_timeScale (μ : ℝ) (γ : ℝ → V2 × V2 × ℝ × ℝ) (u : ℝ) :
    bncMom H (timeScale μ γ u) = μ • bncMom H (γ (μ * u)) := by
  simp only [bncMom, timeScale, map_smul, emb_smul]

/-- **J9d, short chords.** In the setting of `exists_bdist_eq_chord` (`hU`, `hbd`), let the
boundary be strictly convex at `a` (`dist a y < σ`) and `w ≠ 0`. For all small `λ > 0`, every
chord from `(a, w, 0, λ)` ends within `σ` of `y` and minimizes. -/
theorem short_of_setup (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2} {ρ δ σ : ℝ}
    (hU : IsMetricSimpleOn (isCometric_bncCometric hH) hR (ball (emb y 0) δ)) (hσδ : σ < δ)
    (hbd : ∀ a b : V2, dist a y < σ → dist b y < σ → a ≠ b →
      ∃ ζ ∈ metricPolarDomain (isCometric_bncCometric hH) hR (emb b 0) (ball (emb y 0) δ),
        metricExp (isCometric_bncCometric hH) hR (emb b 0) ζ = emb a 0 ∧
        bdist (halfBox y ρ) H a b = metricNorm (bncCometric H) (emb b 0) ζ)
    {a : V2} (ha : dist a y < σ) (hconva : ∀ w : V2, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    {w : V2} (hw : w ≠ 0) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ γ s, IsChord H γ s → γ 0 = (a, w, 0, lam) →
      (γ s).1 ∈ ball y σ ∧ ChordMinimizes (halfBox y ρ) H γ s := by
  have hGb := isCometric_bncCometric hH
  set U := ball (emb y 0) δ with hUdef
  set η := σ - dist a y with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hBU : ball (emb a 0) η ⊆ U := by
    intro z hz
    rw [hUdef, mem_ball]
    have h1 : dist (emb a 0) (emb y 0) = dist a y := by
      rw [dist_eq_norm, dist_eq_norm, emb_sub_emb, norm_emb_zero]
    calc dist z (emb y 0) ≤ dist z (emb a 0) + dist (emb a 0) (emb y 0) := dist_triangle _ _ _
      _ < η + dist a y := by rw [h1]; linarith [mem_ball.1 hz]
      _ = σ := by rw [hη]; ring
      _ < δ := hσδ
  obtain ⟨M, hM0, hM⟩ := exists_metricFlow_speed_bound hGb hR
  set τ₀ := η / (M + 1) with hτ₀
  have hτ₀p : 0 < τ₀ := by positivity
  have hnear : ∀ θ : Ed 3, ∀ t ∈ Icc 0 τ₀,
      (metricFlow hGb hR t (emb a 0, θ)).1 ∈ ball (emb a 0) η := by
    intro θ t ht
    rw [mem_ball, dist_eq_norm]
    have h1 := hM (emb a 0, θ) t ht.1
    have h2 : M * t ≤ M * τ₀ := mul_le_mul_of_nonneg_left ht.2 hM0
    have h3 : M * τ₀ < η := by
      rw [hτ₀, mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact h1.trans_lt (h2.trans_lt h3)
  have hR' : ∀ θ : Ed 3, ∀ t ∈ Icc 0 τ₀, ‖(metricFlow hGb hR t (emb a 0, θ)).1‖ ≤ R :=
    fun θ t ht => mem_closedBall_zero_iff.1 (hU.subset_ball (hBU (hnear θ t ht)))
  -- the initial covectors
  set ξ : ℝ → Ed 3 := fun lam => emb (H a 0 w) lam with hξ
  have hHw : H a 0 w ≠ 0 := by
    intro h; have := hH.pos a 0 w hw; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have hξ0 : ξ 0 ≠ 0 := by
    intro h; apply hHw
    have := congrArg tanPart h
    simp only [hξ, tanPart_emb] at this
    rw [this]; ext i; fin_cases i <;> simp [tanPart]
  set θ : ℝ → Ed 3 := fun lam => metricDir (bncCometric H) (emb a 0) (ξ lam) with hθ
  have hθE : ∀ lam, ξ lam ≠ 0 → metricHam (bncCometric H) (emb a 0, θ lam) = 1 / 2 :=
    fun lam h => metricHam_metricDir hGb h
  have hband : ∀ lam, ξ lam ≠ 0 →
      metricHam (bncCometric H) (emb a 0, θ lam) ∈ Icc (3 / 8 : ℝ) (5 / 8) := fun lam h => by
    rw [hθE lam h]; norm_num
  -- the tangent geodesic dips below the boundary
  set c₀ := fun t => bncState H (metricFlow hGb hR t (emb a 0, θ 0)) with hc₀
  have hc₀g : IsGeodesicOn H c₀ τ₀ := isGeodesicOn_metricFlow hH hR (hband 0 hξ0) (hR' _)
  have hc₀0 : (c₀ 0).2.2.2 = 0 := by
    simp [hc₀, bncState, metricFlow_zero, bncCometric_apply, hθ, metricDir, hξ, emb]
  have hvel0 : bncVel (c₀ 0) ≠ 0 := by
    intro h0
    have hE := hθE 0 hξ0
    simp only [hc₀, bncVel_bncState, metricFlow_zero] at h0
    simp only [metricHam, h0, inner_zero_right, mul_zero] at hE
    norm_num at hE
  have htan0 : (c₀ 0).2.1 ≠ 0 := by
    intro hb; apply hvel0; rw [bncVel, hb, hc₀0]; ext i; fin_cases i <;> simp [emb]
  have hgeoP : geoP H (c₀ 0).1 (c₀ 0).2.2.1 (c₀ 0).2.1 (c₀ 0).2.2.2 < 0 := by
    have h1 : (c₀ 0).1 = a := by simp [hc₀, bncState, metricFlow_zero]
    have h2 : (c₀ 0).2.2.1 = 0 := by simp [hc₀, bncState, metricFlow_zero]
    rw [geoP, h1, h2]
    exact mul_neg_of_pos_of_neg (by norm_num) (hconva _ htan0)
  have hd0 := hc₀g 0 ⟨le_rfl, hτ₀p.le⟩
  rw [geoField_apply] at hd0
  have hu_ev := eventually_lt_of_hasDerivAt_neg hd0.snd.snd.snd hgeoP
  rw [hc₀0] at hu_ev
  obtain ⟨t₂, ht₂, ht₂s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hu_ev
  set t₁ := min t₂ τ₀ / 2 with ht₁
  have ht₂p : 0 < t₂ := ht₂
  have ht₁p : 0 < t₁ := by positivity
  have ht₁t₂ : t₁ < t₂ := by rw [ht₁]; linarith [min_le_left t₂ τ₀]
  have ht₁τ : t₁ ≤ τ₀ := by rw [ht₁]; linarith [min_le_right t₂ τ₀]
  have hf₀ : (c₀ t₁).2.2.1 < 0 := by
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun t => (c₀ t).2.2.1)
      (fun t => (c₀ t).2.2.2) ht₁p
      (fun t ht => by
        have := hc₀g t ⟨ht.1, ht.2.trans ht₁τ⟩
        rw [geoField_apply] at this
        have h3 : HasDerivAt (fun s => (c₀ s).2.2.1) (c₀ t).2.2.2 t := this.snd.snd.fst
        exact h3.continuousAt.continuousWithinAt)
      (fun t ht => by
        have := hc₀g t ⟨ht.1.le, ht.2.le.trans ht₁τ⟩
        rw [geoField_apply] at this
        exact this.snd.snd.fst)
    have hneg : (c₀ c).2.2.2 < 0 := ht₂s ⟨hc.1, hc.2.trans ht₁t₂⟩
    have hz : (c₀ 0).2.2.1 = 0 := by simp [hc₀, bncState, metricFlow_zero]
    rw [hcs, hz, sub_zero, sub_zero] at hneg
    exact (div_neg_iff.1 hneg).elim (fun h => absurd h.2 (not_lt.2 ht₁p.le)) (fun h => h.1)
  -- continuity in `λ`
  have hξc : Continuous ξ := by
    rw [hξ]; simp_rw [emb_eq]; fun_prop
  have hθc : ContinuousAt θ 0 := by
    have hN : ContinuousAt (fun lam => metricNorm (bncCometric H) (emb a 0) (ξ lam)) 0 :=
      ((continuous_metricNorm (emb a 0)).comp hξc).continuousAt
    have hN0 : metricNorm (bncCometric H) (emb a 0) (ξ 0) ≠ 0 := (metricNorm_pos hGb hξ0).ne'
    exact (hN.inv₀ hN0).smul hξc.continuousAt
  have hΦc : ContinuousAt (fun lam => (metricFlow hGb hR t₁ (emb a 0, θ lam)).1 0) 0 := by
    have hfl := (metricFlow_contDiff hGb hR 0).continuous
    have : ContinuousAt (fun lam => ((emb a 0, θ lam), t₁)) 0 :=
      (continuousAt_const.prodMk hθc).prodMk continuousAt_const
    exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousAt.comp
      ((continuous_fst.comp hfl).continuousAt.comp this)
  have hΦ0 : (metricFlow hGb hR t₁ (emb a 0, θ 0)).1 0 < 0 := hf₀
  have hev := (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (hΦc.eventually (Iio_mem_nhds hΦ0))
  filter_upwards [hev, self_mem_nhdsWithin] with lam hΦ hlam γ s hch h0
  have hlam' : 0 < lam := hlam
  -- the chord, run at unit speed, is the flow from `(a, θ λ)`
  have hξl : ξ lam ≠ 0 := bncMom_ne_zero_of_pos (H := H) (X := (a, w, 0, lam)) hlam'
  have hmomγ : bncMom H (γ 0) = ξ lam := by rw [h0]; rfl
  set σl := metricNorm (bncCometric H) (emb a 0) (ξ lam) with hσl
  have hσlp : 0 < σl := metricNorm_pos hGb hξl
  have hμ : 0 < σl⁻¹ := inv_pos.2 hσlp
  set γ' := timeScale σl⁻¹ γ
  have hγ' : IsGeodesicOn H γ' (s / σl⁻¹) := hasDerivAt_timeScale hμ hch.2.1
  set T := s / σl⁻¹ with hT
  have hTe : T = σl * s := by rw [hT, div_inv_eq_mul, mul_comm]
  have hposγ' : ∀ u, bncPos (γ' u) = bncPos (γ (σl⁻¹ * u)) := fun u => rfl
  have hγ'0 : γ' 0 = bncState H (metricFlow hGb hR 0 (emb a 0, θ lam)) := by
    rw [metricFlow_zero, ← bncState_bnc hH (γ' 0), hposγ', bncMom_timeScale, mul_zero, h0]
    congr 2
  set c := fun t => bncState H (metricFlow hGb hR t (emb a 0, θ lam)) with hc
  have hcg : IsGeodesicOn H c τ₀ := isGeodesicOn_metricFlow hH hR (hband lam hξl) (hR' _)
  have hTlt : T < t₁ := by
    by_contra hle; push Not at hle
    have heq := eqOn_of_geodesic hH (isGeodesicOn_mono hγ' hle) (isGeodesicOn_mono hcg ht₁τ)
      hγ'0 ⟨ht₁p.le, le_rfl⟩
    have hd : (γ' t₁).2.2.1 = (γ (σl⁻¹ * t₁)).2.2.1 := rfl
    have hle' : σl⁻¹ * t₁ ≤ s := by
      rw [hTe] at hle
      have := mul_le_mul_of_nonneg_left hle hμ.le
      rwa [← mul_assoc, inv_mul_cancel₀ hσlp.ne', one_mul] at this
    have hnn : 0 ≤ (γ (σl⁻¹ * t₁)).2.2.1 := by
      rcases hle'.lt_or_eq with h | h
      · exact (hch.2.2.2.2.2 _ ⟨mul_pos hμ ht₁p, h⟩).le
      · rw [h, hch.2.2.2.2.1]
    have : (c t₁).2.2.1 < 0 := hΦ
    rw [← heq, hd] at this
    linarith
  have heq := eqOn_of_geodesic hH hγ' (isGeodesicOn_mono hcg (hTlt.le.trans ht₁τ)) hγ'0
  have hin : ∀ t ∈ Icc 0 s, bncPos (γ t) ∈ ball (emb a 0) η := by
    intro t ht
    have hts : σl * t ∈ Icc 0 T := ⟨mul_nonneg hσlp.le ht.1, by
      rw [hTe]; exact mul_le_mul_of_nonneg_left ht.2 hσlp.le⟩
    have h1 : bncPos (γ t) = bncPos (γ' (σl * t)) := by
      rw [hposγ', ← mul_assoc, inv_mul_cancel₀ hσlp.ne', one_mul]
    rw [h1, heq hts]
    simp only [hc, bncPos_bncState]
    exact hnear _ _ ⟨hts.1, hts.2.trans (hTlt.le.trans ht₁τ)⟩
  have hbs : bncPos (γ s) = emb (γ s).1 0 := by
    change emb (γ s).1 (γ s).2.2.1 = _; rw [hch.2.2.2.2.1]
  have hb : dist (γ s).1 y < σ := by
    have h1 := hin s ⟨hch.1.le, le_rfl⟩
    rw [hbs, mem_ball, dist_eq_norm, emb_sub_emb, norm_emb_zero, ← dist_eq_norm] at h1
    have := dist_triangle (γ s).1 a y
    rw [hη] at h1; linarith
  refine ⟨mem_ball.2 hb, ?_⟩
  exact (chordMinimizes_of_inU hH hR hU hbd hch.1 hch.2.1 h0 hlam' hch.2.2.2.2.1
    (fun t ht => hBU (hin t ht)) ha hb).2

/-- **J9d, reach.** In the setting of `exists_bdist_eq_chord` (all four clauses, `hbd`), any two
distinct boundary points within `σ` of `y` are joined by a minimizing chord. -/
theorem reach_of_setup (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2} {ρ δ σ : ℝ}
    (hU : IsMetricSimpleOn (isCometric_bncCometric hH) hR (ball (emb y 0) δ)) (hσδ : σ < δ)
    (hbd : ∀ a b : V2, dist a y < σ → dist b y < σ → a ≠ b →
      ∃ ζ ∈ metricPolarDomain (isCometric_bncCometric hH) hR (emb b 0) (ball (emb y 0) δ),
        metricExp (isCometric_bncCometric hH) hR (emb b 0) ζ = emb a 0 ∧
        bdist (halfBox y ρ) H a b = metricNorm (bncCometric H) (emb b 0) ζ ∧
        IsChord H (fun t => bncState H (metricFlow (isCometric_bncCometric hH) hR t
          (emb b 0, metricDir (bncCometric H) (emb b 0) ζ)))
          (metricNorm (bncCometric H) (emb b 0) ζ))
    {a b : V2} (ha : dist a y < σ) (hb : dist b y < σ) (hab : a ≠ b) :
    ∃ γ s, IsChord H γ s ∧ (γ 0).1 = a ∧ (γ s).1 = b ∧ ChordMinimizes (halfBox y ρ) H γ s := by
  have hGb := isCometric_bncCometric hH
  obtain ⟨ζ, hζ, hζb, -, hch⟩ := hbd b a hb ha (Ne.symm hab)
  set N := metricNorm (bncCometric H) (emb a 0) ζ with hNdef
  set q : Phase 3 := (emb a 0, metricDir (bncCometric H) (emb a 0) ζ) with hq
  set γ := fun t => bncState H (metricFlow hGb hR t q) with hγ
  have hN : 0 < N := hch.1
  have hpos : ∀ t, bncPos (γ t) = (metricFlow hGb hR t q).1 := fun t => bncPos_bncState _ _
  have hend : (metricFlow hGb hR N q).1 = emb b 0 := hζb
  have hinU : ∀ t ∈ Icc 0 N, bncPos (γ t) ∈ ball (emb y 0) δ := by
    intro t ht
    rw [hpos]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero, hq, mem_ball, dist_eq_norm, emb_sub_emb, norm_emb_zero,
        ← dist_eq_norm]
      exact ha.trans hσδ
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hζ.2 _ hs
      rwa [metricExp_smul hGb hR _ _ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  have h1 : (γ 0).1 = a := by
    simp only [hγ, metricFlow_zero, hq, bncState, tanPart_emb]
  have h2 : (γ N).1 = b := by
    simp only [hγ, bncState]; rw [hend, tanPart_emb]
  have h0 : γ 0 = (a, (γ 0).2.1, 0, (γ 0).2.2.2) :=
    Prod.ext h1 (Prod.ext rfl (Prod.ext hch.2.2.1 rfl))
  have hb' : dist (γ N).1 y < σ := by rw [h2]; exact hb
  refine ⟨γ, N, hch, h1, h2, ?_⟩
  exact (chordMinimizes_of_inU hH hR hU (fun a' b' ha' hb' hab' => by
      obtain ⟨ζ', h1', h2', h3', -⟩ := hbd a' b' ha' hb' hab'
      exact ⟨ζ', h1', h2', h3'⟩) hN hch.2.1 h0 hch.2.2.2.1 hch.2.2.2.2.1 hinU ha hb').2

/-- **J9d, assembly.** In the setting of `exists_bdist_eq_chord`, with the boundary strictly
convex at every point within `σ` of `y`, chords minimize locally on every smaller ball. -/
theorem localChordsMinimize_of_setup (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {y : V2}
    {ρ δ σ : ℝ}
    (hU : IsMetricSimpleOn (isCometric_bncCometric hH) hR (ball (emb y 0) δ)) (hσδ : σ < δ)
    (hbd : ∀ a b : V2, dist a y < σ → dist b y < σ → a ≠ b →
      ∃ ζ ∈ metricPolarDomain (isCometric_bncCometric hH) hR (emb b 0) (ball (emb y 0) δ),
        metricExp (isCometric_bncCometric hH) hR (emb b 0) ζ = emb a 0 ∧
        bdist (halfBox y ρ) H a b = metricNorm (bncCometric H) (emb b 0) ζ ∧
        IsChord H (fun t => bncState H (metricFlow (isCometric_bncCometric hH) hR t
          (emb b 0, metricDir (bncCometric H) (emb b 0) ζ)))
          (metricNorm (bncCometric H) (emb b 0) ζ))
    (hconv : ∀ a : V2, dist a y < σ → ∀ w : V2, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    {σ' : ℝ} (hσ' : σ' ≤ σ) :
    LocalChordsMinimize (halfBox y ρ) H (ball y σ') := by
  have hbd' : ∀ a b : V2, dist a y < σ' → dist b y < σ' → a ≠ b → _ :=
    fun a b ha hb hab => hbd a b (ha.trans_le hσ') (hb.trans_le hσ') hab
  refine ⟨fun a ha w hw => ?_, fun a ha b hb hab =>
    reach_of_setup hH hR hU (hσ'.trans_lt hσδ) hbd' (mem_ball.1 ha) (mem_ball.1 hb) hab⟩
  exact short_of_setup hH hR hU (hσ'.trans_lt hσδ) (fun a b ha hb hab => by
      obtain ⟨ζ', h1', h2', h3', -⟩ := hbd' a b ha hb hab
      exact ⟨ζ', h1', h2', h3'⟩) (mem_ball.1 ha)
    (hconv a ((mem_ball.1 ha).trans_le hσ')) hw

/-- **J9d.** If the boundary normal form `H` is strictly convex at `y`, chords minimize locally
on every small enough ball around `y`, in any half box around `y`. -/
theorem eventually_localChordsMinimize (hH : IsBncMetric H) {y : V2}
    (hconv : ∀ w : V2, w ≠ 0 → ⟪dNor H y 0 w, w⟫ < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), LocalChordsMinimize (halfBox y ρ) H (ball y σ) := by
  have hR : (0 : ℝ) < ‖emb y 0‖ + 1 := by positivity
  obtain ⟨δ, -, hU, σ, hσ, hσδ, hbd⟩ :=
    exists_bdist_eq_chord hH hR (lt_add_one _) hconv hρ
  obtain ⟨ε, hε, hεn⟩ := exists_dNor_neg hH hconv
  filter_upwards [Ioo_mem_nhdsGT (lt_min hσ hε)] with σ' hσ'
  have hσ'σ : σ' ≤ min σ ε := hσ'.2.le
  exact localChordsMinimize_of_setup hH hR hU (hσ'σ.trans (min_le_left _ _) |>.trans_lt hσδ)
    (fun a b ha hb hab => hbd a b (ha.trans_le (hσ'σ.trans (min_le_left _ _)))
      (hb.trans_le (hσ'σ.trans (min_le_left _ _))) hab)
    (fun a ha w hw => hεn a 0 (ha.trans_le (hσ'σ.trans (min_le_right _ _)))
      (by simpa using hε) w hw) le_rfl

end Bnc

end MathlibExt.Analysis.Scattering.BncMetricFlow3D
