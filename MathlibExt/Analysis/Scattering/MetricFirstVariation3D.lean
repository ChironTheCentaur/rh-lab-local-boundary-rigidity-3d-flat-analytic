/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricChordCalibration3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDistanceFlat3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

/-!
# First Variation of the Boundary Distance (AH66H, rung G5b P3)

Pieces of the first-variation hypothesis `HasBoundaryFirstVariation` of
`MetricBoundaryDistance3D` for a general smooth cometric `G = g⁻¹` on the cube `Q_L`.

## Cube convexity
The cube is not strictly convex, and for a general metric a geodesic joining two points of the
closed cube can leave it. The named hypothesis `IsMetricCubeConvex` says it does not: a unit
geodesic segment in the ball whose endpoints lie in the closed cube stays in the closed cube.

* `isMetricCubeConvex_conformal`: TRUE for every conformal metric `e^{2μ} δ` with
  `x_k ∂_k μ(x) ≥ 0` for all `k` (along a geodesic `x_k p_k` is nondecreasing, so `x_k²` first
  decreases then increases). This covers the flat metric (`isMetricCubeConvex_flat`) and the bowl
  `μ = ε ‖x‖²`, `ε ≥ 0` (`isMetricCubeConvex_bowl`).
* It is FALSE for the tilt `μ = ε x₀`, `ε ≠ 0`: there `ṗ₀ = ε e^{-2μ} |p|²` has a fixed sign, and a
  geodesic joining two points of the face `x₀ = -sign(ε) L / 2` leaves the cube.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## The closed cube -/

/-- A point of the coordinate box `|x_i| ≤ L / 2` lies in the closed cube (when the cube is
nonempty). -/
lemma mem_closure_openCube_of_abs_le {L : ℝ} (hne : (openCube d L).Nonempty) {x : Ed d}
    (h : ∀ i, |x i| ≤ L / 2) : x ∈ closure (openCube d L) := by
  obtain ⟨z, hz⟩ := hne
  have hlim : Tendsto (fun s : ℝ => s • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun s : ℝ => s • x := by fun_prop
    have h1 := hc.tendsto 1
    simp only [one_smul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hpos : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hpos, self_mem_nhdsWithin] with s hs hs1
  intro i
  change |(s • x) i| < L / 2
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
  have h4 : 0 < L / 2 := lt_of_le_of_lt (abs_nonneg _) (hz i)
  calc s * |x i| ≤ s * (L / 2) := mul_le_mul_of_nonneg_left (h i) hs.le
    _ < 1 * (L / 2) := mul_lt_mul_of_pos_right hs1 h4
    _ = L / 2 := one_mul _

/-- Coordinate `k` of a curve in `Ed d`, as a derivative. -/
lemma hasDerivAt_coord {γ : ℝ → Ed d} {v : Ed d} {t : ℝ} (h : HasDerivAt γ v t) (k : Fin d) :
    HasDerivAt (fun s => γ s k) (v k) t := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h

/-! ## The named convexity hypothesis -/

section Convex

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Cube convexity** (named hypothesis), two fields.
* `closed`: a unit geodesic segment (`H = 1/2`) in the ball `closedBall 0 R` whose two endpoints
  lie in the closed cube stays in the closed cube.
* `inflow`: if moreover it starts on an open face with strictly inward velocity, its interior
  lies in the open cube. -/
structure IsMetricCubeConvex (L : ℝ) : Prop where
  closed : ∀ y θ : Ed d, metricHam G (y, θ) = 1 / 2 → ∀ T : ℝ, 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t (y, θ)).1‖ ≤ R) →
    y ∈ closure (openCube d L) → (metricFlow hG hR T (y, θ)).1 ∈ closure (openCube d L) →
    ∀ t ∈ Icc 0 T, (metricFlow hG hR t (y, θ)).1 ∈ closure (openCube d L)
  inflow : ∀ q ∈ inflowSetH (metricHam G) L (1 / 2) (1 / 2), ∀ T : ℝ,
    (∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t q).1‖ ≤ R) →
    (metricFlow hG hR T q).1 ∈ closure (openCube d L) →
    ∀ t ∈ Ioo 0 T, (metricFlow hG hR t q).1 ∈ openCube d L

end Convex

/-! ## Reversing a chord (P3b) -/

section Reverse

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Time reversal of a trajectory**: the flow from the flipped endpoint `σ (φ_τ q)` runs the
trajectory of `q` backwards, `φ_t (σ φ_τ q) = σ (φ_{τ - t} q)`. -/
lemma metricFlow_reverse (τ t : ℝ) (q : Phase d) :
    metricFlow hG hR t (velFlip (metricFlow hG hR τ q)) =
      velFlip (metricFlow hG hR (τ - t) q) := by
  have h := hamFlow_flip (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
    (metricHam_velFlip G) t (velFlip (metricFlow hG hR τ q))
  have hvv : ∀ q' : Phase d, velFlip (velFlip q') = q' := fun q' => by simp [velFlip]
  change metricFlow hG hR t _ = velFlip (metricFlow hG hR (-t) _) at h
  rw [h, hvv, ← metricFlow_add, show -t + τ = τ - t by ring]

/-- A covector on the unit shell has `G`-length `1`. -/
lemma metricNorm_eq_one {p θ : Ed d} (hθ : metricHam G (p, θ) = 1 / 2) : metricNorm G p θ = 1 := by
  unfold metricHam at hθ
  rw [metricNorm, show ⟪θ, G p θ⟫ = 1 by simp only at hθ; linarith, Real.sqrt_one]

/-- A covector on the unit shell is its own direction. -/
lemma metricDir_eq_self {p θ : Ed d} (hθ : metricHam G (p, θ) = 1 / 2) : metricDir G p θ = θ := by
  rw [metricDir, metricNorm_eq_one hθ, inv_one, one_smul]

/-- **Polar coordinates of the reversed chord.** For `T > 0` and a unit datum `q`, let
`(y, η) = φ_T q` and `ζ = T • (-η)`. Then `N_y(ζ) = T`, its direction is `-η`, `exp_y ζ = q.1`, and
the geodesic from `y` arrives at `q.1` with covector `-q.2`. -/
theorem metricExp_reverse {q : Phase d} (hq : metricHam G q = 1 / 2) {T : ℝ} (hT : 0 < T) :
    let y := (metricFlow hG hR T q).1
    let ζ := T • (-(metricFlow hG hR T q).2)
    metricNorm G y ζ = T ∧ metricDir G y ζ = -(metricFlow hG hR T q).2 ∧
      metricExp hG hR y ζ = q.1 ∧
      (metricFlow hG hR (metricNorm G y ζ) (y, metricDir G y ζ)).2 = -q.2 := by
  intro y ζ
  have hE : metricHam G (y, -(metricFlow hG hR T q).2) = 1 / 2 := by
    have := metricFlow_ham hG hR q T
    rw [hq] at this
    rw [← this, show (y, -(metricFlow hG hR T q).2) = velFlip (metricFlow hG hR T q) from rfl,
      metricHam_velFlip]
  have hN : metricNorm G y ζ = T := by
    rw [metricNorm_smul _ _ hT.le, metricNorm_eq_one hE, mul_one]
  have hD : metricDir G y ζ = -(metricFlow hG hR T q).2 := by
    rw [metricDir_smul hG _ _ hT, metricDir_eq_self hE]
  have hrev := metricFlow_reverse hG hR T T q
  rw [sub_self, metricFlow_zero] at hrev
  have hpair : (y, metricDir G y ζ) = velFlip (metricFlow hG hR T q) := by
    rw [hD]; rfl
  refine ⟨hN, hD, ?_, ?_⟩
  · rw [metricExp, hN, hpair, hrev]; rfl
  · rw [hN, hpair, hrev]; rfl

end Reverse

/-! ## The polar radius from a point (P3a, from `MetricChordCalibration3D`) -/

section Polar

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma metricPolarCalib_metricExp {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {y : Ed d}
    (hy : y ∈ U) {ζ : Ed d} (hζ : ζ ∈ metricPolarDomain hG hR y U) :
    metricPolarCalib hG hR U y (metricExp hG hR y ζ) = metricNorm G y ζ := by
  rw [metricPolarCalib, (hU.bijOn y hy).injOn.leftInvOn_invFunOn hζ]

/-- **Gradient of the polar radius (P3a)**, as a `HasFDerivAt`: at `x' = exp_y ζ` the differential
of `r_y` is `⟨ξ_end, ·⟩`. -/
theorem hasFDerivAt_metricPolarCalib {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {y : Ed d}
    (hy : y ∈ U) {ζ : Ed d} (hζ : ζ ∈ metricPolarDomain hG hR y U) :
    HasFDerivAt (metricPolarCalib hG hR U y) (innerSL ℝ (metricEndCovector hG hR y ζ))
      (metricExp hG hR y ζ) := by
  obtain ⟨hcd, hfd⟩ := metricPolarCalib_hasFDeriv hG hR hU hy hζ
  have h := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  convert h using 1
  ext w
  rw [hfd w]
  rfl

end Polar

/-! ## The upper bound `d ≤ r_y` (P3c, upper half) -/

section Upper

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The **reversed geodesic curve** `s ↦ x(T (1 - s))` of a unit datum, from its time-`T`
position back to its start, has `g`-length `T` (if `g G = id` and it stays in the ball). -/
lemma riemCurveLen_reverse_geodesic {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {q : Phase d} (hq : metricHam G q = 1 / 2)
    {T : ℝ} (hT : 0 ≤ T) (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t q).1‖ ≤ R) :
    riemCurveLen g (fun s => (metricFlow hG hR (T * (1 - s)) q).1) 0 1 = T := by
  have hband : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      riemSpeed g ((metricFlow hG hR (T * (1 - s)) q).1)
        (deriv (fun s => (metricFlow hG hR (T * (1 - s)) q).1) s) = T := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hts : T * (1 - s) ∈ Icc 0 T :=
      ⟨mul_nonneg hT (by linarith [hs.2]), by nlinarith [hs.1]⟩
    have hlin : HasDerivAt (fun s : ℝ => T * (1 - s)) (-T) s := by
      have := ((hasDerivAt_id s).const_sub 1).const_mul T
      simpa using this
    have hdv := (metricFlow_velocity hG hR hband (hball _ hts)).scomp s hlin
    set z := metricFlow hG hR (T * (1 - s)) q
    have hder : deriv (fun s => (metricFlow hG hR (T * (1 - s)) q).1) s = (-T) • G z.1 z.2 :=
      hdv.deriv
    have hunit := metricFlow_unitSpeed hG hR hq (T * (1 - s))
    rw [riemSpeed, hder]
    change Real.sqrt (dotProduct ((-T) • (G z.1 z.2)).ofLp
      ((g z.1).mulVec ((-T) • G z.1 z.2).ofLp)) = T
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hg, smul_dotProduct, dotProduct_smul]
    have hdot : dotProduct (G z.1 z.2).ofLp z.2.ofLp = 1 := by
      rw [← hunit, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
      rfl
    rw [hdot, smul_eq_mul, smul_eq_mul, mul_one, neg_mul_neg, ← sq, Real.sqrt_sq hT]
  rw [riemCurveLen, intervalIntegral.integral_congr hpt]
  simp

/-- **Upper bound (P3c).** Under cube convexity, on a simple `U` containing the closed cube, the
distance in the closed cube from `x'` to `y` is at most the polar radius `r_y(x')`. -/
theorem riemDist_le_metricPolarCalib {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {L : ℝ}
    (hQU : closure (openCube d L) ⊆ U) (hconv : IsMetricCubeConvex hG hR L) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closure (openCube d L)) (hy : y ∈ closure (openCube d L)) (hne : x' ≠ y) :
    riemDist (closure (openCube d L)) g x' y ≤ metricPolarCalib hG hR U y x' := by
  obtain ⟨ζ, hζ, rfl⟩ := (hU.bijOn y (hQU hy)).surjOn ⟨hQU hx', hne⟩
  rw [metricPolarCalib_metricExp hG hR hU (hQU hy) hζ]
  set N := metricNorm G y ζ
  set θ := metricDir G y ζ
  have hθ : metricHam G (y, θ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hN := (metricNorm_pos hG (p := y) hζ.1).le
  have hball := metricPolarDomain_ball hG hR hU (hQU hy) hζ
  have hend : (metricFlow hG hR N (y, θ)).1 = metricExp hG hR y ζ := rfl
  have hin := hconv.closed y θ hθ N hN hball hy (by rw [hend]; exact hx')
  set γ : ℝ → Ed d := fun s => (metricFlow hG hR (N * (1 - s)) (y, θ)).1
  have hγ : AdmissibleCurve (closure (openCube d L)) (metricExp hG hR y ζ) y γ := by
    refine ⟨by simp [γ, hend], by simp [γ, metricFlow_zero], fun s hs => ?_, ?_⟩
    · exact hin _ ⟨mul_nonneg hN (by linarith [hs.2]), by nlinarith [hs.1]⟩
    · have hlin : ContDiff ℝ 1 fun s : ℝ => ((y, θ), N * (1 - s)) :=
        contDiff_const.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact (contDiff_metricFlow_fst hG hR 1).comp hlin
  calc riemDist (closure (openCube d L)) g (metricExp hG hR y ζ) y ≤ riemCurveLen g γ 0 1 :=
        riemDist_le_riemCurveLen hγ
    _ = N := riemCurveLen_reverse_geodesic hG hR hg hθ hN hball

/-- **Lower bound (P3c, calibration of P2c).** On a simple `U` containing the closed cube, the
distance in the closed cube from `x' ≠ y` to `y` is at least the polar radius `r_y(x')`. -/
theorem metricPolarCalib_le_riemDist {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {L : ℝ}
    (hQU : closure (openCube d L) ⊆ U) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closure (openCube d L)) (hy : y ∈ closure (openCube d L)) (hne : x' ≠ y) :
    metricPolarCalib hG hR U y x' ≤ riemDist (closure (openCube d L)) g x' y := by
  have hconv := (convex_openCube (d := d) L).closure
  have hseg : AdmissibleCurve (closure (openCube d L)) x' y (fun t => x' + t • (y - x')) := by
    refine ⟨by simp, by simp, fun t ht => ?_, by fun_prop⟩
    have := hconv hx' hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    dsimp only
    rw [smul_sub, sub_smul, one_smul]; abel
  refine le_csInf ⟨riemCurveLen g (fun t => x' + t • (y - x')) 0 1,
    ⟨fun t => x' + t • (y - x'), hseg, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact metricPolarCalib_le_riemCurveLen hG hR
    (MetricBoundaryDetermination3D.continuous_of_cometric hG hg) hg hU hQU (hQU hy) hne hγ

/-- **`d = r_y` on the closed cube (P3c).** -/
theorem riemDist_eq_metricPolarCalib {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {L : ℝ}
    (hQU : closure (openCube d L) ⊆ U) (hconv : IsMetricCubeConvex hG hR L) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closure (openCube d L)) (hy : y ∈ closure (openCube d L)) (hne : x' ≠ y) :
    riemDist (closure (openCube d L)) g x' y = metricPolarCalib hG hR U y x' :=
  le_antisymm (riemDist_le_metricPolarCalib hG hR hU hQU hconv hg hx' hy hne)
    (metricPolarCalib_le_riemDist hG hR hU hQU hg hx' hy hne)

/-- Face partials of `x' ↦ d(x', y)` at `x ∈ openFace L i s` equal those of `r_y`, when `r_y` is
differentiable at `x`. -/
lemma hasFacePartials_of_hasFDerivAt {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {L : ℝ}
    (hL : 0 < L) (hQU : closure (openCube d L) ⊆ U) (hconv : IsMetricCubeConvex hG hR L)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x y : Ed d}
    {i : Fin d} {s : Bool} (hx : x ∈ openFace L i s) (hy : y ∈ closure (openCube d L))
    (hne : x ≠ y) {η : Ed d}
    (hd : HasFDerivAt (metricPolarCalib hG hR U y) (innerSL ℝ η) x) :
    HasFacePartials g L i x y η := by
  intro j hj
  set e : Ed d := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun h : ℝ => x + h • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hcomp := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hval : innerSL ℝ η e = η j := by simp [e, EuclideanSpace.inner_single_right]
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hface := eventually_mem_openFace hx hj
  have hcont : Tendsto (fun h : ℝ => x + h • e) (𝓝 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto
  have hne' : ∀ᶠ h in 𝓝 (0 : ℝ), x + h • e ≠ y := hcont.eventually (isOpen_ne.mem_nhds hne)
  filter_upwards [hface, hne'] with h hh hh'
  exact riemDist_eq_metricPolarCalib hG hR hU hQU hconv hg
    (frontier_subset_closure (openFace_subset_frontier hL i s hh)) hy hh'

end Upper

/-! ## `exit_partials` (P3d) -/

section Exit

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The reversed chord is a polar ray from the exit point.** For a unit inflow datum `q` with
travel time `τ` and exit `(y, η) = φ_τ q`, the covector `ζ = τ (-η)` at `y` is in the polar domain
of `exp_y` in `U`, `exp_y ζ = q.1`, and the geodesic arrives at `q.1` with covector `-q.2`. -/
theorem exitCovector_mem_polarDomain {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {U : Set (Ed d)}
    (hQU : closure (openCube d L) ⊆ U) {q : Phase d} (hq : q ∈ unitInflow (G := G) L) :
    let τ := metricTravelTime hG hR L q
    let ζ := τ • (-(metricFlow hG hR τ q).2)
    ζ ∈ metricPolarDomain hG hR (metricExitPoint hG hR L q) U ∧
      metricExp hG hR (metricExitPoint hG hR L q) ζ = q.1 ∧
      metricEndCovector hG hR (metricExitPoint hG hR L q) ζ = -q.2 := by
  intro τ ζ
  have hτ : 0 < τ := travelTimeH_pos (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R) hL hRL (by norm_num) (by norm_num) hNT hq
  have hq' : metricHam G q = 1 / 2 := le_antisymm hq.2.2 hq.2.1
  obtain ⟨hN, hD, hexp, hend⟩ := metricExp_reverse hG hR hq' hτ
  refine ⟨⟨fun h0 => ?_, fun s hs => ?_⟩, hexp, hend⟩
  · have : metricNorm G (metricExitPoint hG hR L q) ζ = 0 := by
      rw [h0, metricNorm_zero]
    change metricNorm G (metricFlow hG hR τ q).1 ζ = τ at hN
    change metricNorm G (metricFlow hG hR τ q).1 ζ = 0 at this
    linarith
  · change metricExp hG hR (metricFlow hG hR τ q).1 (s • ζ) ∈ U
    rw [metricExp_smul hG hR _ _ hs.1, hN, hD]
    have hrev := metricFlow_reverse hG hR τ (s * τ) q
    change metricFlow hG hR (s * τ) (velFlip (metricFlow hG hR τ q)) = _ at hrev
    rw [show ((metricFlow hG hR τ q).1, -(metricFlow hG hR τ q).2) =
      velFlip (metricFlow hG hR τ q) from rfl, hrev]
    have hmem := metricChord_mem_closure hG hR hL hNT hq (s := 1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [metricChord, show τ * (1 - s) = τ - s * τ by ring] at hmem
    exact hQU hmem

/-- **`exit_partials` (P3d).** On a simple `U ⊇` closed cube, under cube convexity, the face
partial derivatives of `x' ↦ d_g(x', exit q)` at the start of a unit inflow datum `q` are
`-q.2`. -/
theorem exit_partials_of_simple {L : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) (hQU : closure (openCube d L) ⊆ U)
    (hconv : IsMetricCubeConvex hG hR L) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) :
    ∀ q ∈ unitInflow (G := G) L, ∀ i s, q.1 ∈ openFace L i s →
      HasFacePartials g L i q.1 (metricExitPoint hG hR L q) (-q.2) := by
  intro q hq i s hface
  obtain ⟨hζ, hexp, hend⟩ := exitCovector_mem_polarDomain hG hR hL hRL hNT hQU hq
  set y := metricExitPoint hG hR L q
  have hy : y ∈ closure (openCube d L) :=
    frontier_subset_closure (metricExitPoint_mem_frontier hG hR hL hNT hq)
  have hgrad := hasFDerivAt_metricPolarCalib hG hR hU (hQU hy) hζ
  rw [hexp, hend] at hgrad
  have hne : q.1 ≠ y := by
    have := ((hU.bijOn y (hQU hy)).mapsTo hζ).2
    rwa [hexp] at this
  exact hasFacePartials_of_hasFDerivAt hG hR hU hL hQU hconv hg hface hy hne hgrad

/-- A trajectory that is in the open cube on `(0, T)` and outside it at `T > 0` has travel time
`T`. -/
lemma metricTravelTime_eq_of_inside {L : ℝ} {q : Phase d} {T : ℝ} (hT : 0 < T)
    (hin : ∀ t ∈ Ioo 0 T, (metricFlow hG hR t q).1 ∈ openCube d L)
    (hout : (metricFlow hG hR T q).1 ∉ openCube d L) : metricTravelTime hG hR L q = T := by
  change sInf {t | 0 < t ∧ (metricFlow hG hR t q).1 ∉ openCube d L} = T
  refine le_antisymm (csInf_le ⟨0, fun _ hu => hu.1.le⟩ ⟨hT, hout⟩) ?_
  refine le_csInf ⟨T, hT, hout⟩ fun t ht => ?_
  by_contra hlt
  push Not at hlt
  exact ht.2 (hin t ⟨ht.1, hlt⟩)

/-- **`partials_exit` (P3e).** On a simple `U ⊇` closed cube, under cube convexity: if
`x' ↦ d_g(x', y)` has face partials `ω` at a face point `x` (`y ∈ ∂Q`, `y ≠ x`), then
`ω_j = -η_j` for a unit covector `η` at `x` that is either inflow with exit point `y`, or tangent
to the face. -/
theorem partials_exit_of_simple {L : ℝ} (hL : 0 < L) {U : Set (Ed d)}
    (hU : IsMetricSimpleOn hG hR U) (hQU : closure (openCube d L) ⊆ U)
    (hconv : IsMetricCubeConvex hG hR L) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) :
    ∀ i s x, x ∈ openFace L i s → ∀ y ∈ frontier (openCube d L), y ≠ x →
      ∀ ω : Ed d, HasFacePartials g L i x y ω →
      ∃ η : Ed d, metricHam G (x, η) = 1 / 2 ∧ (∀ j, j ≠ i → ω j = -η j) ∧
        (((x, η) ∈ unitInflow (G := G) L ∧ metricExitPoint hG hR L (x, η) = y) ∨
          (G x η) i = 0) := by
  intro i s x hx y hyf hyx ω hω
  have hxc : x ∈ closure (openCube d L) :=
    frontier_subset_closure (openFace_subset_frontier hL i s hx)
  have hyc : y ∈ closure (openCube d L) := frontier_subset_closure hyf
  obtain ⟨ζ, hζ, hxζ⟩ := (hU.bijOn y (hQU hyc)).surjOn ⟨hQU hxc, hyx.symm⟩
  set N := metricNorm G y ζ
  set θ := metricDir G y ζ
  set ξe := metricEndCovector hG hR y ζ
  have hNpos : 0 < N := metricNorm_pos hG hζ.1
  have hθ : metricHam G (y, θ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hball := metricPolarDomain_ball hG hR hU (hQU hyc) hζ
  have hgrad := hasFDerivAt_metricPolarCalib hG hR hU (hQU hyc) hζ
  rw [hxζ] at hgrad
  have hpart := hasFacePartials_of_hasFDerivAt hG hR hU hL hQU hconv hg hx hyc hyx.symm hgrad
  have hE : metricHam G (x, ξe) = 1 / 2 := by
    have := metricHam_endCovector hG hR (p := y) hζ.1; rwa [hxζ] at this
  -- the reversed trajectory from `(x, -ξ_end)` runs back to `y`
  have hφN : metricFlow hG hR N (y, θ) = (x, ξe) := by
    ext1
    · exact hxζ
    · rfl
  have hrev : ∀ t, metricFlow hG hR t (x, -ξe) = velFlip (metricFlow hG hR (N - t) (y, θ)) := by
    intro t
    have h := metricFlow_reverse hG hR N t (y, θ)
    rwa [hφN] at h
  refine ⟨-ξe, by rw [show (x, -ξe) = velFlip (x, ξe) from rfl, metricHam_velFlip, hE],
    fun j hj => ?_, ?_⟩
  · have h1 := hω j hj
    have h2 := hpart j hj
    rw [h1.unique h2]
    simp [ξe]
  -- positions along the reversed trajectory
  have hpos : ∀ t, (metricFlow hG hR t (x, -ξe)).1 = (metricFlow hG hR (N - t) (y, θ)).1 :=
    fun t => by rw [hrev]; rfl
  have hballx : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (x, -ξe)).1‖ ≤ R := fun t ht => by
    rw [hpos]; exact hball _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcl : ∀ t ∈ Icc 0 N, (metricFlow hG hR t (x, -ξe)).1 ∈ closure (openCube d L) := by
    intro t ht
    rw [hpos]
    exact hconv.closed y θ hθ N hNpos.le hball hyc (by rw [hφN]; exact hxc) _
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hendy : (metricFlow hG hR N (x, -ξe)).1 = y := by
    rw [hpos, sub_self, metricFlow_zero]
  have hmg : momGrad (metricHam G) (x, -ξe) = G x (-ξe) := momGrad_metricHam hG _
  have hE' : metricHam G (x, -ξe) = 1 / 2 := by
    rw [show (x, -ξe) = velFlip (x, ξe) from rfl, metricHam_velFlip, hE]
  rcases lt_trichotomy (faceSign s * (G x (-ξe)) i) 0 with hin | h0 | hout
  · -- inflow: the exit point is `y`
    left
    have hqin : (x, -ξe) ∈ unitInflow (G := G) L :=
      ⟨⟨i, s, hx, by rw [hmg]; exact hin⟩, hE'.symm.le, hE'.le⟩
    have hopen := hconv.inflow (x, -ξe) hqin N hballx (by rw [hendy]; exact hyc)
    have hyout : y ∉ openCube d L := fun h =>
      (disjoint_left.1 (disjoint_interior_frontier (s := openCube d L)))
        ((isOpen_openCube L).interior_eq.symm ▸ h) hyf
    have hτ := metricTravelTime_eq_of_inside hG hR hNpos hopen (by rw [hendy]; exact hyout)
    refine ⟨hqin, ?_⟩
    rw [metricExitPoint, hτ, hendy]
  · -- tangent
    right
    have hfs : faceSign s ≠ 0 := by unfold faceSign; split_ifs <;> norm_num
    exact (mul_eq_zero.1 h0).resolve_left hfs
  · -- outward: the trajectory leaves the closed cube at once, impossible
    exfalso
    have hband : metricHam G (x, -ξe) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hE']; norm_num
    have hv := hasDerivAt_coord (metricFlow_velocity hG hR hband (t := 0)
      (hballx 0 ⟨le_rfl, hNpos.le⟩)) i
    rw [metricFlow_zero] at hv
    have hu := hv.const_mul (faceSign s)
    have hsl := hu.tendsto_slope.mono_left
      (nhdsWithin_mono _ fun u (hu : u ∈ Ioi (0 : ℝ)) => ne_of_gt hu)
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        0 < slope (fun t => faceSign s * (metricFlow hG hR t (x, -ξe)).1 i) 0 u :=
      hsl (Ioi_mem_nhds hout)
    obtain ⟨u, hu1, hu2⟩ := (hev.and (Ioo_mem_nhdsGT hNpos)).exists
    rw [slope_def_field] at hu1
    have hpos' : 0 < u - 0 := by linarith [hu2.1]
    rw [lt_div_iff₀ hpos', zero_mul, metricFlow_zero] at hu1
    have hxi : faceSign s * x i = L / 2 := by
      rw [hx.1]; unfold faceSign; split_ifs <;> ring
    have hcu := closure_openCube_subset L (hcl u ⟨hu2.1.le, hu2.2.le⟩) i
    have : faceSign s * (metricFlow hG hR u (x, -ξe)).1 i ≤ L / 2 := by
      calc faceSign s * (metricFlow hG hR u (x, -ξe)).1 i
          ≤ |faceSign s * (metricFlow hG hR u (x, -ξe)).1 i| := le_abs_self _
        _ = |(metricFlow hG hR u (x, -ξe)).1 i| := by rw [abs_mul, abs_faceSign, one_mul]
        _ ≤ L / 2 := hcu
    simp only at hu1
    linarith

/-- **First variation (P3).** On a simple `U` containing the closed cube, under cube convexity and
unit non-trapping, `HasBoundaryFirstVariation` holds. -/
theorem hasBoundaryFirstVariation_of_simple {L : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (hNT : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2))
    {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) (hQU : closure (openCube d L) ⊆ U)
    (hconv : IsMetricCubeConvex hG hR L) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) : HasBoundaryFirstVariation hG hR g L where
  exit_partials := exit_partials_of_simple hG hR hL hRL hNT hU hQU hconv hg
  partials_exit := partials_exit_of_simple hG hR hL hU hQU hconv hg

end Exit

/-! ## Quasi-convexity from a monotone sign -/

/-- If `f' = c · w` on `[0, T]` with `c > 0` and `w` monotone, then `f ≤ max (f 0) (f T)`. -/
lemma le_max_of_deriv_monotone {f w c : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (c t * w t) t) (hc : ∀ t ∈ Icc 0 T, 0 < c t)
    (hw : MonotoneOn w (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : f t ≤ max (f 0) (f T) := by
  have hfc : ContinuousOn f (Icc 0 T) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  rcases le_or_gt 0 (w t) with h | h
  · -- `w ≥ 0` on `[t, T]`: `f` increases there
    have hmono : MonotoneOn f (Icc t T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t T) (hfc.mono (Icc_subset_Icc ht.1 le_rfl))
        ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf s ⟨ht.1.trans hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2.le⟩
        rw [(hf s hs').deriv]
        exact mul_nonneg (hc s hs').le (h.trans (hw ht hs' hs.1.le))
    exact (hmono ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2).trans (le_max_right _ _)
  · -- `w < 0` on `[0, t]`: `f` decreases there
    have hanti : AntitoneOn f (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hfc.mono (Icc_subset_Icc le_rfl ht.2))
        ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf s ⟨hs.1.le, hs.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [(hf s hs').deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hc s hs').le
          ((hw hs' ht hs.2.le).trans h.le)
    exact (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans (le_max_left _ _)

/-- Strict form: if `f' = c · w` on `[0, T]` with `c > 0`, `w` monotone, both endpoint values at
most `M`, and either `f 0 < M` or `w 0 < 0`, then `f < M` on `(0, T)`. -/
lemma lt_of_deriv_monotone {f w c : ℝ → ℝ} {T M : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (c t * w t) t) (hc : ∀ t ∈ Icc 0 T, 0 < c t)
    (hw : MonotoneOn w (Icc 0 T)) (h0 : f 0 ≤ M) (hT : f T ≤ M) (hstart : f 0 < M ∨ w 0 < 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : f t < M := by
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hfc : ContinuousOn f (Icc 0 T) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  by_contra hge
  push Not at hge
  -- first, `w ≤ 0` at `t`
  have hwt : w t ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hmono : MonotoneOn f (Icc t T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t T) (hfc.mono (Icc_subset_Icc ht'.1 le_rfl))
        ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hf s ⟨ht'.1.trans hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 T := ⟨ht'.1.trans hs.1.le, hs.2.le⟩
        rw [(hf s hs').deriv]
        exact mul_nonneg (hc s hs').le (hpos.le.trans (hw ht' hs' hs.1.le))
    -- `f = M` on `[t, T]`, so `f' = 0` at a point `s ∈ (t, T)`, so `w s = 0 < w t`: impossible
    set s := (t + T) / 2
    have hs : s ∈ Ioo t T := ⟨by simp only [s]; linarith [ht.2], by simp only [s]; linarith [ht.2]⟩
    have hconst : ∀ u ∈ Icc t T, f u = M := fun u hu =>
      le_antisymm ((hmono hu ⟨ht.2.le, le_rfl⟩ hu.2).trans hT)
        (hge.trans (hmono ⟨le_rfl, ht.2.le⟩ hu hu.1))
    have hev : f =ᶠ[𝓝 s] fun _ => M := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using hconst u hu
    have hs' : s ∈ Icc 0 T := ⟨ht'.1.trans hs.1.le, hs.2.le⟩
    have hd0 := (hf s hs').congr_of_eventuallyEq hev.symm
    have hz : c s * w s = 0 := (hasDerivAt_const s M).unique hd0 |>.symm
    have hws : w s = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h (hc s hs').ne'
      · exact h
    have := hw ht' hs' hs.1.le
    linarith
  -- so `f` decreases on `[0, t]`
  have hanti : AntitoneOn f (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hfc.mono (Icc_subset_Icc le_rfl ht'.2))
      ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hf s ⟨hs.1.le, hs.2.le.trans ht'.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht'.2⟩
      rw [(hf s hs').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hc s hs').le ((hw hs' ht' hs.2.le).trans hwt)
  rcases hstart with h | h
  · have := hanti ⟨le_rfl, ht'.1⟩ ⟨ht'.1, le_rfl⟩ ht'.1
    linarith
  · -- `f' 0 < 0`, so `f u < f 0` for some small `u ∈ (0, t)`
    have h0' : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht'.1.trans ht'.2⟩
    have hneg : c 0 * w 0 < 0 := mul_neg_of_pos_of_neg (hc 0 h0') h
    have hsl := (hf 0 h0').tendsto_slope.mono_left
      (nhdsWithin_mono _ fun u (hu : u ∈ Ioi (0 : ℝ)) => ne_of_gt hu)
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), slope f 0 u < 0 := hsl (Iio_mem_nhds hneg)
    obtain ⟨u, hu, hut⟩ := (hev.and (Ioo_mem_nhdsGT ht.1)).exists
    rw [slope_def_field] at hu
    have hpos : 0 < u - 0 := by linarith [hut.1]
    rw [div_lt_iff₀ hpos, zero_mul] at hu
    have := hanti ⟨hut.1.le, hut.2.le⟩ ⟨ht'.1, le_rfl⟩ hut.2.le
    linarith

/-! ## Conformal witness -/

section Conformal

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

include hμ in
/-- Along a unit geodesic of `e^{2μ} δ` in the ball, with `x_k ∂_k μ ≥ 0`: the coordinate square
`x_k²` has derivative `2 e^{-2μ} w` where `w = x_k p_k` is nondecreasing. -/
lemma conformal_coord_sq (hrad : ∀ x : Ed d, ‖x‖ ≤ R → ∀ k, 0 ≤ x k * gradient μ x k)
    {q : Phase d} (hH : metricHam (conformalCometric μ) q = 1 / 2) {T : ℝ}
    (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow (isCometric_conformal hμ) hR t q).1‖ ≤ R) (k : Fin d) :
    (∀ s ∈ Icc 0 T, HasDerivAt (fun s => (metricFlow (isCometric_conformal hμ) hR s q).1 k ^ 2)
      (2 * Real.exp (-2 * μ (metricFlow (isCometric_conformal hμ) hR s q).1) *
        ((metricFlow (isCometric_conformal hμ) hR s q).1 k *
          (metricFlow (isCometric_conformal hμ) hR s q).2 k)) s) ∧
    MonotoneOn (fun s => (metricFlow (isCometric_conformal hμ) hR s q).1 k *
      (metricFlow (isCometric_conformal hμ) hR s q).2 k) (Icc 0 T) := by
  have hband : metricHam (conformalCometric μ) q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hH]; norm_num
  set φ := fun s => metricFlow (isCometric_conformal hμ) hR s q
  have hx : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (φ s).1 k)
      (Real.exp (-2 * μ (φ s).1) * (φ s).2 k) s := fun s hs => by
    have h := hasDerivAt_coord (metricFlow_velocity (isCometric_conformal hμ) hR hband
      (hball s hs)) k
    simpa [conformalCometric] using h
  have hp : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (φ s).2 k)
      (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 * gradient μ (φ s).1 k) s := fun s hs => by
    have h := hasDerivAt_coord (metricFlow_momentum (isCometric_conformal hμ) hR hband
      (hball s hs)) k
    rw [posGrad_conformal hμ] at h
    simpa using h
  set w := fun s => (φ s).1 k * (φ s).2 k
  have hwd : ∀ s ∈ Icc 0 T, HasDerivAt w (Real.exp (-2 * μ (φ s).1) * (φ s).2 k * (φ s).2 k +
      (φ s).1 k * (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 * gradient μ (φ s).1 k)) s :=
    fun s hs => (hx s hs).mul (hp s hs)
  refine ⟨fun s hs => ?_, ?_⟩
  · have := (hx s hs).pow 2
    convert this using 1
    push_cast; ring
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hwd s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hwd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      rw [(hwd s hs').deriv]
      have he := Real.exp_pos (-2 * μ (φ s).1)
      have hr := hrad _ (hball s hs') k
      have h1 : 0 ≤ (φ s).1 k * (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 *
          gradient μ (φ s).1 k) := by
        have := mul_nonneg (mul_nonneg he.le (sq_nonneg ‖(φ s).2‖)) hr
        nlinarith [this]
      nlinarith [mul_nonneg he.le (mul_self_nonneg ((φ s).2 k))]

include hμ in
/-- **Cube convexity for conformal metrics.** If `x_k ∂_k μ(x) ≥ 0` for every `k` and every `x`
in the ball, then the closed cube is convex for the geodesics of `e^{2μ} δ`. -/
theorem isMetricCubeConvex_conformal {L : ℝ}
    (hrad : ∀ x : Ed d, ‖x‖ ≤ R → ∀ k, 0 ≤ x k * gradient μ x k) :
    IsMetricCubeConvex (isCometric_conformal hμ) hR L where
  closed := by
    intro y θ hH T hT hball hy hyT t ht
    have hne : (openCube d L).Nonempty := closure_nonempty_iff.1 ⟨y, hy⟩
    refine mem_closure_openCube_of_abs_le hne fun k => ?_
    obtain ⟨hf, hwm⟩ := conformal_coord_sq hμ hR hrad hH hball k
    have hmax := le_max_of_deriv_monotone hf (fun s _ => by positivity) hwm ht
    have h0 : (metricFlow (isCometric_conformal hμ) hR 0 (y, θ)).1 = y := by
      simp [metricFlow_zero]
    have hy' := closure_openCube_subset L hy k
    have hyT' := closure_openCube_subset L hyT k
    simp only [h0] at hmax
    have hL2 : 0 ≤ L / 2 := (abs_nonneg _).trans hy'
    rw [← sq_le_sq₀ (abs_nonneg _) hL2, sq_abs]
    refine hmax.trans (max_le ?_ ?_)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy' 2
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyT' 2
  inflow := by
    rintro q ⟨⟨i, s, hface, hinw⟩, hE⟩ T hball hyT t ht k
    have hH : metricHam (conformalCometric μ) q = 1 / 2 := le_antisymm hE.2 hE.1
    obtain ⟨hf, hwm⟩ := conformal_coord_sq hμ hR hrad hH hball k
    have hne : (openCube d L).Nonempty := by
      obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨_, hyT⟩; exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hne
    have hL2 : 0 < L / 2 := lt_of_le_of_lt (abs_nonneg _) (hz k)
    have h0 : (metricFlow (isCometric_conformal hμ) hR 0 q).1 = q.1 := by simp [metricFlow_zero]
    have hT' := closure_openCube_subset L hyT k
    have hq1 : |q.1 k| ≤ L / 2 := by
      by_cases hk : k = i
      · subst hk; rw [hface.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_of_pos (by linarith),
          abs_two]
      · exact (hface.2 k hk).le
    have hstart : (metricFlow (isCometric_conformal hμ) hR 0 q).1 k ^ 2 < (L / 2) ^ 2 ∨
        (metricFlow (isCometric_conformal hμ) hR 0 q).1 k *
          (metricFlow (isCometric_conformal hμ) hR 0 q).2 k < 0 := by
      rw [metricFlow_zero]
      by_cases hk : k = i
      · subst hk
        right
        have hmg : momGrad (metricHam (conformalCometric μ)) q k =
            Real.exp (-2 * μ q.1) * q.2 k := by
          rw [momGrad_metricHam (isCometric_conformal hμ)]; simp [conformalCometric]
        rw [hmg] at hinw
        rw [hface.1]
        have hfs : faceSign s * q.2 k < 0 := by
          have he := Real.exp_pos (-2 * μ q.1)
          by_contra hc; push Not at hc; nlinarith [mul_nonneg he.le hc]
        have : faceSign s * L / 2 * q.2 k = (L / 2) * (faceSign s * q.2 k) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg hL2 hfs
      · left
        rw [← sq_abs]
        exact pow_lt_pow_left₀ (hface.2 k hk) (abs_nonneg _) two_ne_zero
    have hlt := lt_of_deriv_monotone hf (fun s _ => by positivity) hwm
      (by rw [h0, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hT' 2) hstart ht
    rw [← sq_abs] at hlt
    exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hL2.le two_ne_zero).1 hlt

/-- **Flat witness.** The flat cometric `G = I` satisfies cube convexity. -/
theorem isMetricCubeConvex_flat {L : ℝ} : IsMetricCubeConvex (isCometric_flat d) hR L := by
  have key : ∀ (G : Ed d → Ed d →L[ℝ] Ed d) (hG : IsCometric G),
      G = conformalCometric (fun _ => (0 : ℝ)) → IsMetricCubeConvex hG hR L := by
    intro G hG h
    subst h
    exact isMetricCubeConvex_conformal (contDiff_const) hR (fun x _ k => by simp)
  exact key _ _ (by funext x; simp [conformalCometric, flatCometric])

include hμ in
/-- **Bowl witness.** For `μ = ε ‖x‖²` (`ε ≥ 0`), which has `K ≤ 0`, the cube is convex. -/
theorem isMetricCubeConvex_bowl {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ}
    (hbowl : μ = fun x => ε * ‖x‖ ^ 2) : IsMetricCubeConvex (isCometric_conformal hμ) hR L := by
  refine isMetricCubeConvex_conformal hμ hR fun x _ k => ?_
  subst hbowl
  have hg : gradient (fun x : Ed d => ε * ‖x‖ ^ 2) x = (2 * ε) • x := by
    have h : HasGradientAt (fun x : Ed d => ε * ‖x‖ ^ 2) ((2 * ε) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ε using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    exact h.gradient
  rw [hg]
  simp only [PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_self_nonneg (x k), hε]

end Conformal

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
