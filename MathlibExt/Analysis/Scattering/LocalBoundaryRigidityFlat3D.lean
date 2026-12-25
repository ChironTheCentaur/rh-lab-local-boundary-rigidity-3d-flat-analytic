/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VerticalLensFromDistance3D
public import MathlibExt.Analysis.Scattering.GaugeDiffeo3D
public import MathlibExt.Analysis.Scattering.MetricBoundaryDistanceFlat3D
public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

/-!
# Local boundary rigidity of the flat cube: assembly (AH104 / BR1, rung 2d-6)

STATUS: PARTIAL. This file wires the semigeodesic gauge of rungs 2d-4/2d-5 into a global
diffeomorphism and transports boundary distances through it.

## The cut-off gauge
The gauge map `ψ = gaugeMap` of `SemigeodesicGauge3D` is built from the cut-off geodesic flow, so
far from the origin it is the projection `gaugeBase` and `‖Dψ - id‖ = 1` there: the hypothesis of
`gaugeMap_diffeo` cannot hold on all of `ℝ³`. We use instead `Φ = ψ` on the open cube `Q_L` and
`Φ = id` outside. Since `ψ = id` on `Q_L \ K₀` (rung 2d-5) and `K₀ ⊆ Q_L` is closed, `Φ` is smooth,
and `‖DΦ - id‖ ≤ k` everywhere as soon as `‖Dψ - id‖ ≤ k` on `Q_L`.

## Main results
* `contDiff_cutGauge`, `norm_fderiv_cutGauge_sub_id_le`: the general cut-off construction.
* `mem_iff_cutGauge_mem`: an injective map that is the identity off `K ⊆ S` preserves `S`.
* `cubeGauge_eq_self`: `Φ = id` off `K₀`, from equal boundary distances.
* `riemDist_pullback_cubeGauge`: `d_{Φ^* g} = d_g` on `∂Q_L × ∂Q_L`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

open Real Metric Set Filter Function
open scoped _root_.Topology NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)

local notation "E3" => Ed 3

/-! ## The cut-off construction -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- `ψ` on `U`, the identity elsewhere. -/
def cutGauge (U : Set E) (ψ : E → E) (x : E) : E := if x ∈ U then ψ x else x

variable {U K : Set E} {ψ : E → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cutGauge_of_mem {x : E} (hx : x ∈ U) : cutGauge U ψ x = ψ x := by
  simp [cutGauge, hx]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cutGauge_of_not_mem {x : E} (hx : x ∉ U) : cutGauge U ψ x = x := by
  simp [cutGauge, hx]

omit [NormedSpace ℝ E] in
lemma cutGauge_eventuallyEq_of_mem (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    cutGauge U ψ =ᶠ[𝓝 x] ψ :=
  Filter.mem_of_superset (hU.mem_nhds hx) fun _ hy => cutGauge_of_mem hy

omit [NormedSpace ℝ E] in
/-- Off `K`, the cut-off map is the identity near every point, if `ψ = id` on `U \ K`. -/
lemma cutGauge_eventuallyEq_id (hK : IsClosed K) (hψK : ∀ y ∈ U, y ∉ K → ψ y = y) {x : E}
    (hx : x ∉ K) : cutGauge U ψ =ᶠ[𝓝 x] id :=
  Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun y hy => by
    by_cases hyU : y ∈ U
    · rw [Set.mem_ofPred_eq, cutGauge_of_mem hyU, hψK y hyU hy, id]
    · rw [Set.mem_ofPred_eq, cutGauge_of_not_mem hyU, id]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cutGauge_eq_self (hψK : ∀ y ∈ U, y ∉ K → ψ y = y) {x : E} (hx : x ∉ K) :
    cutGauge U ψ x = x := by
  by_cases hxU : x ∈ U
  · rw [cutGauge_of_mem hxU, hψK x hxU hx]
  · exact cutGauge_of_not_mem hxU

/-- **The cut-off map is smooth**: `ψ` is smooth, `ψ = id` on `U \ K`, `K ⊆ U` closed, `U` open. -/
lemma contDiff_cutGauge {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hψK : ∀ y ∈ U, y ∉ K → ψ y = y) : ContDiff ℝ n (cutGauge U ψ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hψ.contDiffAt.congr_of_eventuallyEq (cutGauge_eventuallyEq_of_mem hU hx)
  · exact contDiffAt_id.congr_of_eventuallyEq
      (cutGauge_eventuallyEq_id hK hψK fun h => hx (hKU h))

/-- **`C¹`-closeness of the cut-off map** from `C¹`-closeness of `ψ` on `U` only. -/
lemma norm_fderiv_cutGauge_sub_id_le (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hψK : ∀ y ∈ U, y ∉ K → ψ y = y) {k : ℝ} (hk0 : 0 ≤ k)
    (hD : ∀ x ∈ U, ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ E‖ ≤ k) (x : E) :
    ‖fderiv ℝ (cutGauge U ψ) x - ContinuousLinearMap.id ℝ E‖ ≤ k := by
  by_cases hx : x ∈ U
  · rw [(cutGauge_eventuallyEq_of_mem hU hx).fderiv_eq]; exact hD x hx
  · rw [(cutGauge_eventuallyEq_id hK hψK fun h => hx (hKU h)).fderiv_eq, fderiv_id, sub_self,
      norm_zero]
    exact hk0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An injective map that is the identity off `K ⊆ S` maps `S` onto itself, pointwise:
`x ∈ S ↔ Φ x ∈ S`. -/
lemma mem_iff_of_injective_of_eq_self {Φ : E → E} (hΦ : Injective Φ) {S : Set E} (hKS : K ⊆ S)
    (hid : ∀ x ∉ K, Φ x = x) (x : E) : x ∈ S ↔ Φ x ∈ S := by
  constructor
  · intro hx
    by_contra hΦx
    have hΦxK : Φ x ∉ K := fun h => hΦx (hKS h)
    have : Φ (Φ x) = Φ x := hid _ hΦxK
    rw [hΦ this] at hΦx
    exact hΦx hx
  · intro hΦx
    by_contra hx
    rw [hid x fun h => hx (hKS h)] at hΦx
    exact hx hΦx

end General

/-! ## The cube gauge -/

section Cube

/-- The flat cometric is the height cometric with `m = 0`. -/
lemma heightCometric_zero : heightCometric (fun _ : ℝ => (0 : ℝ)) = flatCometric 3 := by
  funext x; simp [heightCometric, conformalCometric, flatCometric]

lemma contDiff_zero_real : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => (0 : ℝ) := contDiff_const

/-- The flat background facts of rung 2d-5, in the form `verticalLensAgree_of_boundaryDist_eq`
takes them (`g₀ = δ` written as the height cometric with `m = 0`). -/
lemma flat_background_hyps {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L)
    (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R) :
    IsNonTrappingBandMetric (isCometric_height contDiff_zero_real) hR L (1 / 2) (1 / 2) ∧
      MetricChordsMinimize (isCometric_height contDiff_zero_real) hR (flatMetric 3) L ∧
      HasBoundaryFirstVariation (isCometric_height contDiff_zero_real) hR (flatMetric 3) L := by
  have key : ∀ (G' : E3 → E3 →L[ℝ] E3) (hG' : IsCometric G'), G' = flatCometric 3 →
      IsNonTrappingBandMetric hG' hR L (1 / 2) (1 / 2) ∧
        MetricChordsMinimize hG' hR (flatMetric 3) L ∧
        HasBoundaryFirstVariation hG' hR (flatMetric 3) L := by
    rintro G' hG' rfl
    exact boundaryDist_hypotheses_flat hR (by norm_num) hL (by exact_mod_cast hRL)
  exact key _ _ heightCometric_zero

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The flat semigeodesic gauge from the bottom face: `ψ = gaugeMap` with `m = 0`, `c = -L/2`. -/
abbrev flatGauge (L : ℝ) : E3 → E3 := gaugeMap hG hR (fun _ : ℝ => (0 : ℝ)) (-(L / 2))

/-- **The cube gauge** `Φ`: the flat semigeodesic gauge `ψ` on the open cube, the identity
outside. -/
def cubeGauge (L : ℝ) : E3 → E3 := cutGauge (openCube 3 L) (flatGauge hG hR L)

/-- The simplicity-type hypotheses on `g` used by rung 2d-5. They are expected to follow from
`g` being `C²`-close to flat; that is NOT proved here, so they are carried as one named bundle. -/
structure SimpleCubeHyps (g : AnisoMatR 3) (L : ℝ) : Prop where
  nonTrapping : IsNonTrappingBandMetric hG hR L (1 / 2) (1 / 2)
  chords : MetricChordsMinimize hG hR g L
  simple : ∃ U : Set E3, IsMetricSimpleOn hG hR U ∧ closure (openCube 3 L) ⊆ U
  convex : IsMetricCubeConvex hG hR L

/-- **`ψ = id` on the cube off `K₀`**, from equal boundary distances (rung 2d-5 at `m = 0`). -/
theorem flatGauge_eq_self {L : ℝ} (hL : 0 < L) (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R)
    {g : AnisoMatR 3} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hS : SimpleCubeHyps hG hR g L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) g p p' =
        riemDist (closure (openCube 3 L)) (flatMetric 3) p p')
    {K₀ : Set E3} (hK₀ : IsClosed K₀) (hK₀Q : K₀ ⊆ openCube 3 L)
    (hGK : ∀ z ∉ K₀, G z = ContinuousLinearMap.id ℝ E3)
    (hvc : ∀ x : E3, ∀ s₁ s₂ s, s₁ ≤ s → s ≤ s₂ → linePoint (-(L / 2)) x s₁ ∈ K₀ →
      linePoint (-(L / 2)) x s₂ ∈ K₀ → linePoint (-(L / 2)) x s ∈ K₀)
    (y : E3) (hy : y ∈ openCube 3 L) (hyK : y ∉ K₀) : flatGauge hG hR L y = y := by
  obtain ⟨hNT₀, hmin₀, hfv₀⟩ := flat_background_hyps hR hL hRL
  obtain ⟨U, hU, hQU⟩ := hS.simple
  have hRL' : Real.sqrt 3 * L / 2 ≤ R := by
    have : 0 ≤ Real.sqrt 3 * L := by positivity
    linarith
  have hg₀ : ∀ x v, (flatMetric 3 x).mulVec
      (heightCometric (fun _ : ℝ => (0 : ℝ)) x v).ofLp = v.ofLp := by
    intro x v; rw [heightCometric_zero]; exact flatMetric_mulVec x v
  have hGK' : ∀ z ∉ K₀, G z = heightCometric (fun _ : ℝ => (0 : ℝ)) z := by
    intro z hz; rw [hGK z hz, heightCometric_zero]; rfl
  have hGb : ∀ z ∈ frontier (openCube 3 L), G z = heightCometric (fun _ : ℝ => (0 : ℝ)) z := by
    intro z hz
    refine hGK' z fun hzK => ?_
    rw [(isOpen_openCube L).frontier_eq] at hz
    exact hz.2 (hK₀Q hzK)
  refine gaugeMap_eq_self_of_boundaryDist_eq hG hR contDiff_zero_real hL hRL' hg hg₀ hS.nonTrapping
    hNT₀ hS.chords hmin₀ hU hQU hS.convex hfv₀ hGb hdist hK₀ hGK' hvc hyK ?_ ?_
  · exact (hy 0).le
  · exact fun j _ => hy j

/-- **The cube gauge is the identity off `K₀`.** -/
theorem cubeGauge_eq_self {L : ℝ} {K₀ : Set E3}
    (hψ : ∀ y ∈ openCube 3 L, y ∉ K₀ → flatGauge hG hR L y = y) {x : E3} (hx : x ∉ K₀) :
    cubeGauge hG hR L x = x :=
  cutGauge_eq_self hψ hx

lemma contDiff_cubeGauge {L : ℝ} {K₀ : Set E3} (hK₀ : IsClosed K₀) (hK₀Q : K₀ ⊆ openCube 3 L)
    (hψ : ∀ y ∈ openCube 3 L, y ∉ K₀ → flatGauge hG hR L y = y) (n : ℕ) :
    ContDiff ℝ n (cubeGauge hG hR L) :=
  contDiff_cutGauge (contDiff_gaugeMap hG hR contDiff_zero_real _ n) (isOpen_openCube L) hK₀ hK₀Q
    hψ

/-- **The cube gauge is a diffeomorphism** once `‖Dψ - id‖ ≤ k < 1` on the open cube (the `C¹`
part of the smallness estimate, input S1). -/
theorem cubeGauge_diffeo {L : ℝ} {K₀ : Set E3} (hK₀ : IsClosed K₀) (hK₀Q : K₀ ⊆ openCube 3 L)
    (hψ : ∀ y ∈ openCube 3 L, y ∉ K₀ → flatGauge hG hR L y = y) {k : ℝ} (hk0 : 0 ≤ k)
    (hk : k < 1)
    (hD : ∀ x ∈ openCube 3 L,
      ‖fderiv ℝ (flatGauge hG hR L) x - ContinuousLinearMap.id ℝ E3‖ ≤ k) :
    ∃ Φ : E3 ≃ₜ E3, ⇑Φ = cubeGauge hG hR L ∧ ∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3) := by
  have hDΦ := norm_fderiv_cutGauge_sub_id_le (isOpen_openCube L) hK₀ hK₀Q hψ hk0 hD
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_cubeGauge hG hR hK₀ hK₀Q hψ 1) le_rfl hk0 hk hDΦ
  refine ⟨Φ, hΦ, fun n => ?_⟩
  obtain ⟨Ψ, hΨ, hsymm⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_cubeGauge hG hR hK₀ hK₀Q hψ (n + 1)) (by exact_mod_cast Nat.le_add_left 1 n) hk0
    hk hDΦ
  have : Ψ = Φ := Homeomorph.ext fun x => by rw [hΨ, hΦ]
  rw [this] at hsymm
  exact hsymm.of_le (by exact_mod_cast Nat.le_succ n)

/-- **Boundary distances are unchanged by the cube gauge**: `d_{Φ^* g} = d_g` on `∂Q_L × ∂Q_L`,
distances taken in `closure Q_L`. -/
theorem riemDist_pullback_cubeGauge {L : ℝ} {K₀ : Set E3} (hK₀ : IsClosed K₀)
    (hK₀Q : K₀ ⊆ openCube 3 L)
    (hψ : ∀ y ∈ openCube 3 L, y ∉ K₀ → flatGauge hG hR L y = y) (Φ : E3 ≃ₜ E3)
    (hΦ : ⇑Φ = cubeGauge hG hR L) (hΦs : ContDiff ℝ 1 (Φ.symm : E3 → E3)) (g : AnisoMatR 3)
    {p p' : E3} (hp : p ∈ frontier (openCube 3 L)) (hp' : p' ∈ frontier (openCube 3 L)) :
    riemDist (closure (openCube 3 L)) (pullbackMetric Φ g) p p' =
      riemDist (closure (openCube 3 L)) g p p' := by
  have hid : ∀ x ∉ K₀, Φ x = x := fun x hx => by rw [hΦ]; exact cubeGauge_eq_self hG hR hψ hx
  have hnot : ∀ z ∈ frontier (openCube 3 L), z ∉ K₀ := fun z hz hzK => by
    rw [(isOpen_openCube L).frontier_eq] at hz
    exact hz.2 (hK₀Q hzK)
  have hΦ1 : ContDiff ℝ 1 (Φ : E3 → E3) := by
    rw [hΦ]; exact_mod_cast contDiff_cubeGauge hG hR hK₀ hK₀Q hψ 1
  exact boundary_rigidity_isometry_gauge_invariance hΦ1 hΦs (fun x => Φ.symm_apply_apply x)
    (fun y => Φ.apply_symm_apply y)
    (mem_iff_of_injective_of_eq_self Φ.injective (hK₀Q.trans subset_closure) hid)
    (hid p (hnot p hp)) (hid p' (hnot p' hp'))

end Cube

/-! ## Confinement of the gauge geodesics -/

section Confine

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma gaugeTime_zero (c s : ℝ) : gaugeTime (fun _ : ℝ => (0 : ℝ)) c s = s - c := by
  simp [gaugeTime]

lemma gaugeBase_linePoint (c : ℝ) (x : E3) (s : ℝ) :
    gaugeBase c (linePoint c x s) = gaugeBase c x := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [gaugeBase, PiLp.sub_apply, PiLp.smul_apply, e0_apply, hj, ite_false, smul_eq_mul,
      mul_zero, sub_zero]
    exact linePoint_apply_ne c x s hj

/-- The gauge geodesic through `x`, at time `s - c`, is `ψ` of the point of the vertical line at
height `s`. -/
lemma flow_eq_gaugeMap_linePoint (c : ℝ) (x : E3) (s : ℝ) :
    (metricFlow hG hR (s - c) (gaugeDatum (fun _ : ℝ => (0 : ℝ)) c x)).1 =
      gaugeMap hG hR (fun _ : ℝ => (0 : ℝ)) c (linePoint c x s) := by
  simp only [gaugeMap, gaugeTime_zero, linePoint_zero, gaugeDatum, gaugeBase_linePoint]

/-- **The gauge geodesics stay in the ball.** If `‖Dψ - id‖ ≤ k ≤ 1` on the open cube and
`ψ = id` at one point `y₀` of the cube, then for `x` in the cube the geodesic from the foot of `x`
stays in `closedBall 0 R` up to time `τ(x₀)`, when `3√3 L/2 ≤ R`. -/
theorem gauge_confined {L : ℝ} (hL : 0 < L) (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R) {k : ℝ}
    (hk1 : k ≤ 1)
    (hD : ∀ x ∈ openCube 3 L,
      ‖fderiv ℝ (flatGauge hG hR L) x - ContinuousLinearMap.id ℝ E3‖ ≤ k)
    {y₀ : E3} (hy₀ : y₀ ∈ openCube 3 L) (hψy₀ : flatGauge hG hR L y₀ = y₀)
    {x : E3} (hx : x ∈ openCube 3 L) :
    ∀ t ∈ Icc 0 (gaugeTime (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) x)).1‖ ≤ R := by
  intro t ht
  rw [gaugeTime_zero] at ht
  set c := -(L / 2) with hc
  have hxj : ∀ j, j ≠ 0 → |x j| < L / 2 := fun j _ => hx j
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 * L := by positivity
  have hnorm : ∀ z ∈ closure (openCube 3 L), ‖z‖ ≤ Real.sqrt 3 * (L / 2) := fun z hz => by
    have := norm_le_of_mem_closure_openCube (by norm_num : (0 : ℕ) < 3) hz
    exact_mod_cast this
  set s := t + c with hsdef
  have ht' : t = s - c := by rw [hsdef]; ring
  rw [ht', flow_eq_gaugeMap_linePoint]
  have hx0 := abs_lt.1 (hx 0)
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · -- time zero: the foot, on the bottom face
    have hsc : s = c := by rw [hsdef, ← h0]; ring
    rw [hsc]
    have hfoot : linePoint c x c ∈ closure (openCube 3 L) :=
      linePoint_mem_closure hL hc rfl hxj ⟨le_rfl, by rw [hc]; linarith⟩
    have hψ : gaugeMap hG hR (fun _ : ℝ => (0 : ℝ)) c (linePoint c x c) = linePoint c x c := by
      have h := flow_eq_gaugeMap_linePoint hG hR c x c
      rw [sub_self, metricFlow_zero] at h
      rw [← h, gaugeDatum, linePoint_start]
    rw [hψ]
    linarith [hnorm _ hfoot]
  · -- positive time: a point of the open cube, moved by at most `k √3 L`
    have hyQ : linePoint c x s ∈ openCube 3 L :=
      linePoint_mem_openCube hc rfl hxj ⟨by linarith, by linarith [ht.2, hx0.2]⟩
    set y := linePoint c x s with hy
    have hdiff : ∀ z ∈ openCube 3 L, DifferentiableAt ℝ (flatGauge hG hR L - id) z :=
      fun z _ => ((contDiff_gaugeMap hG hR contDiff_zero_real _ 1).differentiable one_ne_zero
        z).sub differentiableAt_id
    have hbound : ∀ z ∈ openCube 3 L, ‖fderiv ℝ (flatGauge hG hR L - id) z‖ ≤ k :=
      fun z hz => by
        rw [fderiv_sub ((contDiff_gaugeMap hG hR contDiff_zero_real _ 1).differentiable
          one_ne_zero z) differentiableAt_id, fderiv_id]
        exact hD z hz
    have hmv := (convex_openCube L).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy₀ hyQ
    simp only [Pi.sub_apply, id] at hmv
    rw [hψy₀, sub_self, sub_zero] at hmv
    have hyy₀ : ‖y - y₀‖ ≤ Real.sqrt 3 * L := by
      have h1 := hnorm y (subset_closure hyQ)
      have h2 := hnorm y₀ (subset_closure hy₀)
      calc ‖y - y₀‖ ≤ ‖y‖ + ‖y₀‖ := norm_sub_le _ _
        _ ≤ Real.sqrt 3 * L := by linarith
    have hk0 : 0 ≤ k := (norm_nonneg _).trans (hD y hyQ)
    have hmv' : ‖flatGauge hG hR L y - y‖ ≤ Real.sqrt 3 * L :=
      hmv.trans ((mul_le_mul hk1 hyy₀ (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    have hy1 := hnorm y (subset_closure hyQ)
    calc ‖gaugeMap hG hR (fun _ : ℝ => (0 : ℝ)) c y‖
        = ‖(flatGauge hG hR L y - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖flatGauge hG hR L y - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ R := by linarith

end Confine

/-! ## The gauged tensor -/

section Tensor

/-- The gauged perturbation `f = Φ^* g - δ`, as the entries of the pulled-back matrix field. -/
def gaugedTensor (Φ : E3 → E3) (g : AnisoMatR 3) (i j : Fin 3) (x : E3) : ℝ :=
  pullbackMetric Φ g x i j - if i = j then 1 else 0

lemma perturbedMetric_gaugedTensor (Φ : E3 → E3) (g : AnisoMatR 3) :
    perturbedMetric (fun _ : E3 => (0 : ℝ)) (gaugedTensor Φ g) = pullbackMetric Φ g := by
  funext x; ext i j
  simp only [perturbedMetric, gaugedTensor, Matrix.of_apply, mul_zero, Real.exp_zero]
  split_ifs <;> ring

lemma gaugedTensor_symm (Φ : E3 → E3) {g : AnisoMatR 3} (hg : ∀ x, (g x).IsSymm) (i j : Fin 3)
    (x : E3) : gaugedTensor Φ g i j x = gaugedTensor Φ g j i x := by
  have h := pullbackMetric_isSymm Φ hg x
  simp only [gaugedTensor]
  rw [← Matrix.IsSymm.apply h i j]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

lemma clmToMat_id : clmToMat (ContinuousLinearMap.id ℝ E3) = 1 := by
  ext i j
  simp [clmToMat, Matrix.one_apply, PiLp.single_apply]

/-- A matrix fixing every vector is the identity. -/
lemma matrix_eq_one_of_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ v : E3, A.mulVec v.ofLp = v.ofLp) : A = 1 := by
  ext i j
  have := congrFun (h (EuclideanSpace.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, PiLp.single_apply, Matrix.one_apply, eq_comm] using
    this

/-- **The gauged tensor vanishes off `K₀`**: there `Φ` is the identity near `x` and `g = δ`. -/
lemma gaugedTensor_eq_zero {Φ : E3 → E3} {g : AnisoMatR 3} {K₀ : Set E3}
    (hg1 : ∀ x ∉ K₀, g x = 1) {x : E3} (hx : x ∉ K₀) (hΦ : Φ =ᶠ[𝓝 x] id) (i j : Fin 3) :
    gaugedTensor Φ g i j x = 0 := by
  have hΦx : Φ x = x := hΦ.eq_of_nhds
  simp only [gaugedTensor, pullbackMetric, hΦ.fderiv_eq, fderiv_id, clmToMat_id, hΦx, hg1 x hx,
    Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
  split_ifs <;> simp

/-- The entries of a pulled-back matrix metric are `g(Φ x)(DΦ eⱼ, DΦ eᵢ)`, written with the
linear map `gL` represented by `g`. -/
lemma pullbackMetric_apply_eq_inner {Φ : E3 → E3} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) (x : E3) (i j : Fin 3) :
    pullbackMetric Φ g x i j =
      inner ℝ (gL (Φ x) (fderiv ℝ Φ x (EuclideanSpace.single j 1)))
        (fderiv ℝ Φ x (EuclideanSpace.single i 1)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply, clmToMat, hlink,
    dotProduct, Matrix.mulVec, star_trivial]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Tensor

/-! ## Smoothness of the gauged tensor -/

section Smooth

lemma contDiff_gaugedTensor {Φ : E3 → E3} {g : AnisoMatR 3} {n : ℕ}
    (hΦ : ContDiff ℝ (n + 1 : ℕ) Φ) (hg : ∀ k l, ContDiff ℝ n (fun x => g x k l)) (i j : Fin 3) :
    ContDiff ℝ n (gaugedTensor Φ g i j) := by
  have h1 : ContDiff ℝ n (fderiv ℝ Φ) := hΦ.fderiv_right (by push_cast; exact le_rfl)
  have hJ : ∀ a b : Fin 3, ContDiff ℝ n (fun x => clmToMat (fderiv ℝ Φ x) a b) := fun a b =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp (h1.clm_apply contDiff_const)
  have hgΦ : ∀ k l, ContDiff ℝ n (fun x => g (Φ x) k l) := fun k l =>
    (hg k l).comp (hΦ.of_le (by exact_mod_cast Nat.le_succ n))
  unfold gaugedTensor pullbackMetric
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiff.sub ?_ contDiff_const
  exact ContDiff.sum fun l _ =>
    (ContDiff.sum fun k _ => (hJ k i).mul (hgΦ k l)).mul (hJ l j)

end Smooth

/-! ## The gauged tensor of the cube gauge -/

section CubeTensor

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- On the open cube, the gauged tensor of `Φ` is the gauge tensor of rung 2d-4 (indices
swapped). -/
lemma gaugedTensor_cubeGauge_eq {L : ℝ} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) {y : E3} (hy : y ∈ openCube 3 L)
    (i j : Fin 3) :
    gaugedTensor (cubeGauge hG hR L) g i j y =
      gaugeTensor hG hR gL (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) j i y := by
  have hev := cutGauge_eventuallyEq_of_mem (ψ := flatGauge hG hR L) (isOpen_openCube L) hy
  simp only [gaugedTensor, gaugeTensor, gaugePullback, pullbackMetric_apply_eq_inner hlink,
    cubeGauge, hev.fderiv_eq, cutGauge_of_mem hy, mul_zero, Real.exp_zero]
  rw [show (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 by simp [eq_comm]]
  rfl

lemma gaugedTensor_cubeGauge_eventuallyEq {L : ℝ} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) {y : E3} (hy : y ∈ openCube 3 L)
    (i j : Fin 3) :
    gaugedTensor (cubeGauge hG hR L) g i j =ᶠ[𝓝 y]
      gaugeTensor hG hR gL (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) j i :=
  Filter.mem_of_superset ((isOpen_openCube L).mem_nhds hy) fun _ hz =>
    gaugedTensor_cubeGauge_eq hG hR hlink hz i j

end CubeTensor

/-! ## The named inputs -/

section Inputs

open CurvedPestovStability3D (rayTensor)

/-- **Named input (a), the ray-data upper bound** (rung 2d-3, thread "Prove boundary rigidity
ray-data bound"): for `f` supported in `K ⊆ Ω = ball 0 ρ`, with `d_{δ+f} ≤ d_δ` on `∂Q_L × ∂Q_L`,
`I f ≤ C₀ M²` for every `M` bounding `f` and its derivatives of order at most two. Proposed form;
the final signature is to be agreed with that thread. -/
def RayUpperBoundFlatCube (L ρ : ℝ) {R : ℝ} (hR : 0 < R) (K : Set E3) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 16 (f i j)) →
    (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
    (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (perturbedMetric (fun _ : E3 => (0 : ℝ)) f) p p' ≤
        riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
    ∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
        rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x s ≤ C₀ * M ^ 2

/-- **Owed wiring (not an external input), the ray-data lower bound on the cube**: rung 2d-1
(`rayTensor_nonneg_of_riemDist_le`) restated with distances on `∂Q_L` instead of `∂Ω`. Carried
as a hypothesis in this PARTIAL rung; the plan is to prove it by extending each `Ω`-chord to a
straight chord of the cube. -/
def RayLowerBoundFlatCube (L ρ : ℝ) {R : ℝ} (hR : 0 < R) (K : Set E3) : Prop :=
  ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, Continuous (f i j)) →
    (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ i j x, |f i j x| ≤ 1 / 3) →
    (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (flatMetric 3) p p' ≤
        riemDist (closure (openCube 3 L)) (perturbedMetric (fun _ : E3 => (0 : ℝ)) f) p p') →
    ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
      0 ≤ rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x s

/-- **Named input (b), the smallness estimate** (thread "Prove smallness bound for boundary
rigidity", agreed form of `exists_gaugeSmall`): `C^18`-closeness of `G` to the identity, with
`G = id` off `K₀`, makes the flat gauge `C¹`-close to the identity and the gauge tensor small in
`C⁰` and in its sixteenth derivatives, on the open cube. -/
def GaugeSmallnessFlatCube (L : ℝ) {R : ℝ} (hR : 0 < R) (K₀ : Set E3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G)
    (gL : E3 → E3 →L[ℝ] E3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
    (∀ z ∉ K₀, G z = ContinuousLinearMap.id ℝ E3) →
    (∀ k : ℕ, k ≤ 18 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
    (∀ x ∈ openCube 3 L,
      ‖fderiv ℝ (gaugeMap hG hR (fun _ : ℝ => (0 : ℝ)) (-(L / 2))) x -
        ContinuousLinearMap.id ℝ E3‖ ≤ ε) ∧
    (∀ i j, ∀ x ∈ openCube 3 L,
      ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR gL (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) i j) x‖ ≤ ε) ∧
    (∀ i j, ∀ x ∈ openCube 3 L,
      |gaugeTensor hG hR gL (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) i j x| ≤ ε)

end Inputs

/-! ## The assembly -/

section Assembly

open CurvedPestovNoReturn3D (ballDefining contDiff_ballDefining convexFoliation_flat
  ball_eq_ballDefining tilt curvForm_tilt_nonpos)
open CurvedPestovStrictConvex3D (strictlyConvexOver_flat)

lemma closedBall_subset_openCube {r L : ℝ} (hrL : r < L / 2) :
    closedBall (0 : E3) r ⊆ openCube 3 L := fun x hx j => by
  have h1 : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
  rw [mem_closedBall, dist_zero_right] at hx
  rw [Real.norm_eq_abs] at h1
  linarith

lemma linePoint_sub (c : ℝ) (x : E3) (s₁ s₂ : ℝ) :
    linePoint c x s₂ - linePoint c x s₁ = (s₂ - s₁) • e0 := by
  simp only [linePoint]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring

/-- A convex set is convex along the vertical lines. -/
lemma vertical_convex_of_convex {K : Set E3} (hK : Convex ℝ K) (c : ℝ) (x : E3) (s₁ s₂ s : ℝ)
    (h₁ : s₁ ≤ s) (h₂ : s ≤ s₂) (hs₁ : linePoint c x s₁ ∈ K) (hs₂ : linePoint c x s₂ ∈ K) :
    linePoint c x s ∈ K := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with h | h
  · have : s = s₁ := le_antisymm (h ▸ h₂) h₁
    rwa [this]
  · have hpos : 0 < s₂ - s₁ := sub_pos.2 h
    have ht : (s - s₁) / (s₂ - s₁) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 h₁) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hmem := hK.add_smul_sub_mem hs₁ hs₂ ht
    rwa [linePoint_sub, smul_smul, div_mul_cancel₀ _ hpos.ne', ← linePoint_sub,
      add_sub_cancel] at hmem

/-- **Local boundary rigidity of the flat cube** (AH104 / BR1, rung 2d-6, PARTIAL).

Fix `0 < r < ρ < L/2` and `R ≥ 3√3 L/2`. Given the named inputs (a) `RayUpperBoundFlatCube`,
(b) `GaugeSmallnessFlatCube`, and the owed wiring `RayLowerBoundFlatCube`, there is `δ > 0` such
that every smooth metric `g = G⁻¹` that equals the Euclidean metric off `closedBall 0 r`, is
`δ`-close to it in `C^18` (as a cometric), satisfies the simplicity bundle `SimpleCubeHyps`, and
has the same boundary distances as the Euclidean metric on `∂Q_L × ∂Q_L`, is isometric to the
Euclidean metric by a diffeomorphism `Φ` that is the identity off `closedBall 0 r`:
`Φ^* g = δ`. -/
theorem local_boundary_rigidity_flat_cube {L r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρL : ρ < L / 2) (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R)
    (hray : RayUpperBoundFlatCube L ρ hR (closedBall 0 r))
    (hlow : RayLowerBoundFlatCube L ρ hR (closedBall 0 r))
    (hsmall : GaugeSmallnessFlatCube L hR (closedBall 0 r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      SimpleCubeHyps hG hR g L →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hL : 0 < L := by linarith
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hρR : ρ ≤ R := by nlinarith
  set K₀ := closedBall (0 : E3) r with hK₀def
  have hK₀c : IsClosed K₀ := isClosed_closedBall
  have hK₀Q : K₀ ⊆ openCube 3 L := closedBall_subset_openCube (hrρ.trans hρL)
  have hvc : ∀ x : E3, ∀ s₁ s₂ s, s₁ ≤ s → s ≤ s₂ → linePoint (-(L / 2)) x s₁ ∈ K₀ →
      linePoint (-(L / 2)) x s₂ ∈ K₀ → linePoint (-(L / 2)) x s ∈ K₀ :=
    fun x s₁ s₂ s => vertical_convex_of_convex (convex_closedBall 0 r) _ x s₁ s₂ s
  -- the rigidity constant of rung 2d-2, fed by input (a)
  obtain ⟨C₀, hC₀, hupper⟩ := hray
  have h0 : (fun _ : E3 => (0 : ℝ)) = tilt 0 := by funext x; simp [tilt]
  obtain ⟨ε, hε, hrig⟩ := QuadraticRayRigidity3D.exists_gauge_rigidity_of_ray_le
    (μ := fun _ : E3 => (0 : ℝ)) ConformalGeodesicFlow3D.contDiff_zero_fun hR
    (fun i _ x => by simp [CurvedGaugeRigidity3D.pd])
    (by rw [h0]; exact curvForm_tilt_nonpos 0) (contDiff_ballDefining ρ)
    (convexFoliation_flat hR ρ) (ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_flat hR hρR)
    (isCompact_closedBall 0 r) (closedBall_subset_ball hrρ) hC₀
  -- the smallness constant, from input (b)
  set ε₁ := min ε (1 / 3) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁3 : ε₁ ≤ 1 / 3 := min_le_right _ _
  obtain ⟨δ, hδ, hsm⟩ := hsmall ε₁ hε₁0
  refine ⟨δ, hδ, fun G hG gL g hgG hlink hgs hgsm hGK hGδ hS hdist => ?_⟩
  obtain ⟨hS1, hS2, hS3⟩ := hsm G hG gL hgG hGK hGδ
  -- the matrix `g`
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hg1 : ∀ x ∉ K₀, g x = 1 := fun x hx => matrix_eq_one_of_mulVec fun v => by
    have := hg x v
    rwa [hGK x hx, ContinuousLinearMap.id_apply] at this
  -- `ψ = id` off `K₀` and the diffeomorphism
  have hψ := flatGauge_eq_self hG hR hL hRL hg hS hdist hK₀c hK₀Q hGK hvc
  obtain ⟨Φ, hΦ, hΦs⟩ := cubeGauge_diffeo hG hR hK₀c hK₀Q hψ hε₁0.le (by linarith) hS1
  have hΦid : ∀ x ∉ K₀, (Φ : E3 → E3) =ᶠ[𝓝 x] id := fun x hx => by
    rw [hΦ]; exact cutGauge_eventuallyEq_id hK₀c hψ hx
  -- the gauged tensor
  set f := gaugedTensor Φ g with hfdef
  have hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K₀ := fun i j x h => by
    by_contra hx; exact h (gaugedTensor_eq_zero hg1 hx (hΦid x hx) i j)
  have hf0near : ∀ i j x, x ∉ K₀ → f i j =ᶠ[𝓝 x] fun _ => 0 := fun i j x hx =>
    Filter.mem_of_superset (hK₀c.isOpen_compl.mem_nhds hx) fun y hy =>
      gaugedTensor_eq_zero hg1 hy (hΦid y hy) i j
  have hfs : ∀ i j x, f i j x = f j i x := gaugedTensor_symm Φ hgs
  have hfc : ∀ i j, ContDiff ℝ 16 (f i j) := fun i j => by
    have hc := contDiff_gaugedTensor (n := 16) (g := g) (Φ := (Φ : E3 → E3))
      (by rw [hΦ]; exact contDiff_cubeGauge hG hR hK₀c hK₀Q hψ 17)
      (fun k l => hgsm k l 16) i j
    exact_mod_cast hc
  have hfQ : ∀ {y : E3}, y ∈ openCube 3 L → ∀ i j, f i j =ᶠ[𝓝 y]
      gaugeTensor hG hR gL (fun _ : ℝ => (0 : ℝ)) (-(L / 2)) j i := fun hy i j => by
    rw [hfdef, hΦ]; exact gaugedTensor_cubeGauge_eventuallyEq hG hR hlink hy i j
  -- the gauge condition `f(∂₀, ·) = 0`
  set y₀ : E3 := ((r + L / 2) / 2) • e0 with hy₀
  have hy₀n : ‖y₀‖ = (r + L / 2) / 2 := by
    rw [hy₀, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hy₀K : y₀ ∉ K₀ := by
    rw [hK₀def, mem_closedBall, dist_zero_right, hy₀n]; push Not; linarith
  have hy₀Q : y₀ ∈ openCube 3 L := fun j => by
    have h1 : ‖y₀ j‖ ≤ ‖y₀‖ := PiLp.norm_apply_le y₀ j
    rw [Real.norm_eq_abs, hy₀n] at h1
    linarith
  have hGc : ∀ z : E3, z 0 = -(L / 2) →
      G z = Real.exp (-2 * (fun _ : ℝ => (0 : ℝ)) (-(L / 2))) • ContinuousLinearMap.id ℝ E3 := by
    intro z hz
    have hzK : z ∉ K₀ := fun hzK => by
      have := (hK₀Q hzK) 0
      rw [hz, abs_neg, abs_of_pos (by linarith)] at this
      exact lt_irrefl _ this
    rw [hGK z hzK]; simp
  have hf0 : ∀ j x, f 0 j x = 0 := by
    intro j x
    by_cases hx : x ∈ K₀
    · have hxQ := hK₀Q hx
      rw [hfs, (hfQ hxQ j 0).eq_of_nhds]
      exact gaugeTensor_zero_left hG hR hgG continuous_const hGc (by linarith [abs_lt.1 (hxQ 0)])
        (gauge_confined hG hR hL hRL (by linarith) hS1 hy₀Q (hψ y₀ hy₀Q hy₀K) hxQ) j
    · by_contra h; exact hx (hfK 0 j x h)
  -- the global smallness bounds
  have hf16 : ∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε := by
    intro i j x
    by_cases hxQ : x ∈ openCube 3 L
    · rw [((hfQ hxQ i j).iteratedFDeriv ℝ 16).eq_of_nhds]
      exact (hS2 j i x hxQ).trans hε₁ε
    · have hx : x ∉ K₀ := fun h => hxQ (hK₀Q h)
      rw [((hf0near i j x hx).iteratedFDeriv ℝ 16).eq_of_nhds,
        show (fun _ : E3 => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]
      simpa using hε.le
  have hf13 : ∀ i j x, |f i j x| ≤ 1 / 3 := by
    intro i j x
    by_cases hxQ : x ∈ openCube 3 L
    · rw [(hfQ hxQ i j).eq_of_nhds]
      exact (hS3 j i x hxQ).trans hε₁3
    · have hx : x ∉ K₀ := fun h => hxQ (hK₀Q h)
      rw [(hf0near i j x hx).eq_of_nhds]; norm_num
  -- boundary distances of the gauged metric
  have hdΦ : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (perturbedMetric (fun _ : E3 => (0 : ℝ)) f) p p' =
        riemDist (closure (openCube 3 L)) (flatMetric 3) p p' := fun p hp p' hp' => by
    rw [hfdef, perturbedMetric_gaugedTensor,
      riemDist_pullback_cubeGauge hG hR hK₀c hK₀Q hψ Φ hΦ (by exact_mod_cast hΦs 1) g hp hp',
      hdist p hp p' hp']
  -- rung 2d-2
  have hzero := hrig f hfc hfs hfK hf0 hf16
    (fun x hx s hs => hlow f (fun i j => (hfc i j).continuous) hfK hf13
      (fun p hp p' hp' => (hdΦ p hp p' hp').ge) x hx s hs)
    (fun M hM hb x hx s hs => hupper f hfc hfs hfK hf0
      (fun p hp p' hp' => (hdΦ p hp p' hp').le) M hM hb x hx s hs)
  refine ⟨Φ, fun x hx => (hΦid x hx).eq_of_nhds, fun n => ?_, hΦs, fun x => ?_⟩
  · rw [hΦ]; exact contDiff_cubeGauge hG hR hK₀c hK₀Q hψ n
  · ext i j
    have := hzero i j x
    simp only [hfdef, gaugedTensor, sub_eq_zero] at this
    rw [this, Matrix.one_apply]

end Assembly

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D
