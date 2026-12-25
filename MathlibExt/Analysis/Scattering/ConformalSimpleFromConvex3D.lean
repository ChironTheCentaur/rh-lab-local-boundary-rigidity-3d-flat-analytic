/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalExpDiffeo3D

/-!
# Strictly Convex Boundaries, Non-Trapping Cubes, and Mukhometov without `IsSimpleOn`
(AH66E, rungs E5-E7)

* **E5** `isPolarConvexOn_of_strictlyConvex`: if `U = {ρ < 0}` for a `C²` defining function `ρ`
  whose boundary is **strictly convex for the metric** (`IsStrictlyConvexBoundary`: a unit-speed
  geodesic tangent to `{ρ = 0}` has `(ρ ∘ x)'' > 0` there, the second fundamental form condition),
  then `U` is geodesically convex in the sense of `IsPolarConvexOn`. A geodesic segment in
  `closure U` that touched `∂U` at an interior time would give `ρ ∘ x` an interior maximum `0`
  with `(ρ ∘ x)' = 0` and `(ρ ∘ x)'' > 0`, so `ρ ∘ x > 0` just after: impossible.
* **E6** `isNonTrappingOn_of_isNonTrapping`: non-trapping on a cube `Q_{L''}` (rung R4b) gives
  `IsNonTrappingOn U T` for every `U ⊆ Q_{L''}`.
* **E7** `mukhometov_conformal_rigidity_3D_noConjugatePoints`: Mukhometov's boundary rigidity on
  the 3D cube for two conformal metrics, each with no conjugate points on an open convex set `U`
  with `closure Q_{L'} ⊆ U ⊆ Q_{L''}` whose boundary is strictly convex for that metric, and
  non-trapping on `Q_{L''}`. `IsSimpleOn` is no longer a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

section Convex

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- **Strictly convex boundary** of `{ρ < 0}` for `e^{2μ} I` (hypothesis): along a unit-speed
geodesic through a boundary point `ρ(x) = 0`, tangent there (`Dρ(x) v = 0`), the second
derivative `D²ρ(x)(v, v) + Dρ(x) v̇` of `ρ ∘ x` is positive. -/
def IsStrictlyConvexBoundary (μ : Ed d → ℝ) (R : ℝ) (ρ : Ed d → ℝ) : Prop :=
  ∀ q : Phase d, conformalEnergy μ q = 1 → ‖q.1‖ ≤ R → ρ q.1 = 0 → fderiv ℝ ρ q.1 q.2 = 0 →
    0 < fderiv ℝ (fderiv ℝ ρ) q.1 q.2 q.2 + fderiv ℝ ρ q.1 (conformalSpray μ q).2

/-- **E5: a strictly convex boundary makes `U` geodesically convex.** -/
theorem isPolarConvexOn_of_strictlyConvex {ρ : Ed d → ℝ} (hρ : ContDiff ℝ 2 ρ) {U : Set (Ed d)}
    (hUρ : U = {x | ρ x < 0}) (hUb : U ⊆ closedBall 0 R)
    (hcvx : IsStrictlyConvexBoundary μ R ρ) : IsPolarConvexOn hμ hR U := by
  intro p hp v hv hseg hend s hs
  by_contra hns
  have hρc : Continuous ρ := hρ.continuous
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) (by norm_num)
  have hρ1d : Differentiable ℝ (fderiv ℝ ρ) := hρ1.differentiable (by norm_num)
  have hclρ : closure U ⊆ {x | ρ x ≤ 0} := closure_minimal
    (fun x hx => by rw [hUρ] at hx; exact le_of_lt (show ρ x < 0 from hx))
    (isClosed_le hρc continuous_const)
  have hclB : closure U ⊆ closedBall 0 R := closure_minimal hUb isClosed_closedBall
  set θ := polarDir μ p v
  set N := polarRadius μ p v
  have hN : 0 < N := polarRadius_pos hv
  set x : ℝ → Ed d := fun t => (φ t (p, θ)).1
  set vel : ℝ → Ed d := fun t => (φ t (p, θ)).2
  have hθE : conformalEnergy μ (p, θ) = 1 := conformalEnergy_polarDir hv
  -- the segment, reparametrised by time
  have hxs : ∀ t ∈ Ioc 0 N, x t ∈ closure U := fun t ht => by
    have hs' : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht.1 hN, (div_le_one hN).2 ht.2⟩
    have := hseg _ hs'
    rwa [expPolar_smul_eq hμ hR hs'.1, div_mul_cancel₀ _ hN.ne'] at this
  have hx0 : x 0 = p := by simp [x, conformalGeodesicFlow_zero]
  have hball : ∀ t ∈ Icc 0 N, ‖x t‖ ≤ R := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hx0]; simpa using hUb hp
    · simpa using hclB (hxs t ⟨h, ht.2⟩)
  have hgle : ∀ t ∈ Ioc 0 N, ρ (x t) ≤ 0 := fun t ht => hclρ (hxs t ht)
  set t₀ := s * N
  have ht₀ : x t₀ = expPolar hμ hR p (s • v) := (expPolar_smul_eq hμ hR hs.1).symm
  have hs1 : s < 1 := by
    rcases hs.2.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [h, one_smul]; exact hend) hns
  have ht₀pos : 0 < t₀ := mul_pos hs.1 hN
  have ht₀N : t₀ < N := by
    have := mul_lt_mul_of_pos_right hs1 hN; simpa [t₀] using this
  have hg0 : ρ (x t₀) = 0 := by
    have h1 : ¬ ρ (x t₀) < 0 := fun h => hns (by rw [← ht₀, hUρ]; exact h)
    have h2 := hgle t₀ ⟨ht₀pos, ht₀N.le⟩
    linarith [not_lt.1 h1]
  -- derivatives of `g = ρ ∘ x` and `G₁ = Dρ(x) ẋ`
  have hgeo : ∀ t ∈ Icc 0 N, HasDerivAt x (vel t) t ∧
      HasDerivAt vel ((conformalSpray μ (φ t (p, θ))).2) t := fun t ht => by
    obtain ⟨-, h1, h2, -⟩ := conformalGeodesicFlow_isGeodesic hμ hR hθE (hball t ht)
    exact ⟨h1, h2⟩
  set G₁ : ℝ → ℝ := fun t => fderiv ℝ ρ (x t) (vel t)
  have hg' : ∀ t ∈ Icc 0 N, HasDerivAt (fun t => ρ (x t)) (G₁ t) t := fun t ht =>
    (hρd (x t)).hasFDerivAt.comp_hasDerivAt t (hgeo t ht).1
  have hG₁' : HasDerivAt G₁ (fderiv ℝ (fderiv ℝ ρ) (x t₀) (vel t₀) (vel t₀) +
      fderiv ℝ ρ (x t₀) (conformalSpray μ (φ t₀ (p, θ))).2) t₀ := by
    have ht : t₀ ∈ Icc 0 N := ⟨ht₀pos.le, ht₀N.le⟩
    have hc := (hρ1d (x t₀)).hasFDerivAt.comp_hasDerivAt t₀ (hgeo t₀ ht).1
    exact hc.clm_apply (hgeo t₀ ht).2
  -- `G₁(t₀) = 0`: `t₀` is an interior maximum of `g`
  have hmax : IsLocalMax (fun t => ρ (x t)) t₀ := by
    filter_upwards [Ioo_mem_nhds ht₀pos ht₀N] with t ht
    simp only [hg0]; exact hgle t ⟨ht.1, ht.2.le⟩
  have hG₁0 : G₁ t₀ = 0 := hmax.hasDerivAt_eq_zero (hg' t₀ ⟨ht₀pos.le, ht₀N.le⟩)
  -- strict convexity: `G₁'(t₀) > 0`
  have hpos : 0 < fderiv ℝ (fderiv ℝ ρ) (x t₀) (vel t₀) (vel t₀) +
      fderiv ℝ ρ (x t₀) (conformalSpray μ (φ t₀ (p, θ))).2 := by
    have hE : conformalEnergy μ (φ t₀ (p, θ)) = 1 := by
      rw [conformalGeodesicFlow_energy, hθE]
    exact hcvx (φ t₀ (p, θ)) hE (hball t₀ ⟨ht₀pos.le, ht₀N.le⟩) hg0 hG₁0
  -- so `G₁ > 0` just after `t₀`
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hG₁').eventually (lt_mem_nhds hpos)
  have hright : ∀ᶠ t in 𝓝[>] t₀, 0 < G₁ t := by
    filter_upwards [nhdsWithin_mono _ (fun t (ht : t ∈ Ioi t₀) => ne_of_gt ht) hslope,
      self_mem_nhdsWithin] with t ht htt
    rw [slope_def_field, hG₁0, sub_zero] at ht
    have : 0 < t - t₀ := sub_pos.2 htt
    exact (div_pos_iff_of_pos_right this).1 ht
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set t₁ := min ((t₀ + u) / 2) ((t₀ + N) / 2)
  have ht₁ : t₀ < t₁ := lt_min (by linarith [hu.out]) (by linarith)
  have ht₁u : t₁ < u := (min_le_left _ _).trans_lt (by linarith [hu.out])
  have ht₁N : t₁ < N := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => ρ (x t)) G₁ ht₁
    (fun t ht => (hg' t ⟨ht₀pos.le.trans ht.1, ht.2.trans ht₁N.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => hg' t ⟨(ht₀pos.trans ht.1).le, (ht.2.trans ht₁N).le⟩)
  have hξpos : 0 < G₁ ξ := hsub ⟨hξ.1, hξ.2.trans ht₁u⟩
  rw [hξeq, hg0, sub_zero] at hξpos
  have := hgle t₁ ⟨ht₀pos.trans ht₁, ht₁N.le⟩
  have := (div_pos_iff_of_pos_right (sub_pos.2 ht₁)).1 hξpos
  linarith

/-- **E6: non-trapping on a cube gives non-trapping on any `U` inside it.** -/
theorem isNonTrappingOn_of_isNonTrapping {L T : ℝ} (hNT : IsNonTrapping hμ hR L T)
    {U : Set (Ed d)} (hUL : U ⊆ openCube d L) : IsNonTrappingOn hμ hR U T := by
  intro p hp θ hθ
  obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure (hUL hp)) hθ
  refine ⟨t, ⟨ht.1.lt_of_ne fun h => ?_, ht.2⟩, fun hin => hout (hUL hin)⟩
  rw [← h, conformalGeodesicFlow_zero] at hout
  exact hout (hUL hp)

/-- No conjugate points, a strictly convex boundary and non-trapping on a cube give
`IsSimpleOn` on a convex `U = {ρ < 0}` inside the cube. -/
theorem isSimpleOn_of_strictlyConvex {ρ : Ed d → ℝ} (hρ : ContDiff ℝ 2 ρ) {U : Set (Ed d)}
    (hUρ : U = {x | ρ x < 0}) (hUc : Convex ℝ U) (hUne : U.Nonempty)
    (hUb : U ⊆ closedBall 0 R) (hcvx : IsStrictlyConvexBoundary μ R ρ) {L T : ℝ}
    (hUL : U ⊆ openCube d L) (hNT : IsNonTrapping hμ hR L T)
    (hconj : NoConjugatePointsOn hμ hR U) : IsSimpleOn hμ hR U := by
  have hUo : IsOpen U := by rw [hUρ]; exact isOpen_lt hρ.continuous continuous_const
  exact isSimpleOn_of_noConjugatePoints_of_convex hμ hR hUo hUb hUc hUne hconj
    (isPolarConvexOn_of_strictlyConvex hμ hR hρ hUρ hUb hcvx)
    (isNonTrappingOn_of_isNonTrapping hμ hR hNT hUL)

/-- **Witness:** for the flat metric (`μ = 0`), every Euclidean ball `{‖x‖² - r² < 0}` has a
strictly convex boundary, so `IsStrictlyConvexBoundary` is not vacuous. -/
theorem isStrictlyConvexBoundary_flat_ball (R r : ℝ) :
    IsStrictlyConvexBoundary (fun _ : Ed d => (0 : ℝ)) R (fun x => ‖x‖ ^ 2 - r ^ 2) := by
  intro q hq _ _ _
  have hd1 : fderiv ℝ (fun x : Ed d => ‖x‖ ^ 2 - r ^ 2) = fun x => 2 • innerSL ℝ x := by
    funext x
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const _).fderiv
  have hL : HasFDerivAt (fun y : Ed d => innerSL ℝ y) (innerSL ℝ) q.1 := (innerSL ℝ).hasFDerivAt
  have hd2 := (hL.const_smul (2 : ℕ)).fderiv
  have hfun : (fun x : Ed d => 2 • innerSL ℝ x) = (2 • fun y : Ed d => innerSL ℝ y) := rfl
  have hv : q.2 ≠ 0 := by
    rintro h; simp [conformalEnergy, h] at hq
  have hspray : (conformalSpray (fun _ : Ed d => (0 : ℝ)) q).2 = 0 := by
    simp [conformalSpray, gradient]
  rw [hd1, hfun, hd2, hspray]
  have := norm_pos_iff.2 hv
  simp only [smul_apply]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Pi.smul_apply, map_zero, add_zero,
    nsmul_eq_mul]
  positivity

end Convex

/-! ## E7: Mukhometov's theorem from no conjugate points -/

lemma openCube_three_subset_closedBall {L R : ℝ} (hLR : Real.sqrt 3 * (L / 2) ≤ R) :
    openCube 3 L ⊆ closedBall 0 R := fun x hx => by
  have h := norm_le_of_mem_closure_openCube (d := 3) (by norm_num) (subset_closure hx)
  rw [mem_closedBall, dist_zero_right]
  push_cast at h
  linarith

/-- **Mukhometov's conformal boundary rigidity on the 3D cube from no conjugate points (E7).**
Two smooth conformal metrics `e^{2μ₁} I`, `e^{2μ₂} I` with equal distances between boundary
points of `Q_L` coincide on the closed cube, provided each has no conjugate points on an open
convex set `Uᵢ = {ρᵢ < 0}` with `closure Q_{L'} ⊆ Uᵢ ⊆ Q_{L''}` (`L < L' < L''`) whose boundary
is strictly convex for that metric, and is non-trapping on `Q_{L''}`. -/
theorem mukhometov_conformal_rigidity_3D_noConjugatePoints {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' L'' : ℝ} (hL : 0 < L) (hLL : L < L') (hL'L : L' ≤ L'')
    (hLR : Real.sqrt 3 * (L'' / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L'' T₁) (hNT₂ : IsNonTrapping hμ₂ hR L'' T₂)
    {ρ₁ ρ₂ : Ed 3 → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁) (hρ₂ : ContDiff ℝ 2 ρ₂)
    {U₁ U₂ : Set (Ed 3)} (hUρ₁ : U₁ = {x | ρ₁ x < 0}) (hUρ₂ : U₂ = {x | ρ₂ x < 0})
    (hUc₁ : Convex ℝ U₁) (hUc₂ : Convex ℝ U₂)
    (hK₁ : closure (openCube 3 L') ⊆ U₁) (hK₂ : closure (openCube 3 L') ⊆ U₂)
    (hUL₁ : U₁ ⊆ openCube 3 L'') (hUL₂ : U₂ ⊆ openCube 3 L'')
    (hcvx₁ : IsStrictlyConvexBoundary μ₁ R ρ₁) (hcvx₂ : IsStrictlyConvexBoundary μ₂ R ρ₂)
    (hconj₁ : NoConjugatePointsOn hμ₁ hR U₁) (hconj₂ : NoConjugatePointsOn hμ₂ hR U₂)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∀ x ∈ closure (openCube 3 L), μ₁ x = μ₂ x := by
  have hB := openCube_three_subset_closedBall hLR
  have h0 : (0 : Ed 3) ∈ closure (openCube 3 L') :=
    subset_closure fun i => by simp; linarith
  have hLR' : Real.sqrt 3 * (L' / 2) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) hLR
  exact mukhometov_conformal_rigidity_3D_simpleOn hμ₁ hμ₂ hR hL hLL hLR'
    (isNonTrapping_mono hμ₁ hR hL'L hNT₁) (isNonTrapping_mono hμ₂ hR hL'L hNT₂)
    (isSimpleOn_of_strictlyConvex hμ₁ hR hρ₁ hUρ₁ hUc₁ ⟨0, hK₁ h0⟩ (hUL₁.trans hB) hcvx₁
      hUL₁ hNT₁ hconj₁)
    (isSimpleOn_of_strictlyConvex hμ₂ hR hρ₂ hUρ₂ hUc₂ ⟨0, hK₂ h0⟩ (hUL₂.trans hB) hcvx₂
      hUL₂ hNT₂ hconj₂) hK₁ hK₂ hdist

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
