/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncShortChord3D

/-!
# Chords minimize near a strictly convex boundary point (BR2 J9e)

`chartChordsMinimize_of_strictlyConvex` proves the named hypothesis `ChartChordsMinimize`
(`BncDistanceTransport3D`) from strict convexity of the boundary at `y`, stated on the tangential
block `chartTan` of the boundary normal pull-back. With it, `pb_eq_near_of_analytic_of_riemDist_eq'`
is local boundary rigidity for real-analytic metrics without `ChartChordsMinimize`: the boundary is
assumed strictly convex near `y` for both metrics instead.

Known result (Lassas–Sharafutdinov–Uhlmann 2003; Stefanov–Uhlmann–Vasy 2021 Thm 1.1(i)); a
machine check under the stated hypotheses, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncDistanceTransport3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
  MathlibExt.Analysis.Scattering.BncCoordinates3D
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncChartMetric3D
  MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.Scattering.BncMetricFlow3D

/-- The normal derivative at the boundary only sees `H` near `(a, 0)`. -/
lemma dNor_eq_of_agree {H H' : V2 → ℝ → (V2 →L[ℝ] V2)} {y : V2} {ρ : ℝ}
    (h : ∀ a : V2, ∀ t : ℝ, dist a y < ρ → |t| < ρ → H a t = H' a t) {a : V2}
    (ha : dist a y < ρ) : dNor H a 0 = dNor H' a 0 := by
  simp only [dNor, MathlibExt.Analysis.Calculus.HadamardDivision.normalDeriv]
  rw [(eventuallyEq_unc2 h ha).fderiv_eq]

/-- **J9e.** If the boundary is strictly convex at `y` for `g` (on the tangential block of the
boundary normal pull-back), chords minimize locally near `y`: `ChartChordsMinimize`. -/
theorem chartChordsMinimize_of_strictlyConvex {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G)
    {R : ℝ} (hR : 0 < R) (g : Ed 3 → Ed 3 →L[ℝ] Ed 3) {y : V2}
    (hconv : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hG hR g) y 0 w, w⟫ < 0) :
    ChartChordsMinimize hG hR g y := by
  intro H hH ρ₁ hρ₁ hagree ρ hρ _
  refine eventually_localChordsMinimize hH (fun w hw => ?_) hρ
  rw [dNor_eq_of_agree hagree (by simpa using hρ₁)]
  exact hconv w hw

/-- **Local boundary rigidity for real-analytic metrics, without `ChartChordsMinimize`.** As
`pb_eq_near_of_analytic_of_riemDist_eq`, with the named hypothesis `ChartChordsMinimize` for both
metrics replaced by strict convexity of the boundary near `y` for both metrics (`hconv`, `hconvh`,
stated on the tangential blocks of the boundary normal pull-backs). Known result
(Lassas–Sharafutdinov–Uhlmann 2003), machine-checked here under the stated hypotheses. -/
theorem pb_eq_near_of_analytic_of_riemDist_eq' {G Gh : Ed 3 → Ed 3 →L[ℝ] Ed 3}
    (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ} (hR : 0 < R)
    {g gh : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hg : IsCometric g) (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3))
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ (Ed 3)) {y : V2}
    (hy : ‖emb y 0‖ < R) {M V : Set (Ed 3)} (hV : IsOpen V) (hpV : emb y 0 ∈ V)
    (hMV : M ∩ V = {x | 0 ≤ x 0} ∩ V)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTan hG hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTan hGh hR gh) y 0 w, w⟫ < 0)
    (hHa : AnalyticAt ℝ (unc2 (chartTan hG hR g)) (y, 0))
    (hHha : AnalyticAt ℝ (unc2 (chartTan hGh hR gh)) (y, 0)) :
    ∃ r > 0, ∀ a : V2, ∀ t : ℝ, dist a y < r → |t| < r → ∀ u : Ed 3,
      pb hGh hR gh (emb a t) u u = pb hG hR g (emb a t) u u := by
  obtain ⟨κ, hκ, hcv⟩ := hconv
  exact pb_eq_near_of_analytic_of_riemDist_eq hG hGh hR hg hgh hgG hghGh hy hV hpV hMV hdist
    ⟨κ, hκ, hcv⟩ (chartChordsMinimize_of_strictlyConvex hG hR g (hcv y (by simpa using hκ)))
    (chartChordsMinimize_of_strictlyConvex hGh hR gh hconvh) hHa hHha

end MathlibExt.Analysis.Scattering.BncDistanceTransport3D
