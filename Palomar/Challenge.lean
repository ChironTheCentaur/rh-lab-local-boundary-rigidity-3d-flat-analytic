/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Unconditional 3D Local Boundary Rigidity (Flat Cube & Real-Analytic Strictly Convex Boundary)
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LocalBoundaryRigidity3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev E3 := Ed 3
abbrev V2 := Ed 2
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

def openCube (d : ℕ) (L : ℝ) : Set (Ed d) := {x | ∀ i, |x i| < L / 2}

noncomputable def clmToMat {d : ℕ} (L : Ed d →L[ℝ] Ed d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i

noncomputable def clmMetric {d : ℕ} (g : Ed d → Ed d →L[ℝ] Ed d) : AnisoMatR d :=
  fun x => clmToMat (g x)

noncomputable def flatMetric (d : ℕ) : AnisoMatR d :=
  fun _ => Real.exp (2 * (0 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

noncomputable def pullbackMetric {d : ℕ} (Φ : Ed d → Ed d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x =>
    let J := clmToMat (fderiv ℝ Φ x)
    Jᵀ * g (Φ x) * J

def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

def emb (a : V2) (x : ℝ) : E3 := WithLp.toLp 2 ![x, a 0, a 1]
noncomputable def e0 : E3 := EuclideanSpace.single 0 1
noncomputable def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1
noncomputable def e2 (i : Fin 2) : V2 := EuclideanSpace.single i 1
noncomputable def tanIncl : V2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (ev 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (ev 2)

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫

noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))

noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))

noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d :=
  (momGrad H q, -posGrad H q)

noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩

noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q

noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

noncomputable def gaugeBase (c : ℝ) (x : E3) : E3 := x - (x 0 - c) • e0
noncomputable def bncNorm (G : E3 → E3 →L[ℝ] E3) (z : E3) : ℝ := (Real.sqrt ⟪e0, G z e0⟫)⁻¹
noncomputable def bncDatum (G : E3 → E3 →L[ℝ] E3) (x : E3) : Phase 3 :=
  (gaugeBase 0 x, bncNorm G (gaugeBase 0 x) • e0)
noncomputable def bncMapEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R) (x : E3) : E3 :=
  (hamFlowEps (metricHam G) hR (x 0) (bncDatum G x)).1
noncomputable def pbEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R)
    (g : E3 → E3 →L[ℝ] E3) (x u v : E3) : ℝ :=
  ⟪g (bncMapEps G hR x) (fderiv ℝ (bncMapEps G hR) x u), fderiv ℝ (bncMapEps G hR) x v⟫
noncomputable def chartEntEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R)
    (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) (i j : Fin 2) : ℝ :=
  pbEps G hR g (emb a t) (tanIncl (e2 j)) (tanIncl (e2 i))
noncomputable def chartTanEps (G : E3 → E3 →L[ℝ] E3) {R : ℝ} (hR : 0 < R)
    (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) : V2 →L[ℝ] V2 :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    chartEntEps G hR g a t i j • (EuclideanSpace.proj j).smulRight (e2 i)
def unc2 {W : Type*} (H : V2 → ℝ → W) (p : V2 × ℝ) : W := H p.1 p.2
noncomputable def dNor (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a : V2) (x : ℝ) : V2 →L[ℝ] V2 :=
  fderiv ℝ (unc2 H) (a, x) (0, 1)

def wf (t : ℝ) : ℝ := 2 - t / (1 + t ^ 2)
noncomputable def P0 : E3 →L[ℝ] E3 := (EuclideanSpace.proj (0 : Fin 3)).smulRight e0
noncomputable def mkDiag (c : ℝ) : E3 →L[ℝ] E3 := P0 + c • (ContinuousLinearMap.id ℝ E3 - P0)
noncomputable def wG (x : E3) : E3 →L[ℝ] E3 := mkDiag (wf (x 0))⁻¹
noncomputable def wg (x : E3) : E3 →L[ℝ] E3 := mkDiag (wf (x 0))

/-- **Unconditional Local Boundary Rigidity of the Flat 3D Cube (Burago–Ivanov 2010, Cube Setting):**
for `0 < r < ρ < L / 2` and `6 L ≤ R`, there exists `δ > 0` such that any smooth symmetric metric
`g` on `ℝ³` (with smooth positive-definite cometric inverse `G` and operator `gL`) satisfying
`G = id` outside `closedBall 0 r`, `‖D^k (G - id)‖ ≤ δ` everywhere for all `k ≤ 18`, and equal
`C¹`-curve Riemannian boundary distances `riemDist (closure (openCube 3 L)) g p p'` and
`riemDist (closure (openCube 3 L)) (flatMetric 3) p p'` on `∂Q_L × ∂Q_L` satisfies
`pullbackMetric Φ g = 1` for a smooth diffeomorphism `Φ : ℝ³ ≃ₜ ℝ³` equal to `id` outside
`closedBall 0 r` (zero auxiliary or named geometric hypotheses). -/
theorem local_boundary_rigidity_flat_cube_final {L r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  sorry

/-- **Non-Trivial Shear Witness for Flat-Cube Local Boundary Rigidity:**
for the theorem's own `δ > 0`, there exist smooth `(G, gL, g)` satisfying EVERY hypothesis of
`local_boundary_rigidity_flat_cube_final` with `∃ x, g x ≠ 1` (constructed as a small compactly
supported shear pullback of `δ`), together with the resulting boundary-fixing isometry `Φ`. -/
theorem local_boundary_rigidity_flat_cube_final_nonvacuous {L r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') ∧
      (∃ x, g x ≠ 1) ∧
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  sorry

/-- **Unconditional Local Boundary Rigidity for Real-Analytic 3D Metrics (Lassas–Sharafutdinov–Uhlmann
2003 / Stefanov–Uhlmann–Vasy 2021 Thm 1.1(i)):**
for two smooth inverse metric/cometric pairs `(G, g)` and `(Gh, gh)` on `ℝ³` near a boundary point
`(0, y)` (`‖emb y 0‖ < R`) of a set `M` matching `{x 0 ≥ 0}` in an open neighborhood `V`, if their
local `C¹`-curve boundary distances agree on `∂M` near `(0, y)`, the boundary normal tangential block
`chartTanEps` is strictly convex (`∂₀ H < 0`) near `y` for `g` and at `y` for `gh` (with NO separate
chord-minimizing hypothesis), and both tangential blocks are real-analytic at `(y, 0)`, then the
boundary-normal pullbacks `pbEps` of `g` and `gh` agree on a neighborhood of `(y, 0)`. -/
theorem local_boundary_rigidity_real_analytic_3d {G Gh : E3 → E3 →L[ℝ] E3}
    (hG : IsCometric G) (hGh : IsCometric Gh) {R : ℝ} (hR : 0 < R)
    {g gh : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (hgh : IsCometric gh)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3)
    (hghGh : ∀ x, (gh x).comp (Gh x) = ContinuousLinearMap.id ℝ E3) {y : V2}
    (hy : ‖emb y 0‖ < R) {M V : Set E3} (hV : IsOpen V) (hpV : emb y 0 ∈ V)
    (hMV : M ∩ V = {x | 0 ≤ x 0} ∩ V)
    (hdist : ∃ σ > 0, ∀ a b : V2, dist a y < σ → dist b y < σ →
      riemDist M (clmMetric g) (emb a 0) (emb b 0) = riemDist M (clmMetric gh) (emb a 0) (emb b 0))
    (hconv : ∃ κ > 0, ∀ a : V2, dist a y < κ → ∀ w : V2, w ≠ 0 →
      ⟪dNor (chartTanEps G hR g) a 0 w, w⟫ < 0)
    (hconvh : ∀ w : V2, w ≠ 0 → ⟪dNor (chartTanEps Gh hR gh) y 0 w, w⟫ < 0)
    (hHa : AnalyticAt ℝ (unc2 (chartTanEps G hR g)) (y, 0))
    (hHha : AnalyticAt ℝ (unc2 (chartTanEps Gh hR gh)) (y, 0)) :
    ∃ r > 0, ∀ a : V2, ∀ t : ℝ, dist a y < r → |t| < r → ∀ u : E3,
      pbEps Gh hR gh (emb a t) u u = pbEps G hR g (emb a t) u u := by
  sorry

/-- **Consistency Witness for Real-Analytic Local Boundary Rigidity:**
the concrete real-analytic metric `wg = dx₀² + (2 - x₀ / (1 + x₀²)) (dx₁² + dx₂²)` (cometric `wG`)
on `M = {x 0 ≥ 0}` with `R = 1` and `y = 0` satisfies every hypothesis of
`local_boundary_rigidity_real_analytic_3d` (smoothness, inverse relation, strict boundary convexity
on `dist a 0 < 1/2`, and real-analyticity of the boundary-normal tangential block at `(0, 0)`). -/
theorem local_boundary_rigidity_real_analytic_consistency_witness :
    IsCometric wG ∧ IsCometric wg ∧
      (∀ x, (wg x).comp (wG x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ a : V2, dist a 0 < 1 / 2 → ∀ w : V2, w ≠ 0 →
        ⟪dNor (chartTanEps wG one_pos wg) a 0 w, w⟫ < 0) ∧
      AnalyticAt ℝ (unc2 (chartTanEps wG one_pos wg)) ((0 : V2), (0 : ℝ)) := by
  sorry

end LocalBoundaryRigidity3DChallenge
end
