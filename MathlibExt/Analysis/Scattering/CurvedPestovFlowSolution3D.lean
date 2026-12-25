/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
public import MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The transport solution `u^f` for the Pestov identity (AH84, rung 4, PARTIAL)

For the conformal metric `g = e^{2μ}δ` on `ℝ³` with its smooth global geodesic flow `φ`
(`conformalGeodesicFlow`, AH66G #1005, cut off outside `closedBall 0 R` and away from the unit
energy shell), and a datum `f` on the velocity phase space, set
`U f (x, v) = ∫₀ᵀ f(φₜ(x, v)) dt` with a FIXED time `T`, and pull it back to the cone coordinates
of the Pestov calculus by `sphereLift (x, ξ) = (x, e^{-μ}ξ)`.

A fixed `T` replaces the exit time `τ`, so no regularity of `τ` (the glancing problem) is needed:
`U f` is `C²` because the flow is (`ContDiff.parametric_intervalIntegral`). The geometry enters
only through two explicit hypotheses, which hold for `f` supported in a non-trapping strictly
convex `Ω` with vanishing X-ray transform (rung 4b, not done here):
* `hexit`: trajectories from `Ω` are past the support of `f` at time `T`;
* `hbdry`: `∫₀ᵀ f(φₜ p) dt = 0` for every `p` over `∂Ω` (inward: `If = 0`; outward: no return).

## Main results
* `fderiv_flowIntegral_cutoffField`: `dU(p)·W(p) = f(φ_T p) − f(p)` for the cut-off field `W`.
* `contDiff_flowIntegral`: `U f` is `Cⁿ` when `f` is.
* `geoX_comp_sphereLift_eq_cutoffField`: the Pestov field `X` on `U ∘ sphereLift` is the
  derivative of `U` along the flow (on `closedBall 0 R` and the energy band `[3/4, 5/4]`).
* `exists_transport_solution`: there is `u ∈ C²`, compactly supported, `u = 0` on `∂Ω × ℝ³`,
  with `X u = −f ∘ sphereLift` on `Ω × ℝ³`: exactly the input of `pestov_integrated_convex`.
* `exists_transport_solution_of_xray`: the same from named geometric hypotheses
  (`NonTrappingOn`, `NoReturn`, `OneSidedAtBoundary`) and the vanishing X-ray transform
  (`XRayVanishes`, the integral over the whole chord through each boundary point), for `f`
  supported over `Ω` (`hexit_of_geometry`, `hbdry_of_geometry`).

## NOT YET DONE (PARTIAL)
* Rung 4b: `NoReturn` and `OneSidedAtBoundary` from strict convexity of `∂Ω` for `g`, and
  `NonTrappingOn` for simple metrics; until then the three are hypotheses. No witness is given
  here that they hold for a non-flat metric.
* `f` is assumed supported over `Ω` (compact support in the interior); data up to `∂Ω` are not
  handled. `ConformalGeodesicFlow3D.lean` is a verbatim copy of #1005 (identical bytes, so the
  merge of both is clean).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D

open Real Metric Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (geoX sprayZ dd ex eξ
  sphereLift geoX_eq_conformalSpray_pushforward)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- The two `conformalSpray`s (rung 1 copy and #1005) agree. -/
lemma conformalSpray_eq (μ : E3 → ℝ) :
    CurvedPestovTensorTomography3D.conformalSpray μ = ConformalGeodesicFlow3D.conformalSpray μ :=
  rfl

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- `U f p = ∫₀ᵀ f(φₜ p) dt`. -/
def flowIntegral (T : ℝ) (f : P3 → ℝ) (p : P3) : ℝ :=
  ∫ t in (0 : ℝ)..T, f (conformalGeodesicFlow hμ hR t p)

lemma contDiff_flowIntegral (n : ℕ) (T : ℝ) {f : P3 → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (flowIntegral hμ hR T f) := by
  have h : ContDiff ℝ n (fun z : P3 × ℝ => f (conformalGeodesicFlow hμ hR z.2 z.1)) :=
    hf.comp (conformalGeodesicFlow_contDiff hμ hR n)
  exact h.parametric_intervalIntegral (a := 0) (b := T)

lemma flowIntegral_flow (T : ℝ) (f : P3 → ℝ) (p : P3) (s : ℝ) :
    flowIntegral hμ hR T f (conformalGeodesicFlow hμ hR s p) =
      ∫ t in s..s + T, f (conformalGeodesicFlow hμ hR t p) := by
  simp only [flowIntegral, ← conformalGeodesicFlow_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => f (conformalGeodesicFlow hμ hR t p)) s]
  simp [add_comm]

/-- **Transport equation for `U f`**: `dU(p)·W(p) = f(φ_T p) − f(p)`. -/
theorem fderiv_flowIntegral_cutoffField (T : ℝ) {f : P3 → ℝ} (hf : ContDiff ℝ 1 f) (p : P3) :
    fderiv ℝ (flowIntegral hμ hR T f) p (cutoffField μ hR p) =
      f (conformalGeodesicFlow hμ hR T p) - f p := by
  set g : ℝ → ℝ := fun t => f (conformalGeodesicFlow hμ hR t p)
  have hg : Continuous g :=
    hf.continuous.comp ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hU : Differentiable ℝ (flowIntegral hμ hR T f) :=
    (contDiff_flowIntegral hμ hR 1 T hf).differentiable one_ne_zero
  have h1 : HasDerivAt (fun s => flowIntegral hμ hR T f (conformalGeodesicFlow hμ hR s p))
      (fderiv ℝ (flowIntegral hμ hR T f) p (cutoffField μ hR p)) 0 := by
    have := (hU (conformalGeodesicFlow hμ hR 0 p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (conformalGeodesicFlow_hasDerivAt hμ hR p 0)
    rw [conformalGeodesicFlow_zero] at this
    exact this
  have h2 : HasDerivAt (fun s => flowIntegral hμ hR T f (conformalGeodesicFlow hμ hR s p))
      (g T - g 0) 0 := by
    have e : (fun s => flowIntegral hμ hR T f (conformalGeodesicFlow hμ hR s p)) =
        fun s => (∫ t in (0 : ℝ)..s + T, g t) - ∫ t in (0 : ℝ)..s, g t := by
      funext s
      rw [flowIntegral_flow, intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    rw [e]
    have hA : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s + T, g t) (g T) 0 := by
      have := (hg.integral_hasStrictDerivAt 0 (0 + T)).hasDerivAt.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const T)
      simpa [Function.comp_def] using this
    exact hA.sub (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
  rw [h1.unique h2]
  simp [g, conformalGeodesicFlow_zero]

lemma energyBump_eq_one_of_mem {E : ℝ} (hE : E ∈ Icc (3 / 4 : ℝ) (5 / 4)) : energyBump E = 1 :=
  energyBump.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]; simp only [energyBump]
    constructor <;> linarith [hE.1, hE.2])

/-- On the energy band `[3/4, 5/4]` and inside `closedBall 0 R` the cut-off field is the spray. -/
lemma cutoffField_eq_spray_of_band {p : P3} (hp : ‖p.1‖ ≤ R)
    (hE : conformalEnergy μ p ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    cutoffField μ hR p = ConformalGeodesicFlow3D.conformalSpray μ p := by
  have hχ : spaceBump hR p.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hp)
  simp [cutoffField, hχ, energyBump_eq_one_of_mem hE]

lemma flowIntegral_eq_zero_of_energy (T : ℝ) {f : P3 → ℝ} {a b : ℝ}
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) {p : P3}
    (hp : conformalEnergy μ p ∉ Icc a b) : flowIntegral hμ hR T f p = 0 := by
  have : ∀ t, f (conformalGeodesicFlow hμ hR t p) = 0 := fun t => by
    by_contra h
    exact hp (by simpa [conformalGeodesicFlow_energy] using hfE _ h)
  simp [flowIntegral, this]

lemma conformalEnergy_sphereLift (q : P3) : conformalEnergy μ (sphereLift μ q) = ‖q.2‖ ^ 2 := by
  simp only [conformalEnergy, sphereLift, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  simp

lemma contDiff_sphereLift {n : ℕ∞} (hμ' : ContDiff ℝ n μ) : ContDiff ℝ n (sphereLift μ) :=
  contDiff_fst.prodMk ((hμ'.comp contDiff_fst).neg.exp.smul contDiff_snd)

lemma geoX_congr {u v : P3 → ℝ} {q : P3} (h : u =ᶠ[𝓝 q] v) : geoX μ u q = geoX μ v q := by
  simp only [geoX, sprayZ, dd, h.fderiv_eq]

/-- The transport solution in cone coordinates: `u(x, ξ) = χ(x) · U f (x, e^{-μ}ξ)`. -/
def transportSolution (T : ℝ) (f : P3 → ℝ) (q : P3) : ℝ :=
  spaceBump hR q.1 * flowIntegral hμ hR T f (sphereLift μ q)

/-- **Existence of the transport solution** (rung 4, geometric hypotheses explicit): for `f ∈ C²`
with energy support in `[a, b] ⊆ [3/4, 5/4]`, `Ω ⊆ closedBall 0 R` open, `hexit` (the flow from `Ω`
has left the support of `f` at time `T`) and `hbdry` (vanishing flow integral over `∂Ω`), the
function `u = transportSolution` is `C²`, compactly supported, vanishes on `∂Ω × ℝ³`, and solves
`X u = −f ∘ sphereLift` on `Ω × ℝ³`. -/
theorem exists_transport_solution {Ω : Set E3} (hΩo : IsOpen Ω) (hΩR : Ω ⊆ closedBall 0 R)
    {f : P3 → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) {T : ℝ}
    (hexit : ∀ p : P3, p.1 ∈ Ω → f (conformalGeodesicFlow hμ hR T p) = 0)
    (hbdry : ∀ p : P3, p.1 ∈ frontier Ω → flowIntegral hμ hR T f p = 0) :
    ContDiff ℝ 2 (transportSolution hμ hR T f) ∧ HasCompactSupport (transportSolution hμ hR T f) ∧
      (∀ x ∈ frontier Ω, ∀ ξ, transportSolution hμ hR T f (x, ξ) = 0) ∧
      ∀ q : P3, q.1 ∈ Ω → geoX μ (transportSolution hμ hR T f) q = -f (sphereLift μ q) := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hU2 : ContDiff ℝ 2 (flowIntegral hμ hR T f) := contDiff_flowIntegral hμ hR 2 T hf
  have hU : Differentiable ℝ (flowIntegral hμ hR T f) := hU2.differentiable (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((spaceBump hR).contDiff (n := 2)).comp contDiff_fst).mul
      (hU2.comp (contDiff_sphereLift hμ2))
  · refine HasCompactSupport.intro ((isCompact_closedBall (0 : E3) (R + 1)).prod
      (isCompact_closedBall (0 : E3) 2)) fun q hq => ?_
    simp only [mem_prod, not_and_or] at hq
    rcases hq with hx | hξ
    · have : spaceBump hR q.1 = 0 := (spaceBump hR).zero_of_le_dist (by
        simp only [mem_closedBall, not_le] at hx
        simpa [spaceBump, dist_comm] using hx.le)
      simp [transportSolution, this]
    · have hE : conformalEnergy μ (sphereLift μ q) ∉ Icc a b := by
        rw [conformalEnergy_sphereLift]
        simp only [mem_closedBall, dist_zero_right, not_le] at hξ
        intro h; nlinarith [h.2, norm_nonneg q.2]
      simp [transportSolution, flowIntegral_eq_zero_of_energy hμ hR T hfE hE]
  · intro x hx ξ
    simp only [transportSolution, mul_eq_zero]
    exact Or.inr (hbdry (x, _) hx)
  · intro q hq
    set p := sphereLift μ q
    have hloc : transportSolution hμ hR T f =ᶠ[𝓝 q]
        fun q' => flowIntegral hμ hR T f (sphereLift μ q') := by
      filter_upwards [(hΩo.preimage continuous_fst).mem_nhds hq] with q' hq'
      have : spaceBump hR q'.1 = 1 :=
        (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hΩR hq')
      simp [transportSolution, this]
    rw [geoX_congr hloc, geoX_eq_conformalSpray_pushforward hμ1 hU, conformalSpray_eq]
    by_cases hE : conformalEnergy μ p ∈ Icc a b
    · have hband : conformalEnergy μ p ∈ Icc (3 / 4 : ℝ) (5 / 4) := ⟨ha.trans hE.1, hE.2.trans hb⟩
      have hpR : ‖p.1‖ ≤ R := by simpa [p, sphereLift] using hΩR hq
      rw [← cutoffField_eq_spray_of_band hR hpR hband,
        fderiv_flowIntegral_cutoffField hμ hR T (hf.of_le (by norm_num)) p, hexit p hq]
      ring
    · have hz : flowIntegral hμ hR T f =ᶠ[𝓝 p] fun _ => 0 := by
        have hopen : IsOpen {p' : P3 | conformalEnergy μ p' ∉ Icc a b} :=
          (isClosed_Icc.preimage (contDiff_conformalEnergy hμ).continuous).isOpen_compl
        filter_upwards [hopen.mem_nhds hE] with p' hp'
        exact flowIntegral_eq_zero_of_energy hμ hR T hfE hp'
      have hf0 : f p = 0 := by by_contra h; exact hE (hfE p h)
      rw [hz.fderiv_eq, hf0]; simp

/-! ### Geometric hypotheses (to be discharged from strict convexity, rung 4b) -/

/-- The unit-energy band on which the cut-off field is the geodesic spray. -/
def band : Set ℝ := Icc (3 / 4) (5 / 4)

/-- **Cone/flow bridge**: on `closedBall 0 R` and the energy band, the Pestov field `X` applied to
`U ∘ sphereLift` is the derivative of `U` along the cut-off field of the #1005 flow. -/
theorem geoX_comp_sphereLift_eq_cutoffField (hμ1 : Differentiable ℝ μ) {U : P3 → ℝ}
    (hU : Differentiable ℝ U) {q : P3} (hq : ‖q.1‖ ≤ R) (hE : ‖q.2‖ ^ 2 ∈ band) :
    geoX μ (fun p => U (sphereLift μ p)) q =
      fderiv ℝ U (sphereLift μ q) (cutoffField μ hR (sphereLift μ q)) := by
  rw [geoX_eq_conformalSpray_pushforward hμ1 hU, conformalSpray_eq,
    cutoffField_eq_spray_of_band hR (by simpa [sphereLift] using hq)
      (by rw [conformalEnergy_sphereLift]; exact hE)]

/-- **Non-trapping on `Ω`**: every trajectory on the energy band starting over `closure Ω` leaves
`closure Ω` by time `T`. -/
def NonTrappingOn (Ω : Set E3) (T : ℝ) : Prop :=
  ∀ p : P3, p.1 ∈ closure Ω → conformalEnergy μ p ∈ band →
    ∃ s ∈ Icc 0 T, (conformalGeodesicFlow hμ hR s p).1 ∉ closure Ω

/-- **No return**: a trajectory on the energy band that starts over `closure Ω` and has left
`closure Ω` never comes back into `Ω`. -/
def NoReturn (Ω : Set E3) : Prop :=
  ∀ p : P3, p.1 ∈ closure Ω → conformalEnergy μ p ∈ band → ∀ s t, 0 ≤ s → s ≤ t →
    (conformalGeodesicFlow hμ hR s p).1 ∉ closure Ω → (conformalGeodesicFlow hμ hR t p).1 ∉ Ω

/-- **One-sidedness at `∂Ω`**: through a boundary point, the trajectory stays out of `Ω` for
`t ∈ [0, T]` (outgoing or glancing) or for `t ∈ [-T, 0]` (incoming). -/
def OneSidedAtBoundary (Ω : Set E3) (T : ℝ) : Prop :=
  ∀ p : P3, p.1 ∈ frontier Ω → conformalEnergy μ p ∈ band →
    (∀ t ∈ Icc 0 T, (conformalGeodesicFlow hμ hR t p).1 ∉ Ω) ∨
      (∀ t ∈ Icc (-T) 0, (conformalGeodesicFlow hμ hR t p).1 ∉ Ω)

/-- **Vanishing X-ray transform** of `f` over `∂Ω`: the integral over the whole chord. -/
def XRayVanishes (Ω : Set E3) (T : ℝ) (f : P3 → ℝ) : Prop :=
  ∀ p : P3, p.1 ∈ frontier Ω → ∫ t in (-T)..T, f (conformalGeodesicFlow hμ hR t p) = 0

lemma continuous_flow_comp {f : P3 → ℝ} (hf : Continuous f) (p : P3) :
    Continuous fun t => f (conformalGeodesicFlow hμ hR t p) :=
  hf.comp ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
    (continuous_const.prodMk continuous_id))

/-- `hexit` from non-trapping and no return, for `f` supported over `Ω`. -/
theorem hexit_of_geometry {Ω : Set E3} {T : ℝ} (hNT : NonTrappingOn hμ hR Ω T)
    (hNR : NoReturn hμ hR Ω) {f : P3 → ℝ} {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ Ω) :
    ∀ p : P3, p.1 ∈ Ω → f (conformalGeodesicFlow hμ hR T p) = 0 := by
  intro p hp
  by_contra hne
  have hE := hfE _ hne
  rw [conformalGeodesicFlow_energy] at hE
  have hband : conformalEnergy μ p ∈ band := ⟨ha.trans hE.1, hE.2.trans hb⟩
  obtain ⟨s, hs, hout⟩ := hNT p (subset_closure hp) hband
  exact hNR p (subset_closure hp) hband s T hs.1 hs.2 hout (hfΩ _ hne)

/-- `hbdry` from one-sidedness at `∂Ω` and the vanishing X-ray transform. -/
theorem hbdry_of_geometry {Ω : Set E3} {T : ℝ} (hT : 0 ≤ T) (hOS : OneSidedAtBoundary hμ hR Ω T)
    {f : P3 → ℝ} (hf : Continuous f) (hI : XRayVanishes hμ hR Ω T f) {a b : ℝ}
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ Ω) :
    ∀ p : P3, p.1 ∈ frontier Ω → flowIntegral hμ hR T f p = 0 := by
  intro p hp
  by_cases hE : conformalEnergy μ p ∈ Icc a b
  swap
  · exact flowIntegral_eq_zero_of_energy hμ hR T hfE hE
  have hband : conformalEnergy μ p ∈ band := ⟨ha.trans hE.1, hE.2.trans hb⟩
  have hg := continuous_flow_comp hμ hR hf p
  have hzero : ∀ t, (conformalGeodesicFlow hμ hR t p).1 ∉ Ω →
      f (conformalGeodesicFlow hμ hR t p) = 0 := fun t ht => by
    by_contra h; exact ht (hfΩ _ h)
  rcases hOS p hp hband with hfwd | hbwd
  · simp only [flowIntegral]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      rw [uIcc_of_le hT] at ht; exact hzero t (hfwd t ht)]
    simp
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-T) 0) (hg.intervalIntegrable (μ := volume) 0 T)
    have h0 : ∫ t in (-T)..0, f (conformalGeodesicFlow hμ hR t p) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht; exact hzero t (hbwd t ht)]
      simp
    simp only [flowIntegral]
    rw [hI p hp, h0, zero_add] at hsplit
    exact hsplit

/-- **Rung 4 assembled**: for `f ∈ C²` supported over `Ω` in the energy band, with vanishing X-ray
transform over `∂Ω`, under non-trapping, no return and one-sidedness at `∂Ω`, the transport
solution is Pestov-admissible (`C²`, compact support, `0` on `∂Ω × ℝ³`) and solves
`X u = −f ∘ sphereLift` on `Ω × ℝ³`. -/
theorem exists_transport_solution_of_xray {Ω : Set E3} (hΩo : IsOpen Ω)
    (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ} (hT : 0 ≤ T) (hNT : NonTrappingOn hμ hR Ω T)
    (hNR : NoReturn hμ hR Ω) (hOS : OneSidedAtBoundary hμ hR Ω T)
    {f : P3 → ℝ} (hf : ContDiff ℝ 2 f) (hI : XRayVanishes hμ hR Ω T f) {a b : ℝ}
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ Ω) :
    ContDiff ℝ 2 (transportSolution hμ hR T f) ∧ HasCompactSupport (transportSolution hμ hR T f) ∧
      (∀ x ∈ frontier Ω, ∀ ξ, transportSolution hμ hR T f (x, ξ) = 0) ∧
      ∀ q : P3, q.1 ∈ Ω → geoX μ (transportSolution hμ hR T f) q = -f (sphereLift μ q) :=
  exists_transport_solution hμ hR hΩo hΩR hf ha hb hfE
    (hexit_of_geometry hμ hR hNT hNR ha hb hfE hfΩ)
    (hbdry_of_geometry hμ hR hT hOS hf.continuous hI ha hb hfE hfΩ)

end

end MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D
