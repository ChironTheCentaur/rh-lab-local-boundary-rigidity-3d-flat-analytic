/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# No return, one-sidedness and non-trapping from a convex foliation (AH84, rung 4b)

Rung 4 (`CurvedPestovFlowSolution3D`) reduced the transport solution `u^f` to three geometric
hypotheses on the cut-off conformal geodesic flow `φ` of #1005: `NoReturn`, `OneSidedAtBoundary`
and `NonTrappingOn`. Convexity of `Ω` alone does not give `NoReturn` (the metric outside `Ω` can
bend an exiting geodesic back in), so we assume a **convex foliation** in the sense of
Paternain–Salo–Uhlmann–Zhou: `Ω = {h < 0}` for a `C²` function `h`, and along every trajectory of
the flow on the energy band, `h ∘ γ` has no critical point with `h ≥ 0` other than strict minima.
Stated pointwise and in the flow's own terms (`foliationRate h q = dh(x)·(W q).1` is `(h ∘ γ)'`,
its derivative along `W` is `(h ∘ γ)''`):

  `E(q) ∈ band, h(q.1) ≥ 0, (h ∘ γ)'(q) = 0, W(q) ≠ 0  ⟹  (h ∘ γ)''(q) > 0`.

The condition `W q ≠ 0` only excludes the frozen region where the cut-off `χ ψ` vanishes (those
points are fixed by the flow, `conformalGeodesicFlow_eq_self_of_cutoffField_eq_zero`).

## Main results
* `not_isLocalMax_of_convexFoliation`: `h ∘ γ` has no local maximum with `h ≥ 0` (second
  derivative test, Mathlib `isLocalMin_of_deriv_deriv_pos`).
* `no_bump_of_convexFoliation`: if `h(γ a) ≤ 0`, `h(γ b) < 0`, `a < c < b`, then `h(γ c) < 0`.
* `noReturn_of_convexFoliation`, `oneSidedAtBoundary_of_convexFoliation`: rung 4's `NoReturn` and
  `OneSidedAtBoundary`, for every `T`.
* `nonTrappingOn_of_uniform`: `NonTrappingOn` from a quantitative version on `closure Ω`
  (`(h ∘ γ)'' ≥ c > 0`, `(h ∘ γ)' ≥ -B`, `h ≥ -M`, `M + B T < c T² / 2`).
* `exists_transport_solution_of_convexFoliation`: rung 4's assembled statement with `NoReturn`
  and `OneSidedAtBoundary` discharged (`NonTrappingOn` kept as a hypothesis, or use the
  quantitative lemma).
* Witness (flat metric, `μ = 0`, `h = |x|² − ρ²`, `Ω = ball 0 ρ`, `ρ ≤ R`): `convexFoliation_flat`
  holds for the cut-off flow on all of phase space, `nonTrappingOn_flat` with `T = 6ρ`, and
  `exists_transport_solution_flat_ball` needs only the data hypotheses on `f`.
* Ball foliation for any `μ`: `convexFoliation_ball` (spheres are a convex foliation as soon as
  `1 + dμ(x)·x > 0` on `ball 0 (R + 1)`).
* Curved witness with `K ≤ 0` (`μ = ε x₀`, the metric `e^{2εx₀}δ`, `0 ≤ ε`, `ε (R + 1) ≤ 1/6`):
  `curvForm_tilt_nonpos` (the rung 2/5 curvature hypothesis), `convexFoliation_tilt`,
  `nonTrappingOn_tilt` (`T = 20ρ`), and `exists_transport_solution_tilt_ball`.

## NOT DONE
* `NonTrappingOn` is proved only from the quantitative hypothesis, not from the bare foliation
  (the bare condition constrains `(h ∘ γ)''` only at critical points of `h ∘ γ`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (geoX sphereLift)
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band NonTrappingOn NoReturn
  OneSidedAtBoundary XRayVanishes transportSolution)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-! ### The foliation condition -/

/-- `(h ∘ γ)'` as a function on phase space: `dh(x)·(W q).1` for the cut-off field `W`. -/
def foliationRate (μ : E3 → ℝ) {R : ℝ} (hR : 0 < R) (h : E3 → ℝ) (q : P3) : ℝ :=
  fderiv ℝ h q.1 (cutoffField μ hR q).1

/-- **Convex foliation** by the level sets of `h` on `{h ≥ 0}`: on the energy band, wherever the
field is not frozen, a critical point of `h ∘ γ` is a strict minimum (`(h ∘ γ)'' > 0`). -/
def ConvexFoliation (μ : E3 → ℝ) {R : ℝ} (hR : 0 < R) (h : E3 → ℝ) : Prop :=
  ∀ q : P3, conformalEnergy μ q ∈ band → 0 ≤ h q.1 → foliationRate μ hR h q = 0 →
    cutoffField μ hR q ≠ 0 →
      0 < fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q)

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

include hμ in
lemma differentiable_foliationRate {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) :
    Differentiable ℝ (foliationRate μ hR h) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hW : ContDiff ℝ 1 (cutoffField μ hR) := (contDiff_cutoffField hμ hR).of_le (by simp)
  have : ContDiff ℝ 1 (foliationRate μ hR h) :=
    (hd.comp contDiff_fst).clm_apply (contDiff_fst.comp hW)
  exact this.differentiable one_ne_zero

lemma hasDerivAt_comp_flow {h : E3 → ℝ} (hh : Differentiable ℝ h) (p : P3) (t : ℝ) :
    HasDerivAt (fun s => h (conformalGeodesicFlow hμ hR s p).1)
      (foliationRate μ hR h (conformalGeodesicFlow hμ hR t p)) t := by
  have h1 := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t
    (conformalGeodesicFlow_hasDerivAt hμ hR p t)
  exact (hh _).hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_foliationRate_comp_flow {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (p : P3) (t : ℝ) :
    HasDerivAt (fun s => foliationRate μ hR h (conformalGeodesicFlow hμ hR s p))
      (fderiv ℝ (foliationRate μ hR h) (conformalGeodesicFlow hμ hR t p)
        (cutoffField μ hR (conformalGeodesicFlow hμ hR t p))) t :=
  (differentiable_foliationRate hμ hR hh _).hasFDerivAt.comp_hasDerivAt t
    (conformalGeodesicFlow_hasDerivAt hμ hR p t)

/-- Zeros of the cut-off field are fixed points of the flow (global uniqueness). -/
theorem conformalGeodesicFlow_eq_self_of_cutoffField_eq_zero {q : P3}
    (hW : cutoffField μ hR q = 0) (t : ℝ) : conformalGeodesicFlow hμ hR t q = q := by
  have hK := (cutoffField_bounds hμ hR).choose_spec.choose_spec.2
  have := ODE_solution_unique_univ (v := fun _ => cutoffField μ hR) (s := fun _ => univ)
    (f := fun t => conformalGeodesicFlow hμ hR t q) (g := fun _ => q) (t₀ := 0)
    (fun _ => hK.lipschitzOnWith)
    (fun t => ⟨conformalGeodesicFlow_hasDerivAt hμ hR q t, trivial⟩)
    (fun t => ⟨by rw [hW]; exact hasDerivAt_const t q, trivial⟩)
    (by simp [conformalGeodesicFlow_zero])
  exact congrFun this t

/-! ### The maximum argument -/

/-- Under a convex foliation, `h ∘ γ` has no local maximum where `h ≥ 0`, unless it is constant. -/
theorem not_isLocalMax_of_convexFoliation {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {p : P3} (hE : conformalEnergy μ p ∈ band) {m : ℝ}
    (hm : IsLocalMax (fun s => h (conformalGeodesicFlow hμ hR s p).1) m)
    (hpos : 0 ≤ h (conformalGeodesicFlow hμ hR m p).1)
    (hnc : ∃ t, h (conformalGeodesicFlow hμ hR t p).1 ≠ h (conformalGeodesicFlow hμ hR m p).1) :
    False := by
  set g : ℝ → ℝ := fun s => h (conformalGeodesicFlow hμ hR s p).1 with hg
  set q := conformalGeodesicFlow hμ hR m p
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hd := hasDerivAt_comp_flow hμ hR hh1 p
  have hF0 : foliationRate μ hR h q = 0 := hm.hasDerivAt_eq_zero (hd m)
  by_cases hW : cutoffField μ hR q = 0
  · obtain ⟨t, ht⟩ := hnc
    apply ht
    have : conformalGeodesicFlow hμ hR t p = q := by
      have e : t = (t - m) + m := by ring
      rw [e, conformalGeodesicFlow_add,
        conformalGeodesicFlow_eq_self_of_cutoffField_eq_zero hμ hR hW]
    rw [this]
  · have hqE : conformalEnergy μ q ∈ band := by rw [conformalGeodesicFlow_energy]; exact hE
    have hpos' := hfol q hqE hpos hF0 hW
    have hderiv : deriv g = fun t => foliationRate μ hR h (conformalGeodesicFlow hμ hR t p) :=
      funext fun t => (hd t).deriv
    have hdd : deriv (deriv g) m =
        fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q) := by
      rw [hderiv]; exact (hasDerivAt_foliationRate_comp_flow hμ hR hh p m).deriv
    have hmin : IsLocalMin g m :=
      isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos') (by rw [hderiv]; exact hF0)
        (hd m).continuousAt
    have hev : g =ᶠ[𝓝 m] fun _ => g m := by
      filter_upwards [hm, hmin] with t h1 h2 using le_antisymm h1 h2
    have hev' : deriv g =ᶠ[𝓝 m] fun _ => (0 : ℝ) :=
      hev.deriv.mono fun t ht => by rw [ht]; simp
    have : deriv (deriv g) m = 0 := by rw [hev'.deriv_eq]; simp
    linarith

/-- **No bump**: under a convex foliation, if `h ∘ γ ≤ 0` at `a` and `< 0` at `b`, it is `< 0`
strictly between. -/
theorem no_bump_of_convexFoliation {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {p : P3} (hE : conformalEnergy μ p ∈ band) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (ha : h (conformalGeodesicFlow hμ hR a p).1 ≤ 0)
    (hb : h (conformalGeodesicFlow hμ hR b p).1 < 0)
    (hc : 0 ≤ h (conformalGeodesicFlow hμ hR c p).1) : False := by
  set g : ℝ → ℝ := fun s => h (conformalGeodesicFlow hμ hR s p).1 with hg
  have hgc : Continuous g := (hh.continuous.comp continuous_fst).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  obtain ⟨m, hmI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hcI⟩ hgc.continuousOn
  have hgm : g c ≤ g m := hmax hcI
  obtain ⟨m', hm'I, hm'max⟩ : ∃ m' ∈ Ioo a b, IsMaxOn g (Icc a b) m' := by
    rcases eq_or_lt_of_le hmI.1 with hma | hma
    · refine ⟨c, ⟨hac, hcb⟩, fun x hx => ?_⟩
      have : g m ≤ g c := by
        have : g a ≤ 0 := ha
        rw [hma] at this; exact this.trans hc
      exact (hmax hx).trans this
    rcases eq_or_lt_of_le hmI.2 with hmb | hmb
    · exfalso; have : g b < 0 := hb; rw [← hmb] at this
      have : (0 : ℝ) ≤ g c := hc; linarith
    exact ⟨m, ⟨hma, hmb⟩, hmax⟩
  have hloc : IsLocalMax g m' := hm'max.isLocalMax (Icc_mem_nhds hm'I.1 hm'I.2)
  have hm'c : g c ≤ g m' := hm'max hcI
  refine not_isLocalMax_of_convexFoliation hμ hR hh hfol hE hloc ((show (0 : ℝ) ≤ g c from hc).trans
    hm'c) ⟨b, fun e => ?_⟩
  have : g b = g m' := e
  have : (0 : ℝ) ≤ g c := hc
  have : g b < 0 := hb
  linarith

/-! ### Rung 4's geometric hypotheses -/

lemma le_zero_of_mem_closure {h : E3 → ℝ} (hh : Continuous h) {x : E3}
    (hx : x ∈ closure {y | h y < 0}) : h x ≤ 0 :=
  closure_lt_subset_le hh continuous_const hx

/-- **No return** from a convex foliation, `Ω = {h < 0}`. -/
theorem noReturn_of_convexFoliation {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) :
    NoReturn hμ hR Ω := by
  subst hΩ
  intro p hp hE s t hs hst hout hin
  have hc : 0 ≤ h (conformalGeodesicFlow hμ hR s p).1 := by
    by_contra hneg; exact hout (subset_closure (show _ < 0 from not_le.mp hneg))
  have hb : h (conformalGeodesicFlow hμ hR t p).1 < 0 := hin
  have ha : h (conformalGeodesicFlow hμ hR 0 p).1 ≤ 0 := by
    rw [conformalGeodesicFlow_zero]; exact le_zero_of_mem_closure hh.continuous hp
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0; rw [conformalGeodesicFlow_zero] at hout; exact absurd hp hout
    · exact h0
  have hst' : s < t := lt_of_le_of_ne hst (by rintro rfl; linarith)
  exact no_bump_of_convexFoliation hμ hR hh hfol hE hs0 hst' ha hb hc

/-- **One-sidedness at `∂Ω`** from a convex foliation, `Ω = {h < 0}`, for every `T`. -/
theorem oneSidedAtBoundary_of_convexFoliation {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (T : ℝ) :
    OneSidedAtBoundary hμ hR Ω T := by
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_lt hh.continuous continuous_const
  intro p hp hE
  rw [hΩo.frontier_eq] at hp
  have h0 : 0 ≤ h (conformalGeodesicFlow hμ hR 0 p).1 := by
    rw [conformalGeodesicFlow_zero]; by_contra hneg
    exact hp.2 (by rw [hΩ]; exact not_le.mp hneg)
  by_contra hcon
  simp only [not_or, not_forall, not_not] at hcon
  obtain ⟨⟨t1, ht1, hin1⟩, ⟨t2, ht2, hin2⟩⟩ := hcon
  rw [hΩ] at hin1 hin2
  have hin1' : h (conformalGeodesicFlow hμ hR t1 p).1 < 0 := hin1
  have hin2' : h (conformalGeodesicFlow hμ hR t2 p).1 < 0 := hin2
  have ht1' : 0 < t1 := lt_of_le_of_ne ht1.1 (by rintro rfl; linarith)
  have ht2' : t2 < 0 := lt_of_le_of_ne ht2.2 (by rintro rfl; linarith)
  exact no_bump_of_convexFoliation hμ hR hh hfol hE ht2' ht1' hin2'.le hin1' h0

/-- **Non-trapping** from a uniform version of the foliation on `closure Ω`: `(h ∘ γ)'' ≥ c > 0`,
`(h ∘ γ)' ≥ -B` at the start, `h ≥ -M`, and `M + B T < c T² / 2`. -/
theorem nonTrappingOn_of_uniform {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) {c B M T : ℝ} (hT : 0 ≤ T)
    (hacc : ∀ q : P3, q.1 ∈ closure Ω → conformalEnergy μ q ∈ band →
      c ≤ fderiv ℝ (foliationRate μ hR h) q (cutoffField μ hR q))
    (hrate : ∀ q : P3, q.1 ∈ closure Ω → conformalEnergy μ q ∈ band →
      -B ≤ foliationRate μ hR h q)
    (hlow : ∀ x ∈ closure Ω, -M ≤ h x) (hbig : M + B * T < c * T ^ 2 / 2) :
    NonTrappingOn hμ hR Ω T := by
  intro p hp hE
  by_contra hcon
  push Not at hcon
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  set γ := fun s => conformalGeodesicFlow hμ hR s p
  have hEs : ∀ s, conformalEnergy μ (γ s) ∈ band := fun s => by
    simp only [γ, conformalGeodesicFlow_energy]; exact hE
  have hint : interior (Icc (0 : ℝ) T) ⊆ Icc 0 T := interior_subset
  have hlin : ∀ (k s : ℝ), HasDerivAt (fun s => k * s) k s := fun k s => by
    simpa using (hasDerivAt_id s).const_mul k
  have hquad : ∀ s : ℝ, HasDerivAt (fun s => c * s ^ 2 / 2) (c * s) s := fun s => by
    have := ((hasDerivAt_pow 2 s).const_mul c).div_const 2
    convert this using 1; push_cast; ring
  -- `(h ∘ γ)' - c t` is monotone on `[0, T]`
  have hk1 : MonotoneOn (fun s => foliationRate μ hR h (γ s) - c * s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s => fderiv ℝ (foliationRate μ hR h) (γ s) (cutoffField μ hR (γ s)) - c)
      ?_ (fun s _ => ?_) (fun s hs => ?_)
    · exact fun s _ => ((hasDerivAt_foliationRate_comp_flow hμ hR hh p s).sub
        (hlin c s)).continuousAt.continuousWithinAt
    · exact ((hasDerivAt_foliationRate_comp_flow hμ hR hh p s).sub (hlin c s)).hasDerivWithinAt
    · have := hacc (γ s) (hcon s (hint hs)) (hEs s); simp only [sub_nonneg]; exact this
  have hrate0 : -B ≤ foliationRate μ hR h (γ 0) := by
    simp only [γ, conformalGeodesicFlow_zero]; exact hrate p hp hE
  -- `h ∘ γ + B t - c t² / 2` is monotone on `[0, T]`
  have hk2 : MonotoneOn (fun s => h (γ s).1 + B * s - c * s ^ 2 / 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s => foliationRate μ hR h (γ s) + B - c * s) ?_ (fun s _ => ?_)
      (fun s hs => ?_)
    · intro s _
      exact (((hasDerivAt_comp_flow hμ hR hh1 p s).add (hlin B s)).sub
        (hquad s)).continuousAt.continuousWithinAt
    · exact (((hasDerivAt_comp_flow hμ hR hh1 p s).add (hlin B s)).sub (hquad s)).hasDerivWithinAt
    · have hsI := hint hs
      have := hk1 ⟨le_rfl, hT⟩ hsI hsI.1
      simp only [mul_zero, sub_zero] at this
      linarith
  have h0T := hk2 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hγ0 : h (γ 0).1 = h p.1 := by simp [γ, conformalGeodesicFlow_zero]
  have hlo := hlow p.1 hp
  have hTin : h (γ T).1 ≤ 0 := by
    have := hcon T ⟨hT, le_rfl⟩
    rw [hΩ] at this; exact le_zero_of_mem_closure hh.continuous this
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0T
  linarith

/-- **Rung 4 with `NoReturn` and `OneSidedAtBoundary` discharged** by a convex foliation
`Ω = {h < 0}`: the transport solution is Pestov-admissible and solves `X u = −f ∘ sphereLift`. -/
theorem exists_transport_solution_of_convexFoliation {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ} (hT : 0 ≤ T) (hNT : NonTrappingOn hμ hR Ω T)
    {f : P3 → ℝ} (hf : ContDiff ℝ 2 f) (hI : XRayVanishes hμ hR Ω T f) {a b : ℝ}
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy μ p ∈ Icc a b) (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ Ω) :
    ContDiff ℝ 2 (transportSolution hμ hR T f) ∧ HasCompactSupport (transportSolution hμ hR T f) ∧
      (∀ x ∈ frontier Ω, ∀ ξ, transportSolution hμ hR T f (x, ξ) = 0) ∧
      ∀ q : P3, q.1 ∈ Ω → geoX μ (transportSolution hμ hR T f) q = -f (sphereLift μ q) :=
  CurvedPestovFlowSolution3D.exists_transport_solution_of_xray hμ hR
    (hΩ ▸ isOpen_lt hh.continuous continuous_const) hΩR hT hNT
    (noReturn_of_convexFoliation hμ hR hh hfol hΩ)
    (oneSidedAtBoundary_of_convexFoliation hμ hR hh hfol hΩ T) hf hI ha hb hfE hfΩ

/-! ### Flat witness: `μ = 0`, `h = |x|² − ρ²`, `Ω = ball 0 ρ` -/

/-- The defining function `h(x) = |x|² − ρ²` of the ball. -/
def ballDefining (ρ : ℝ) (x : E3) : ℝ := ‖x‖ ^ 2 - ρ ^ 2

lemma contDiff_ballDefining (ρ : ℝ) : ContDiff ℝ 2 (ballDefining ρ) :=
  (contDiff_norm_sq ℝ).sub contDiff_const

lemma fderiv_ballDefining (ρ : ℝ) (x v : E3) :
    fderiv ℝ (ballDefining ρ) x v = 2 * inner ℝ x v := by
  have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (ρ ^ 2)
  rw [show ballDefining ρ = fun x => ‖x‖ ^ 2 - ρ ^ 2 from rfl, this.fderiv]
  simp [innerSL_apply_apply]

/-- The cut-off factor `χ(x) ψ(|v|²)` of the flat field. -/
def flatFactor (q : P3) : ℝ := spaceBump hR q.1 * energyBump (‖q.2‖ ^ 2)

lemma conformalEnergy_flat (q : P3) : conformalEnergy (fun _ : E3 => (0 : ℝ)) q = ‖q.2‖ ^ 2 := by
  simp [conformalEnergy]

lemma cutoffField_flat (q : P3) :
    cutoffField (fun _ : E3 => (0 : ℝ)) hR q = flatFactor hR q • (q.2, (0 : E3)) := by
  simp [cutoffField, conformalSpray, flatFactor, conformalEnergy_flat]

lemma contDiff_flatFactor : ContDiff ℝ 1 (flatFactor hR) :=
  (((spaceBump hR).contDiff (n := 1)).comp contDiff_fst).mul
    ((energyBump.contDiff (n := 1)).comp ((contDiff_norm_sq ℝ).comp contDiff_snd))

lemma foliationRate_flat (ρ : ℝ) :
    foliationRate (fun _ : E3 => (0 : ℝ)) hR (ballDefining ρ) =
      fun q => flatFactor hR q * (2 * inner ℝ q.1 q.2) := by
  funext q
  simp only [foliationRate, cutoffField_flat, fderiv_ballDefining, Prod.smul_fst,
    inner_smul_right]
  ring

lemma fderiv_foliationRate_flat (ρ : ℝ) (q w : P3) :
    fderiv ℝ (foliationRate (fun _ : E3 => (0 : ℝ)) hR (ballDefining ρ)) q w =
      fderiv ℝ (flatFactor hR) q w * (2 * inner ℝ q.1 q.2) +
        flatFactor hR q * (2 * (inner ℝ q.1 w.2 + inner ℝ w.1 q.2)) := by
  have hc : HasFDerivAt (flatFactor hR) (fderiv ℝ (flatFactor hR) q) q :=
    ((contDiff_flatFactor hR).differentiable one_ne_zero q).hasFDerivAt
  have hI := (hasFDerivAt_fst (p := q) (𝕜 := ℝ)).inner ℝ (hasFDerivAt_snd (p := q) (𝕜 := ℝ))
  have h3 : HasFDerivAt (fun q : P3 => flatFactor hR q * (2 * inner ℝ q.1 q.2)) _ q :=
    hc.mul (hI.const_mul 2)
  rw [foliationRate_flat, h3.fderiv]
  simp [fderivInnerCLM_apply]
  ring

lemma flatFactor_le_one (q : P3) : flatFactor hR q ≤ 1 :=
  (mul_le_mul (spaceBump hR).le_one energyBump.le_one energyBump.nonneg zero_le_one).trans
    (by norm_num)

/-- **The flat convex foliation**: for `μ = 0` the level sets of `|x|² − ρ²` are a convex foliation
of the cut-off flow on the whole phase space (any `ρ`, any `R`). -/
theorem convexFoliation_flat (ρ : ℝ) :
    ConvexFoliation (fun _ : E3 => (0 : ℝ)) hR (ballDefining ρ) := by
  intro q _ _ hF0 hW
  rw [foliationRate_flat] at hF0
  rw [cutoffField_flat] at hW ⊢
  have hc : flatFactor hR q ≠ 0 := fun h0 => hW (by simp [h0])
  have hv : q.2 ≠ 0 := fun h0 => hW (by simp [h0])
  have hxv : inner ℝ q.1 q.2 = 0 := by
    have := mul_eq_zero.mp hF0
    rcases this with h | h
    · exact absurd h hc
    · linarith
  rw [fderiv_foliationRate_flat]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_zero, inner_zero_right, inner_smul_left, hxv,
    real_inner_self_eq_norm_sq, mul_zero, zero_add, RCLike.conj_to_real]
  have hvn : 0 < ‖q.2‖ := norm_pos_iff.mpr hv
  have : 0 < flatFactor hR q ^ 2 := by positivity
  nlinarith [mul_pos this (pow_pos hvn 2)]

lemma ball_eq_ballDefining {ρ : ℝ} (hρ : 0 < ρ) :
    ball (0 : E3) ρ = {x | ballDefining ρ x < 0} := by
  ext x
  simp only [mem_ball, dist_zero_right, mem_ofPred_eq, ballDefining, sub_neg]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg x) hρ.le two_ne_zero).symm

/-- **Flat non-trapping**: for `μ = 0`, `Ω = ball 0 ρ ⊆ closedBall 0 R`, trajectories on the
energy band leave `closure Ω` by time `T = 6ρ`. -/
theorem nonTrappingOn_flat {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    NonTrappingOn ConformalGeodesicFlow3D.contDiff_zero_fun hR (ball (0 : E3) ρ) (6 * ρ) := by
  have hcl : closure (ball (0 : E3) ρ) = closedBall 0 ρ := closure_ball 0 hρ.ne'
  have hone : ∀ q : P3, q.1 ∈ closedBall 0 ρ → ‖q.2‖ ^ 2 ∈ band → flatFactor hR q = 1 := by
    intro q hq hE
    have h1 : spaceBump hR q.1 = 1 := (spaceBump hR).one_of_mem_closedBall (by
      simp only [spaceBump, mem_closedBall, dist_zero_right] at hq ⊢; linarith)
    simp [flatFactor, h1, CurvedPestovFlowSolution3D.energyBump_eq_one_of_mem hE]
  have hd0 : ∀ q : P3, q.1 ∈ closedBall 0 ρ → ‖q.2‖ ^ 2 ∈ band →
      fderiv ℝ (flatFactor hR) q = 0 := fun q hq hE =>
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q' => by
      rw [hone q hq hE]; exact flatFactor_le_one hR q')
  refine nonTrappingOn_of_uniform ConformalGeodesicFlow3D.contDiff_zero_fun hR
    (contDiff_ballDefining ρ) (ball_eq_ballDefining hρ) (c := 3 / 2) (B := 3 * ρ) (M := ρ ^ 2)
    (by positivity) (fun q hq hE => ?_) (fun q hq hE => ?_) (fun x hx => ?_) (by nlinarith)
  · rw [hcl] at hq; rw [conformalEnergy_flat] at hE
    rw [fderiv_foliationRate_flat, cutoffField_flat, hd0 q hq hE, hone q hq hE]
    simp only [zero_apply, zero_mul, one_smul, one_mul, zero_add,
      inner_zero_right, real_inner_self_eq_norm_sq]
    linarith [hE.1]
  · rw [hcl] at hq; rw [conformalEnergy_flat] at hE
    rw [foliationRate_flat]
    simp only [hone q hq hE, one_mul]
    have hx : ‖q.1‖ ≤ ρ := by simpa using hq
    have hv : ‖q.2‖ ≤ 3 / 2 := by nlinarith [hE.2, norm_nonneg q.2]
    have := neg_abs_le (inner ℝ q.1 q.2)
    have := abs_real_inner_le_norm q.1 q.2
    nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  · simp only [ballDefining]; nlinarith [norm_nonneg x]

/-- **Rung 4 fully discharged in the flat witness**: `μ = 0`, `Ω = ball 0 ρ ⊆ closedBall 0 R`,
`T = 6ρ`. For `f ∈ C²` supported over the ball in the energy band with vanishing X-ray
transform, the transport solution is Pestov-admissible and solves `X u = −f ∘ sphereLift`. -/
theorem exists_transport_solution_flat_ball {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {f : P3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : XRayVanishes ConformalGeodesicFlow3D.contDiff_zero_fun hR (ball (0 : E3) ρ) (6 * ρ) f)
    {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy (fun _ : E3 => (0 : ℝ)) p ∈ Icc a b)
    (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ ball (0 : E3) ρ) :
    let u := transportSolution ConformalGeodesicFlow3D.contDiff_zero_fun hR (6 * ρ) f
    ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      (∀ x ∈ frontier (ball (0 : E3) ρ), ∀ ξ, u (x, ξ) = 0) ∧
      ∀ q : P3, q.1 ∈ ball (0 : E3) ρ →
        geoX (fun _ : E3 => (0 : ℝ)) u q = -f (sphereLift (fun _ : E3 => (0 : ℝ)) q) :=
  exists_transport_solution_of_convexFoliation ConformalGeodesicFlow3D.contDiff_zero_fun hR
    (contDiff_ballDefining ρ) (convexFoliation_flat hR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)) (by positivity)
    (nonTrappingOn_flat hR hρ hρR) hf hI ha hb hfE hfΩ

/-! ### The ball foliation for a general conformal factor -/

/-- The cut-off factor `χ(x) ψ(E(q))` of the field: `W = cutoffFactor • spray`. -/
def cutoffFactor (μ : E3 → ℝ) (q : P3) : ℝ :=
  spaceBump hR q.1 * energyBump (conformalEnergy μ q)

include hμ in
lemma contDiff_cutoffFactor : ContDiff ℝ 1 (cutoffFactor hR μ) :=
  (((spaceBump hR).contDiff (n := 1)).comp contDiff_fst).mul
    ((energyBump.contDiff (n := 1)).comp (contDiff_conformalEnergy (hμ.of_le (by simp))))

lemma cutoffFactor_le_one (q : P3) : cutoffFactor hR μ q ≤ 1 :=
  (mul_le_mul (spaceBump hR).le_one energyBump.le_one energyBump.nonneg zero_le_one).trans
    (by norm_num)

lemma foliationRate_ball (ρ : ℝ) :
    foliationRate μ hR (ballDefining ρ) = fun q => cutoffFactor hR μ q * (2 * inner ℝ q.1 q.2) := by
  funext q
  simp only [foliationRate, cutoffField, conformalSpray, fderiv_ballDefining, Prod.smul_fst,
    inner_smul_right, cutoffFactor]
  ring

include hμ in
lemma fderiv_foliationRate_ball (ρ : ℝ) (q w : P3) :
    fderiv ℝ (foliationRate μ hR (ballDefining ρ)) q w =
      fderiv ℝ (cutoffFactor hR μ) q w * (2 * inner ℝ q.1 q.2) +
        cutoffFactor hR μ q * (2 * (inner ℝ q.1 w.2 + inner ℝ w.1 q.2)) := by
  have hc : HasFDerivAt (cutoffFactor hR μ) (fderiv ℝ (cutoffFactor hR μ) q) q :=
    ((contDiff_cutoffFactor hμ hR).differentiable one_ne_zero q).hasFDerivAt
  have hI := (hasFDerivAt_fst (p := q) (𝕜 := ℝ)).inner ℝ (hasFDerivAt_snd (p := q) (𝕜 := ℝ))
  have h3 : HasFDerivAt (fun q : P3 => cutoffFactor hR μ q * (2 * inner ℝ q.1 q.2)) _ q :=
    hc.mul (hI.const_mul 2)
  rw [foliationRate_ball, h3.fderiv]
  simp [fderivInnerCLM_apply]
  ring

lemma inner_accel (q : P3) :
    inner ℝ q.1 (conformalSpray μ q).2 =
      -2 * fderiv ℝ μ q.1 q.2 * inner ℝ q.1 q.2 + ‖q.2‖ ^ 2 * fderiv ℝ μ q.1 q.1 := by
  simp only [conformalSpray, inner_add_right, inner_smul_right]
  rw [real_inner_comm (gradient μ q.1) q.1, inner_gradient]

include hμ in
/-- **Ball foliation for a curved conformal metric**: if `1 + dμ(x)·x > 0` on `ball 0 (R + 1)`
(where the cut-off is on), the spheres `|x| = const` are a convex foliation of the cut-off flow. -/
theorem convexFoliation_ball (ρ : ℝ) (hrad : ∀ x : E3, ‖x‖ < R + 1 → 0 < 1 + fderiv ℝ μ x x) :
    ConvexFoliation μ hR (ballDefining ρ) := by
  intro q _ _ hF0 hW
  rw [foliationRate_ball] at hF0
  have hWe : cutoffField μ hR q = cutoffFactor hR μ q • conformalSpray μ q := rfl
  rw [hWe] at hW ⊢
  have hc : cutoffFactor hR μ q ≠ 0 := fun h0 => hW (by simp [h0])
  have hv : q.2 ≠ 0 := fun h0 => hW (by simp [conformalSpray, h0])
  have hx : ‖q.1‖ < R + 1 := by
    have : spaceBump hR q.1 ≠ 0 := fun h0 => hc (by simp [cutoffFactor, h0])
    have := (spaceBump hR).support_eq ▸ (Function.mem_support.mpr this)
    simpa [spaceBump] using this
  have hxv : inner ℝ q.1 q.2 = 0 := by
    rcases mul_eq_zero.mp hF0 with h | h
    · exact absurd h hc
    · linarith
  rw [fderiv_foliationRate_ball hμ]
  simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_left, hxv,
    RCLike.conj_to_real, mul_zero, zero_add]
  rw [inner_accel, hxv]
  simp only [conformalSpray, real_inner_self_eq_norm_sq]
  have hvn : 0 < ‖q.2‖ := norm_pos_iff.mpr hv
  have h1 := hrad q.1 hx
  have : 0 < cutoffFactor hR μ q ^ 2 * ‖q.2‖ ^ 2 * (1 + fderiv ℝ μ q.1 q.1) := by positivity
  nlinarith

/-! ### Curved witness: `μ = ε x₀` (the metric `e^{2εx₀}δ`, curvature `≤ 0`) -/

/-- The tilt `μ(x) = ε x₀`. -/
def tilt (ε : ℝ) (x : E3) : ℝ := ε * x 0

lemma tilt_eq_clm (ε : ℝ) :
    tilt ε = ⇑(ε • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) := by
  funext x; simp [tilt]

lemma contDiff_tilt (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tilt ε) := by
  rw [tilt_eq_clm]; exact ContinuousLinearMap.contDiff _

lemma fderiv_tilt (ε : ℝ) (x w : E3) : fderiv ℝ (tilt ε) x w = ε * w 0 := by
  rw [tilt_eq_clm, ContinuousLinearMap.fderiv]; simp

lemma abs_apply_le_norm (x : E3) : |x 0| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0

/-- `e^{2εx₀}δ` has non-positive sectional curvature: `curvForm ≤ 0` on orthogonal pairs. -/
theorem curvForm_tilt_nonpos (ε : ℝ) (x ξ : E3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    CurvedPestovTensorTomography3D.curvForm (tilt ε) x ξ Y ≤ 0 := by
  have hd : ∀ i, CurvedPestovTensorTomography3D.dμ (tilt ε) i x = if i = 0 then ε else 0 := by
    intro i; simp only [CurvedPestovTensorTomography3D.dμ, fderiv_tilt]
    by_cases h : i = 0 <;> simp [h, EuclideanSpace.single]
  have hd2 : ∀ i j, CurvedPestovTensorTomography3D.d2μ (tilt ε) i j x = 0 := by
    intro i j
    have : CurvedPestovTensorTomography3D.dμ (tilt ε) j = fun _ => if j = 0 then ε else 0 := by
      funext y; simp only [CurvedPestovTensorTomography3D.dμ, fderiv_tilt]
      by_cases h : j = 0 <;> simp [h, EuclideanSpace.single]
    simp [CurvedPestovTensorTomography3D.d2μ, this]
  simp only [CurvedPestovTensorTomography3D.curvForm, CurvedPestovTensorTomography3D.dotμ,
    CurvedPestovTensorTomography3D.nsq, hd2, hd, Fin.sum_univ_three] at hξY ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_sub,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hb : ξ 0 ^ 2 * Y 0 ^ 2 ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2) := by
    have : ξ 0 * Y 0 = -(ξ 1 * Y 1 + ξ 2 * Y 2) := by linarith
    rw [show ξ 0 ^ 2 * Y 0 ^ 2 = (ξ 0 * Y 0) ^ 2 by ring, this]
    nlinarith [sq_nonneg (ξ 1 * Y 2 - ξ 2 * Y 1)]
  have he : 0 ≤ Real.exp (-tilt ε x) ^ 2 * ε ^ 2 := by positivity
  nlinarith [mul_nonneg he (show 0 ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2) - ξ 0 ^ 2 * Y 0 ^ 2
    by linarith)]

lemma exp_third_le : Real.exp (1 / 3) ≤ 3 / 2 := by
  have h3 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  by_contra hc; push Not at hc
  have : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  norm_num at this he; linarith

/-- **Curved convex foliation**: for `0 ≤ ε` with `ε (R + 1) ≤ 1/6`, the spheres are a convex
foliation of the cut-off flow of `e^{2εx₀}δ`. -/
theorem convexFoliation_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) (ρ : ℝ) :
    ConvexFoliation (tilt ε) hR (ballDefining ρ) := by
  refine convexFoliation_ball (contDiff_tilt ε) hR ρ fun x hx => ?_
  rw [fderiv_tilt]
  have := abs_apply_le_norm x
  have : ε * |x 0| ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
  nlinarith [neg_abs_le (x 0), mul_le_mul_of_nonneg_left (neg_abs_le (x 0)) hε]

/-- **Curved non-trapping**: `Ω = ball 0 ρ`, `ρ ≤ R`, `0 ≤ ε`, `ε (R + 1) ≤ 1/6`, `T = 20ρ`. -/
theorem nonTrappingOn_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    NonTrappingOn (contDiff_tilt ε) hR (ball (0 : E3) ρ) (20 * ρ) := by
  have hcl : closure (ball (0 : E3) ρ) = closedBall 0 ρ := closure_ball 0 hρ.ne'
  have hR1 : 0 < R := hR
  have hone : ∀ q : P3, q.1 ∈ closedBall 0 ρ → conformalEnergy (tilt ε) q ∈ band →
      cutoffFactor hR (tilt ε) q = 1 := by
    intro q hq hE
    have h1 : spaceBump hR q.1 = 1 := (spaceBump hR).one_of_mem_closedBall (by
      simp only [spaceBump, mem_closedBall, dist_zero_right] at hq ⊢; linarith)
    simp [cutoffFactor, h1, CurvedPestovFlowSolution3D.energyBump_eq_one_of_mem hE]
  have hd0 : ∀ q : P3, q.1 ∈ closedBall 0 ρ → conformalEnergy (tilt ε) q ∈ band →
      fderiv ℝ (cutoffFactor hR (tilt ε)) q = 0 := fun q hq hE =>
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q' => by
      rw [hone q hq hE]; exact cutoffFactor_le_one hR q')
  -- `|εx₀| ≤ 1/6` and `|v|² ∈ [1/2, 15/8]` over `closedBall 0 ρ` on the band
  have hsmall : ∀ x : E3, ‖x‖ ≤ ρ → |ε * x 0| ≤ 1 / 6 := fun x hx => by
    rw [abs_mul, abs_of_nonneg hε]
    have := abs_apply_le_norm x
    have : ε * |x 0| ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
    linarith
  have hv2 : ∀ q : P3, ‖q.1‖ ≤ ρ → conformalEnergy (tilt ε) q ∈ band →
      1 / 2 ≤ ‖q.2‖ ^ 2 ∧ ‖q.2‖ ^ 2 ≤ 15 / 8 := fun q hq hE => by
    have hs := abs_le.mp (hsmall q.1 hq)
    have hup : Real.exp (2 * tilt ε q.1) ≤ 3 / 2 :=
      (Real.exp_le_exp.mpr (by simp only [tilt]; linarith)).trans exp_third_le
    have hlo : 2 / 3 ≤ Real.exp (2 * tilt ε q.1) := by
      have := Real.add_one_le_exp (2 * tilt ε q.1); simp only [tilt] at this ⊢; linarith
    simp only [band, mem_Icc, conformalEnergy] at hE
    constructor <;> nlinarith [sq_nonneg ‖q.2‖]
  refine nonTrappingOn_of_uniform (contDiff_tilt ε) hR (contDiff_ballDefining ρ)
    (ball_eq_ballDefining hρ) (c := 1 / 2) (B := 4 * ρ) (M := ρ ^ 2)
    (by positivity) (fun q hq hE => ?_) (fun q hq hE => ?_) (fun x hx => ?_) (by nlinarith)
  · rw [hcl] at hq
    have hx : ‖q.1‖ ≤ ρ := by simpa using hq
    rw [fderiv_foliationRate_ball (contDiff_tilt ε), hd0 q hq hE, hone q hq hE]
    have hWe : cutoffField (tilt ε) hR q = cutoffFactor hR (tilt ε) q • conformalSpray (tilt ε) q :=
      rfl
    rw [hWe, hone q hq hE, one_smul, inner_accel]
    simp only [zero_apply, zero_mul, one_mul, zero_add, conformalSpray, fderiv_tilt,
      real_inner_self_eq_norm_sq]
    obtain ⟨hv1, hv2'⟩ := hv2 q hx hE
    have hs := abs_le.mp (hsmall q.1 hx)
    have hxv := abs_real_inner_le_norm q.1 q.2
    have hv0 := abs_apply_le_norm q.2
    have hεv : |ε * q.2 0| ≤ ε * ‖q.2‖ := by
      rw [abs_mul, abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left hv0 hε
    have hxv' : |inner ℝ q.1 q.2| ≤ ρ * ‖q.2‖ :=
      hxv.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hprod : |ε * q.2 0 * inner ℝ q.1 q.2| ≤ (ε * ‖q.2‖) * (ρ * ‖q.2‖) := by
      rw [abs_mul]; exact mul_le_mul hεv hxv' (abs_nonneg _) (by positivity)
    have h4 : ε * ρ ≤ 1 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hρR hε]
    have h5 : (ε * ‖q.2‖) * (ρ * ‖q.2‖) ≤ ‖q.2‖ ^ 2 / 6 := by
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖q.2‖); nlinarith
    have h1 := neg_abs_le (ε * q.2 0 * inner ℝ q.1 q.2)
    have h3 : ‖q.2‖ ^ 2 * (5 / 6) ≤ ‖q.2‖ ^ 2 * (1 + ε * q.1 0) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) (sq_nonneg _)
    have h6 := le_abs_self (ε * q.2 0 * inner ℝ q.1 q.2)
    nlinarith
  · rw [hcl] at hq
    have hx : ‖q.1‖ ≤ ρ := by simpa using hq
    rw [foliationRate_ball]
    simp only [hone q hq hE, one_mul]
    have hv : ‖q.2‖ ≤ 2 := by nlinarith [(hv2 q hx hE).2, norm_nonneg q.2]
    have := neg_abs_le (inner ℝ q.1 q.2)
    have := abs_real_inner_le_norm q.1 q.2
    nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  · simp only [ballDefining]; nlinarith [norm_nonneg x]

/-- **Rung 4 fully discharged on a curved metric with `K ≤ 0`**: `μ = ε x₀` with `0 ≤ ε`,
`ε (R + 1) ≤ 1/6`, `Ω = ball 0 ρ ⊆ closedBall 0 R`, `T = 20ρ`. The metric has `curvForm ≤ 0` on
orthogonal pairs (`curvForm_tilt_nonpos`), and for `f ∈ C²` supported over the ball in the energy
band with vanishing X-ray transform, the transport solution is Pestov-admissible and solves
`X u = −f ∘ sphereLift`. -/
theorem exists_transport_solution_tilt_ball {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {f : P3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : XRayVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) (20 * ρ) f)
    {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hfE : ∀ p, f p ≠ 0 → conformalEnergy (tilt ε) p ∈ Icc a b)
    (hfΩ : ∀ p, f p ≠ 0 → p.1 ∈ ball (0 : E3) ρ) :
    let u := transportSolution (contDiff_tilt ε) hR (20 * ρ) f
    ContDiff ℝ 2 u ∧ HasCompactSupport u ∧
      (∀ x ∈ frontier (ball (0 : E3) ρ), ∀ ξ, u (x, ξ) = 0) ∧
      ∀ q : P3, q.1 ∈ ball (0 : E3) ρ → geoX (tilt ε) u q = -f (sphereLift (tilt ε) q) :=
  exists_transport_solution_of_convexFoliation (contDiff_tilt ε) hR
    (contDiff_ballDefining ρ) (convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)) (by positivity)
    (nonTrappingOn_tilt hR hε hεR hρ hρR) hf hI ha hb hfE hfΩ

end

end MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
