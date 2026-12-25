/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/-!
# Boundary normal coordinates exist (BR2, handoff J6, piece 3)

Let `g = G⁻¹` be any smooth metric on `ℝ³` and take the boundary to be the plane `x₀ = 0`. From
each boundary point `x' = (0, x₁, x₂)` shoot the `g`-geodesic whose initial covector is the
`g`-unit conormal `θ(x') = n(x') e₀`, `n = ⟨e₀, G e₀⟩^{-1/2}`, and put

  `ψ(x) = position at time x₀ of the geodesic from (0, x₁, x₂)`.

This is the classical boundary normal (Fermi) chart. Here:

* `bncMap_boundary`: `ψ = id` on the plane.
* `bncMap_pullback_e0`: **the boundary normal form** `(ψ^*g)(∂₀, w) = w₀` wherever the geodesic
  stays in the ball where the cut-off flow is the geodesic flow, on either side of the plane. So
  `(ψ^*g)₀₀ = 1` and `(ψ^*g)₀ⱼ = 0`: the pulled-back metric is `dx₀² + h(x₀)` in these coordinates.
* `hasStrictFDerivAt_bncMap`: at a boundary point the derivative of `ψ` is invertible, so `ψ` is a
  local diffeomorphism there (inverse function theorem).
* `exists_boundaryNormalCoordinates`: all of this packaged on one open neighbourhood of a boundary
  point, with an `OpenPartialHomeomorph` that agrees with `ψ`.

The construction and proof follow `SemigeodesicGauge3D` (`gaugeMap_pullback_e0`): the new point is
that the initial covector depends on the base point (it is normalised by `G` on the plane, not
assumed conformal there), and the Gauss lemma is used on both sides of the plane. This is a
machine check of a classical fact; nothing here is new mathematics.

## What is not here
Packaging the tangential block of `ψ^*g` as an `IsBncMetric`, and transporting boundary distances
through `ψ`, are later pieces (see `HANDOFF_J8.md`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BncCoordinates3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## The construction -/

/-- The normalising factor `n(z) = ⟨e₀, G(z) e₀⟩^{-1/2}`. -/
def bncNorm (G : E3 → E3 →L[ℝ] E3) (z : E3) : ℝ := (Real.sqrt ⟪e0, G z e0⟫)⁻¹

/-- The initial datum `((0, x₁, x₂), n e₀)`: base point on the plane, `g`-unit conormal. -/
def bncDatum (G : E3 → E3 →L[ℝ] E3) (x : E3) : P3 :=
  (gaugeBase 0 x, bncNorm G (gaugeBase 0 x) • e0)

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The boundary normal chart** `ψ(x) = π φ_{x₀}((0, x₁, x₂), n e₀)`. -/
def bncMap (x : E3) : E3 := (metricFlow hG hR (x 0) (bncDatum G x)).1

/-! ## Basic facts -/

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  simp [e0] at this

include hG in
lemma inner_e0_pos (z : E3) : 0 < ⟪e0, G z e0⟫ := hG.pos z e0 e0_ne_zero

include hG in
lemma metricHam_bncDatum (x : E3) : metricHam G (bncDatum G x) = 1 / 2 := by
  have hp := inner_e0_pos hG (gaugeBase 0 x)
  have hs : Real.sqrt ⟪e0, G (gaugeBase 0 x) e0⟫ ^ 2 = ⟪e0, G (gaugeBase 0 x) e0⟫ :=
    Real.sq_sqrt hp.le
  have hs0 : Real.sqrt ⟪e0, G (gaugeBase 0 x) e0⟫ ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  simp only [metricHam, bncDatum, bncNorm, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  field_simp
  rw [hs]

lemma gaugeBase_zero_of (x : E3) (hx : x 0 = 0) : gaugeBase 0 x = x := by
  simp [gaugeBase, hx]

lemma gaugeBase_add_e0 (x : E3) (s : ℝ) : gaugeBase 0 (x + s • e0) = gaugeBase 0 x := by
  ext j; fin_cases j <;> simp [gaugeBase, e0_apply]

lemma bncDatum_add_e0 (x : E3) (s : ℝ) : bncDatum G (x + s • e0) = bncDatum G x := by
  simp [bncDatum, gaugeBase_add_e0]

/-- On the plane, `ψ` is the identity. -/
theorem bncMap_boundary (x : E3) (hx : x 0 = 0) : bncMap hG hR x = x := by
  simp [bncMap, hx, metricFlow_zero, bncDatum, gaugeBase_zero_of x hx]

/-! ## Smoothness -/

include hG in
lemma contDiff_bncNorm : ContDiff ℝ (⊤ : ℕ∞) (bncNorm G) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : E3 => ⟪e0, G z e0⟫ :=
    contDiff_const.inner ℝ (hG.smooth.clm_apply contDiff_const)
  have h2 := h1.sqrt fun z => (inner_e0_pos hG z).ne'
  exact h2.inv fun z => (Real.sqrt_pos.2 (inner_e0_pos hG z)).ne'

include hG in
lemma contDiff_bncDatum : ContDiff ℝ (⊤ : ℕ∞) (bncDatum G) :=
  (contDiff_gaugeBase 0).prodMk (((contDiff_bncNorm hG).comp (contDiff_gaugeBase 0)).smul
    contDiff_const)

lemma contDiff_bncMap (n : ℕ) : ContDiff ℝ n (bncMap hG hR) := by
  have hin : ContDiff ℝ n fun x : E3 => (bncDatum G x, x 0) :=
    ((contDiff_bncDatum hG).of_le (by exact_mod_cast le_top)).prodMk proj0.contDiff
  exact (contDiff_metricFlow_fst hG hR n).comp hin

/-! ## The derivative of the datum -/

include hG in
lemma differentiable_bncDatum : Differentiable ℝ (bncDatum G) :=
  (contDiff_bncDatum hG).differentiable (by simp)

lemma hasFDerivAt_gaugeBase0 (x : E3) :
    HasFDerivAt (gaugeBase 0) ((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0) x := by
  have h1 : HasFDerivAt (fun x : E3 => (x 0 - 0) • e0) (proj0.smulRight e0) x := by
    have := ((proj0.hasFDerivAt (x := x)).sub_const 0).smul_const e0
    refine this.congr_fderiv ?_
    ext w; simp
  exact (hasFDerivAt_id x).sub h1

include hG in
lemma fderiv_bncDatum_fst (x w : E3) : (fderiv ℝ (bncDatum G) x w).1 = w - w 0 • e0 := by
  have hd := (differentiable_bncDatum hG x).hasFDerivAt.fst
  have h2 : HasFDerivAt (fun x => (bncDatum G x).1)
      ((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0) x := hasFDerivAt_gaugeBase0 x
  have := congrArg (fun L : E3 →L[ℝ] E3 => L w) (hd.unique h2)
  simpa using this

include hG in
lemma fderiv_bncDatum_e0 (x : E3) : fderiv ℝ (bncDatum G) x e0 = 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e0) e0 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x |>.congr_deriv (by simp)
  have h1 := (differentiable_bncDatum hG x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hc : (bncDatum G ∘ fun s : ℝ => x + s • e0) = fun _ => bncDatum G x := by
    funext s; exact bncDatum_add_e0 x s
  rw [hc] at h1
  exact h1.unique (hasDerivAt_const 0 _)

include hG in
/-- Moving `x` does not change the energy of the datum: `dH(Dθ w) = 0`. -/
lemma fderiv_metricHam_bncDatum (x w : E3) :
    fderiv ℝ (metricHam G) (bncDatum G x) (fderiv ℝ (bncDatum G) x w) = 0 := by
  have hdH : Differentiable ℝ (metricHam G) :=
    (contDiff_metricHam hG.smooth).differentiable (by simp)
  have h1 := (hdH (bncDatum G x)).hasFDerivAt.comp x (differentiable_bncDatum hG x).hasFDerivAt
  have hc : (metricHam G ∘ bncDatum G) = fun _ => (1 / 2 : ℝ) := funext (metricHam_bncDatum hG)
  rw [hc] at h1
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L w) (h1.unique (hasFDerivAt_const _ x))
  simpa using this

/-! ## The Gauss lemma on either side of the plane -/

include hG in
/-- `metric_gauss_lemma_base` for any sign of the time: if the trajectory stays in the ball for
`t` between `0` and `T`, then `⟨ξ(T), (Dφ_T(q) v)_x⟩ = ⟨θ, v_x⟩ + T · dH_q(v)`. -/
theorem metric_gauss_lemma_base_uIcc {q v : P3} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hball : ∀ t ∈ uIcc 0 T, ‖(metricFlow hG hR t q).1‖ ≤ R) :
    ⟪(metricFlow hG hR T q).2, (fderiv ℝ (metricFlow hG hR T) q v).1⟫ =
      ⟪q.2, v.1⟫ + T * fderiv ℝ (metricHam G) q v := by
  set k := fderiv ℝ (metricHam G) q v
  set h : ℝ → ℝ := fun t => metricBaseQuantity hG hR q v t - t * k
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt h 0 t := fun t ht => by
    have := (hasDerivAt_metricBaseQuantity hG hR (v := v) hq (hball t ht)).sub
      ((hasDerivAt_id t).mul_const k)
    exact this.congr_deriv (by simp [k])
  have hcont : ContinuousOn h (uIcc 0 T) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  rw [uIcc] at hd hcont
  have hconst := constant_of_has_deriv_right_zero hcont fun t ht =>
    (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have h0 : h 0 = ⟪q.2, v.1⟫ := by
    simp [h, metricBaseQuantity, metricBaseJacobi_zero, metricFlow_zero]
  have hT : h T = h 0 :=
    (hconst T ⟨inf_le_right, le_sup_right⟩).trans (hconst 0 ⟨inf_le_left, le_sup_left⟩).symm
  rw [h0] at hT
  have hQ : metricBaseQuantity hG hR q v T = ⟪q.2, v.1⟫ + T * k := by
    simp only [h] at hT; linarith
  rw [← metricBaseJacobi_eq_fderiv, ← metricBaseQuantity, hQ]

/-! ## The derivative of the chart -/

include hG in
/-- `Dψ(x) w = (Dφ_{x₀}(θ x)(Dθ w))_x + w₀ · ẋ`, with `ẋ = G(y) ξ` when the endpoint is in the
ball. -/
lemma fderiv_bncMap_apply {x : E3} (hT : ‖(metricFlow hG hR (x 0) (bncDatum G x)).1‖ ≤ R)
    (w : E3) :
    fderiv ℝ (bncMap hG hR) x w =
      (fderiv ℝ (metricFlow hG hR (x 0)) (bncDatum G x) (fderiv ℝ (bncDatum G) x w)).1 +
        w 0 • G (bncMap hG hR x) (metricFlow hG hR (x 0) (bncDatum G x)).2 := by
  set q0 := bncDatum G x
  set T := x 0
  set F : P3 × ℝ → E3 := fun z => (metricFlow hG hR z.2 z.1).1
  set A := fderiv ℝ F (q0, T)
  have hF : Differentiable ℝ F := (contDiff_metricFlow_fst hG hR 1).differentiable one_ne_zero
  have hin : HasFDerivAt (fun x : E3 => (bncDatum G x, x 0))
      ((fderiv ℝ (bncDatum G) x).prod proj0) x :=
    (differentiable_bncDatum hG x).hasFDerivAt.prodMk proj0.hasFDerivAt
  have hψ : HasFDerivAt (bncMap hG hR) (A.comp ((fderiv ℝ (bncDatum G) x).prod proj0)) x := by
    have h := (hF (q0, T)).hasFDerivAt.comp x hin
    exact h
  have hA1 : ∀ v : P3, A (v, 0) = (fderiv ℝ (metricFlow hG hR T) q0 v).1 := fun v => by
    have hl : HasDerivAt (fun u : ℝ => ((q0 + u • v, T) : P3 × ℝ)) (v, (0 : ℝ)) 0 :=
      (hasDerivAt_line q0 v).prodMk (hasDerivAt_const 0 T)
    have h1 := (hF (q0, T)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 := ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp q0
      (differentiableAt_metricFlow hG hR T q0).hasFDerivAt).comp_hasDerivAt_of_eq 0
        (hasDerivAt_line q0 v) (by simp)
    exact h1.unique h2
  have hq : metricHam G q0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_bncDatum hG]; norm_num
  have hA2 : ∀ r : ℝ, A (0, r) =
      r • G (metricFlow hG hR T q0).1 (metricFlow hG hR T q0).2 := fun r => by
    have hg : HasDerivAt (fun u : ℝ => T + u * r) r 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add T |>.congr_deriv (by simp)
    have hl : HasDerivAt (fun u : ℝ => ((q0, T + u * r) : P3 × ℝ)) ((0 : P3), r) 0 :=
      (hasDerivAt_const 0 q0).prodMk hg
    have h1 := (hF (q0, T)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hv := metricFlow_velocity hG hR hq (t := T) hT
    have h2 := hv.scomp_of_eq 0 hg (by simp)
    exact h1.unique h2
  rw [hψ.fderiv, ContinuousLinearMap.comp_apply]
  have hsplit : (((fderiv ℝ (bncDatum G) x).prod proj0) w : P3 × ℝ) =
      (fderiv ℝ (bncDatum G) x w, 0) + (0, w 0) := by
    ext <;> simp [proj0]
  rw [hsplit, map_add, hA1, hA2]
  rfl

/-! ## The boundary normal form -/

include hG in
/-- **Boundary normal form `(ψ^*g)(∂₀, w) = w₀`.** Let `g(x) ∘ G(x) = id`, and let the geodesic
from `(0, x₁, x₂)` stay in `closedBall 0 R` for times between `0` and `x₀` (either sign). Then
`g(ψ x)(Dψ(x) e₀, Dψ(x) w) = w₀` for all `w`: the `∂₀∂₀` entry of `ψ^*g` is `1` and the mixed
entries vanish. -/
theorem bncMap_pullback_e0 {g : E3 → E3 →L[ℝ] E3}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) {x : E3}
    (hball : ∀ t ∈ uIcc 0 (x 0), ‖(metricFlow hG hR t (bncDatum G x)).1‖ ≤ R) (w : E3) :
    ⟪g (bncMap hG hR x) (fderiv ℝ (bncMap hG hR) x e0), fderiv ℝ (bncMap hG hR) x w⟫ = w 0 := by
  set q0 := bncDatum G x
  set T := x 0
  set ξ := (metricFlow hG hR T q0).2
  set y := bncMap hG hR x
  have hT : ‖(metricFlow hG hR T q0).1‖ ≤ R := hball T right_mem_uIcc
  have hq : metricHam G q0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_bncDatum hG]; norm_num
  have hgξ : g y (G y ξ) = ξ := by
    have := congrArg (fun L : E3 →L[ℝ] E3 => L ξ) (hgG y)
    simpa using this
  have hunit : ⟪ξ, G y ξ⟫ = 1 := by
    rw [real_inner_comm]; exact metricFlow_unitSpeed hG hR (metricHam_bncDatum hG x) T
  set v := fderiv ℝ (bncDatum G) x w
  have hgauss := metric_gauss_lemma_base_uIcc hG hR (v := v) hq hball
  rw [fderiv_metricHam_bncDatum hG x w, mul_zero, add_zero] at hgauss
  have hθ : ⟪q0.2, v.1⟫ = 0 := by
    simp only [q0, v, bncDatum, fderiv_bncDatum_fst hG, inner_smul_left, RCLike.conj_to_real,
      inner_e0]
    simp [e0_apply]
  rw [hθ] at hgauss
  have he0 : fderiv ℝ (bncMap hG hR) x e0 = G y ξ := by
    rw [fderiv_bncMap_apply hG hR hT, fderiv_bncDatum_e0 hG]
    simp [e0_apply, y, ξ, q0, T]
  rw [he0, hgξ, fderiv_bncMap_apply hG hR hT, inner_add_right, inner_smul_right]
  change ⟪ξ, (fderiv ℝ (metricFlow hG hR T) q0 v).1⟫ + w 0 * ⟪ξ, G y ξ⟫ = w 0
  rw [hgauss, hunit]; ring

/-! ## Invertibility at the boundary -/

include hG in
lemma fderiv_bncMap_boundary {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ ≤ R) (w : E3) :
    fderiv ℝ (bncMap hG hR) p w = (w - w 0 • e0) + w 0 • G p (bncNorm G p • e0) := by
  have hT : ‖(metricFlow hG hR (p 0) (bncDatum G p)).1‖ ≤ R := by
    simpa [hp0, metricFlow_zero, bncDatum, gaugeBase_zero_of p hp0] using hp
  rw [fderiv_bncMap_apply hG hR hT, bncMap_boundary hG hR p hp0]
  have hid : metricFlow hG hR (p 0) = id := by
    rw [hp0]; exact funext fun q => metricFlow_zero hG hR q
  rw [hid, fderiv_id, ContinuousLinearMap.id_apply, fderiv_bncDatum_fst hG, id]
  simp [bncDatum, gaugeBase_zero_of p hp0]

include hG in
lemma injective_fderiv_bncMap_boundary {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ ≤ R) :
    Injective (fderiv ℝ (bncMap hG hR) p) := by
  intro w w' h
  rw [← sub_eq_zero, ← map_sub] at h
  set u := w - w'
  rw [fderiv_bncMap_boundary hG hR hp0 hp] at h
  have hn : 0 < bncNorm G p := inv_pos.2 (Real.sqrt_pos.2 (inner_e0_pos hG p))
  have h0 := congrArg (fun v : E3 => ⟪e0, v⟫) h
  simp only [inner_add_right, inner_smul_right, map_smul, inner_zero_right] at h0
  rw [inner_e0 (u - u 0 • e0)] at h0
  have h1 : (u - u 0 • e0) 0 = 0 := by simp [e0_apply]
  rw [h1, zero_add] at h0
  have hu0 : u 0 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (mul_pos hn (inner_e0_pos hG p)).ne'
  rw [hu0, zero_smul, sub_zero, zero_smul, add_zero] at h
  exact sub_eq_zero.1 h

include hG in
/-- The derivative at a boundary point as a linear equivalence. -/
def bncDerivEquiv {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ ≤ R) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (bncMap hG hR) p).toLinearMap
    (injective_fderiv_bncMap_boundary hG hR hp0 hp)).toContinuousLinearEquiv

include hG in
/-- **`ψ` is a local diffeomorphism at each boundary point in the ball:** its strict derivative
there is invertible. -/
theorem hasStrictFDerivAt_bncMap {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ ≤ R) :
    HasStrictFDerivAt (bncMap hG hR) (bncDerivEquiv hG hR hp0 hp : E3 →L[ℝ] E3) p := by
  have hc : ContDiffAt ℝ 1 (bncMap hG hR) p := (contDiff_bncMap hG hR 1).contDiffAt
  have hd : HasFDerivAt (bncMap hG hR) (bncDerivEquiv hG hR hp0 hp : E3 →L[ℝ] E3) p := by
    have h := (hc.differentiableAt one_ne_zero).hasFDerivAt
    have heq : (bncDerivEquiv hG hR hp0 hp : E3 →L[ℝ] E3) = fderiv ℝ (bncMap hG hR) p :=
      ContinuousLinearMap.ext fun w => rfl
    rw [heq]; exact h
  exact hc.hasStrictFDerivAt hd one_ne_zero

/-! ## Confinement near a boundary point -/

include hG in
lemma exists_ball_confined {p : E3} (hp0 : p 0 = 0) (hp : ‖p‖ < R) :
    ∃ δ > 0, ∀ x, dist x p < δ → ∀ t ∈ uIcc 0 (x 0),
      ‖(metricFlow hG hR t (bncDatum G x)).1‖ ≤ R := by
  set Φ : E3 × ℝ → E3 := fun z => (metricFlow hG hR z.2 (bncDatum G z.1)).1
  have hΦ : Continuous Φ :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp
      (((differentiable_bncDatum hG).continuous.comp continuous_fst).prodMk continuous_snd)
  have hΦp : Φ (p, 0) = p := by
    simp [Φ, metricFlow_zero, bncDatum, gaugeBase_zero_of p hp0]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hΦ.continuousAt (R - ‖p‖) (by linarith)
  refine ⟨δ, hδ, fun x hx t ht => ?_⟩
  have ht' : |t| ≤ dist x p := by
    have h1 := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at h1
    have h2 : |x 0| ≤ dist x p := by
      rw [dist_eq_norm]
      have := PiLp.norm_apply_le (x - p) 0
      simpa [hp0, Real.norm_eq_abs] using this
    linarith
  have hz : dist ((x, t) : E3 × ℝ) (p, 0) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hx (lt_of_le_of_lt ht' hx)
  have := hball hz
  rw [hΦp, dist_eq_norm] at this
  have h3 := norm_le_norm_add_norm_sub' (Φ (x, t)) p
  change ‖Φ (x, t)‖ ≤ R
  linarith [norm_sub_rev (Φ (x, t)) p]

/-! ## Boundary normal coordinates exist -/

include hG in
/-- **Boundary normal coordinates exist.** Let `g = G⁻¹` be any smooth metric on `ℝ³` and `p` a
point of the plane `x₀ = 0` with `‖p‖ < R`. There is an open neighbourhood of `p` (the source of
`e`) on which the boundary normal chart `ψ` is a homeomorphism onto an open set, is smooth, is the
identity on the plane, and pulls `g` back to boundary normal form: `(ψ^*g)(∂₀, w) = w₀`. -/
theorem exists_boundaryNormalCoordinates {g : E3 → E3 →L[ℝ] E3}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) {p : E3} (hp0 : p 0 = 0)
    (hp : ‖p‖ < R) :
    ∃ e : OpenPartialHomeomorph E3 E3, p ∈ e.source ∧ EqOn (bncMap hG hR) e e.source ∧
      (∀ x ∈ e.source, ∀ w : E3, ⟪g (bncMap hG hR x) (fderiv ℝ (bncMap hG hR) x e0),
          fderiv ℝ (bncMap hG hR) x w⟫ = w 0) ∧
      (∀ n : ℕ, ContDiff ℝ n (bncMap hG hR)) ∧ ∀ x : E3, x 0 = 0 → bncMap hG hR x = x := by
  obtain ⟨δ, hδ, hconf⟩ := exists_ball_confined hG hR hp0 hp
  have hs := hasStrictFDerivAt_bncMap hG hR hp0 hp.le
  refine ⟨(hs.toOpenPartialHomeomorph _).restrOpen (ball p δ) isOpen_ball, ?_, ?_, ?_,
    contDiff_bncMap hG hR, bncMap_boundary hG hR⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hs.mem_toOpenPartialHomeomorph_source, mem_ball_self hδ⟩
  · intro x _; rfl
  · intro x hx w
    rw [OpenPartialHomeomorph.restrOpen_source] at hx
    exact bncMap_pullback_e0 hG hR hgG (hconf x hx.2) w

end

end MathlibExt.Analysis.Scattering.BncCoordinates3D
