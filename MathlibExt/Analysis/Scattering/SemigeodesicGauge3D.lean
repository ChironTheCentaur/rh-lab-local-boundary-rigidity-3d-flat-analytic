/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGaussBase3D

/-!
# The semigeodesic gauge for a general metric (AH104, rung 2d-4)

Rung 2c (`LocalGaugeRigidity3D`) and step 2d-2 (`QuadraticRayRigidity3D`) need `f = ψ^*g - g₀` in
the gauge `f(∂₀, ·) = 0`, `g₀ = e^{2m(x₀)}δ`. Here is the change of coordinates `ψ` for an arbitrary
smooth metric `g = G⁻¹` that equals `e^{2m(c)}δ` on the plane `x₀ = c`.

From each point `(c, y)` of the plane shoot the `g`-geodesic with initial covector
`θ₀ = e^{m(c)} e₀` (unit, normal to the plane), and put

  `ψ(x) = position at time τ(x₀) of the geodesic from (c, x'),  τ(s) = ∫_c^s e^{m}`,

`τ(s)` being the `g₀`-length of the segment of the `x₀`-line from height `c` to height `s`.

## Main results
* `gaugeMap`, `contDiff_gaugeMap`.
* `gaugeMap_pullback_e0`: **the gauge condition** `(ψ^*g)(∂₀, w) = e^{2m(x₀)} w₀ = g₀(∂₀, w)` at
  every `x` with `x₀ ≥ c` whose geodesic stays in the ball where the flow is the geodesic flow.
  Proof: `Dψ ∂₀ = e^{m(x₀)} ẋ`, unit speed gives the `∂₀∂₀` entry, and the Gauss lemma for a
  variation of the base point inside the plane (`metric_gauss_lemma_base`) the mixed entries.
* `gaugeTensor`, `gaugeTensor_zero_left`: `f = ψ^*g - g₀` has `f 0 j = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-- The unit normal `e₀` of the planes `x₀ = const`. -/
def e0 : E3 := EuclideanSpace.single 0 1

/-- The coordinate vector `e_i`. -/
def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma e0_apply (j : Fin 3) : e0 j = if j = 0 then 1 else 0 := by
  by_cases h : j = 0 <;> simp [e0, h]

@[simp] lemma e0_zero : e0 0 = 1 := by simp [e0]

lemma ev_apply (i j : Fin 3) : ev i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [ev, h]

lemma inner_e0 (w : E3) : ⟪e0, w⟫ = w 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

/-- The coordinate `x ↦ x₀` as a continuous linear map. -/
def proj0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)

@[simp] lemma proj0_apply (x : E3) : proj0 x = x 0 := rfl

/-- The foot `(c, x')` of `x` on the plane `x₀ = c`. -/
def gaugeBase (c : ℝ) (x : E3) : E3 := x - (x 0 - c) • e0

@[simp] lemma gaugeBase_zero (c : ℝ) (x : E3) : gaugeBase c x 0 = c := by
  simp [gaugeBase]

/-- The `g₀`-length `τ(s) = ∫_c^s e^{m}` of the `x₀`-segment from height `c` to height `s`. -/
def gaugeTime (m : ℝ → ℝ) (c s : ℝ) : ℝ := ∫ r in c..s, Real.exp (m r)

/-- The initial covector `θ₀ = e^{m(c)} e₀`: unit for `g = e^{2m(c)}δ` and normal to the plane. -/
def gaugeCovector (m : ℝ → ℝ) (c : ℝ) : E3 := Real.exp (m c) • e0

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The initial datum `(c, x'; θ₀)` of the geodesic through `x`. -/
def gaugeDatum (m : ℝ → ℝ) (c : ℝ) (x : E3) : P3 := (gaugeBase c x, gaugeCovector m c)

/-- **The semigeodesic gauge map** `ψ(x) = π φ_{τ(x₀)}(c, x'; θ₀)`. -/
def gaugeMap (m : ℝ → ℝ) (c : ℝ) (x : E3) : E3 :=
  (metricFlow hG hR (gaugeTime m c (x 0)) (gaugeDatum m c x)).1

/-! ## Smoothness -/

lemma hasStrictDerivAt_gaugeTime {m : ℝ → ℝ} (hm : Continuous m) (c s : ℝ) :
    HasStrictDerivAt (gaugeTime m c) (Real.exp (m s)) s :=
  (Real.continuous_exp.comp hm).integral_hasStrictDerivAt c s

lemma contDiff_gaugeTime {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (gaugeTime m c) := by
  have hd : deriv (gaugeTime m c) = fun s => Real.exp (m s) :=
    funext fun s => (hasStrictDerivAt_gaugeTime hm.continuous c s).hasDerivAt.deriv
  have hdiff : Differentiable ℝ (gaugeTime m c) := fun s =>
    (hasStrictDerivAt_gaugeTime hm.continuous c s).hasDerivAt.differentiableAt
  rcases n with _ | n
  · exact contDiff_zero.2 hdiff.continuous
  · refine (contDiff_succ_iff_deriv (n := (n : WithTop ℕ∞))).2 ⟨hdiff, by simp, ?_⟩
    rw [hd]; exact (Real.contDiff_exp.comp hm).of_le (by exact_mod_cast le_top)

lemma contDiff_gaugeBase (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaugeBase c) :=
  contDiff_id.sub ((proj0.contDiff.sub contDiff_const).smul contDiff_const)

lemma contDiff_gaugeMap {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (gaugeMap hG hR m c) := by
  have hin : ContDiff ℝ n fun x : E3 => (gaugeDatum m c x, gaugeTime m c (x 0)) :=
    (((contDiff_gaugeBase c).of_le (by exact_mod_cast le_top)).prodMk contDiff_const).prodMk
      ((contDiff_gaugeTime hm c n).comp proj0.contDiff)
  exact (contDiff_metricFlow_fst hG hR n).comp hin

/-! ## The derivative -/

/-- The derivative of `x ↦ ((c, x'; θ₀), τ(x₀))`. -/
def gaugeInDeriv (m : ℝ → ℝ) (x : E3) : E3 →L[ℝ] P3 × ℝ :=
  (((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0).prod 0).prod
    (Real.exp (m (x 0)) • proj0)

lemma gaugeInDeriv_apply (m : ℝ → ℝ) (x w : E3) :
    gaugeInDeriv m x w = ((w - w 0 • e0, 0), Real.exp (m (x 0)) * w 0) := by
  simp [gaugeInDeriv]

lemma hasFDerivAt_gaugeIn {m : ℝ → ℝ} (hm : Continuous m) (c : ℝ) (x : E3) :
    HasFDerivAt (fun x : E3 => (gaugeDatum m c x, gaugeTime m c (x 0)))
      (gaugeInDeriv m x) x := by
  have hb : HasFDerivAt (gaugeBase c)
      ((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0) x := by
    have h1 : HasFDerivAt (fun x : E3 => (x 0 - c) • e0) (proj0.smulRight e0) x := by
      have := ((proj0.hasFDerivAt (x := x)).sub_const c).smul_const e0
      refine this.congr_fderiv ?_
      ext w; simp
    exact (hasFDerivAt_id x).sub h1
  have hτ : HasFDerivAt (fun x : E3 => gaugeTime m c (x 0)) (Real.exp (m (x 0)) • proj0) x := by
    have := (hasStrictDerivAt_gaugeTime hm c (x 0)).hasDerivAt.hasFDerivAt.comp x
      proj0.hasFDerivAt
    refine this.congr_fderiv ?_
    ext w; simp [mul_comm]
  exact (hb.prodMk (hasFDerivAt_const _ x)).prodMk hτ

/-! ## The gauge condition -/

/-- `H(c, x'; θ₀) = 1/2` when `G = e^{-2m(c)} I` on the plane. -/
lemma metricHam_gaugeDatum {m : ℝ → ℝ} {c : ℝ}
    (hGc : ∀ z : E3, z 0 = c → G z = Real.exp (-2 * m c) • ContinuousLinearMap.id ℝ E3)
    (x : E3) : metricHam G (gaugeDatum m c x) = 1 / 2 := by
  have h1 : ‖e0‖ = 1 := by simp [e0]
  have h2 : Real.exp (m c) * (Real.exp (-2 * m c) * Real.exp (m c)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show m c + (-2 * m c + m c) = 0 by ring, Real.exp_zero]
  simp only [metricHam, gaugeDatum, hGc _ (gaugeBase_zero c x), gaugeCovector,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, h1]
  linear_combination h2 / 2

include hG in
/-- Moving the base point inside the plane does not change the energy: `dH(b, 0) = 0`. -/
lemma fderiv_metricHam_gaugeDatum {m : ℝ → ℝ} {c : ℝ}
    (hGc : ∀ z : E3, z 0 = c → G z = Real.exp (-2 * m c) • ContinuousLinearMap.id ℝ E3)
    (x : E3) {b : E3} (hb : b 0 = 0) :
    fderiv ℝ (metricHam G) (gaugeDatum m c x) (b, 0) = 0 := by
  have hdH : Differentiable ℝ (metricHam G) :=
    (contDiff_metricHam hG.smooth).differentiable (by simp)
  have h1 := (hdH (gaugeDatum m c x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_line (gaugeDatum m c x) (b, 0)) (by simp)
  have hconst : (fun s : ℝ => metricHam G (gaugeDatum m c x + s • ((b, 0) : P3))) =
      fun _ => (1 / 2 : ℝ) := by
    funext s
    have : gaugeDatum m c x + s • ((b, 0) : P3) = gaugeDatum m c (gaugeBase c x + s • b) := by
      simp only [gaugeDatum, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      congr 1
      simp [gaugeBase, hb]
    rw [this]; exact metricHam_gaugeDatum hGc _
  have h1' : HasDerivAt (fun s : ℝ => metricHam G (gaugeDatum m c x + s • ((b, 0) : P3)))
      (fderiv ℝ (metricHam G) (gaugeDatum m c x) (b, 0)) 0 := h1
  rw [hconst] at h1'
  exact h1'.unique (hasDerivAt_const 0 _)

/-- **The gauge condition `(ψ^*g)(∂₀, w) = e^{2m(x₀)} w₀`.** Let `g(x) ∘ G(x) = id`,
`G = e^{-2m(c)} I` on the plane `x₀ = c`, `x₀ ≥ c`, and let the geodesic from `(c, x')` stay in
`closedBall 0 R` up to time `τ(x₀)`. Then `g(ψ x)(Dψ(x) e₀, Dψ(x) w) = e^{2m(x₀)} w₀` for
all `w`. -/
theorem gaugeMap_pullback_e0 {g : E3 → E3 →L[ℝ] E3}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) {m : ℝ → ℝ}
    (hm : Continuous m) {c : ℝ}
    (hGc : ∀ z : E3, z 0 = c → G z = Real.exp (-2 * m c) • ContinuousLinearMap.id ℝ E3)
    {x : E3} (hx : c ≤ x 0)
    (hball : ∀ t ∈ Icc 0 (gaugeTime m c (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum m c x)).1‖ ≤ R) (w : E3) :
    ⟪g (gaugeMap hG hR m c x) (fderiv ℝ (gaugeMap hG hR m c) x e0),
      fderiv ℝ (gaugeMap hG hR m c) x w⟫ = Real.exp (2 * m (x 0)) * w 0 := by
  set q0 := gaugeDatum m c x
  set T := gaugeTime m c (x 0)
  set F : P3 × ℝ → E3 := fun z => (metricFlow hG hR z.2 z.1).1
  set A := fderiv ℝ F (q0, T)
  set ξ := (metricFlow hG hR T q0).2
  set y := (metricFlow hG hR T q0).1
  have hF : Differentiable ℝ F := (contDiff_metricFlow_fst hG hR 1).differentiable one_ne_zero
  have hψ : HasFDerivAt (gaugeMap hG hR m c) (A.comp (gaugeInDeriv m x)) x := by
    have h := (hF (q0, T)).hasFDerivAt.comp x (hasFDerivAt_gaugeIn hm c x)
    exact h
  have hT0 : 0 ≤ T := intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le
  have hq : metricHam G q0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_gaugeDatum hGc]; norm_num
  -- the two partials of `F`
  have hA1 : ∀ a : E3, A ((a, 0), 0) = (fderiv ℝ (metricFlow hG hR T) q0 (a, 0)).1 := fun a => by
    have hl : HasDerivAt (fun u : ℝ => ((q0 + u • ((a, 0) : P3), T) : P3 × ℝ))
        (((a, 0) : P3), (0 : ℝ)) 0 :=
      (hasDerivAt_line q0 (a, 0)).prodMk (hasDerivAt_const 0 T)
    have h1 := (hF (q0, T)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 := ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp q0
      (differentiableAt_metricFlow hG hR T q0).hasFDerivAt).comp_hasDerivAt_of_eq 0
        (hasDerivAt_line q0 (a, 0)) (by simp)
    exact h1.unique h2
  have hA2 : ∀ r : ℝ, A (0, r) = r • G y ξ := fun r => by
    have hl : HasDerivAt (fun u : ℝ => ((q0, T + u * r) : P3 × ℝ)) ((0 : P3), r) 0 :=
      (hasDerivAt_const 0 q0).prodMk (((hasDerivAt_id (0 : ℝ)).mul_const r).const_add T
        |>.congr_deriv (by simp))
    have h1 := (hF (q0, T)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hv := metricFlow_velocity hG hR hq (t := T) (hball T ⟨hT0, le_rfl⟩)
    have hg : HasDerivAt (fun u : ℝ => T + u * r) r 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add T |>.congr_deriv (by simp)
    have h2 := hv.scomp_of_eq 0 hg (by simp)
    exact h1.unique h2
  have hDψ : ∀ w : E3, fderiv ℝ (gaugeMap hG hR m c) x w =
      (fderiv ℝ (metricFlow hG hR T) q0 (w - w 0 • e0, 0)).1 +
        (Real.exp (m (x 0)) * w 0) • G y ξ := fun w => by
    rw [hψ.fderiv, ContinuousLinearMap.comp_apply, gaugeInDeriv_apply]
    have hsplit : (((w - w 0 • e0, 0), Real.exp (m (x 0)) * w 0) : P3 × ℝ) =
        ((w - w 0 • e0, 0), 0) + (0, Real.exp (m (x 0)) * w 0) := by ext <;> simp
    rw [hsplit, map_add, hA1, hA2]
  have hψx : gaugeMap hG hR m c x = y := rfl
  -- `g(y) (G y ξ) = ξ`
  have hgξ : g y (G y ξ) = ξ := by
    have := congrArg (fun L : E3 →L[ℝ] E3 => L ξ) (hgG y)
    simpa using this
  -- unit speed and the Gauss lemma
  have hunit : ⟪ξ, G y ξ⟫ = 1 := by
    rw [real_inner_comm]; exact metricFlow_unitSpeed hG hR (metricHam_gaugeDatum hGc x) T
  have hb0 : (w - w 0 • e0) 0 = 0 := by simp
  have hgauss := metric_gauss_lemma_base hG hR (v := ((w - w 0 • e0, 0) : P3)) hq hball T
    ⟨hT0, le_rfl⟩
  rw [fderiv_metricHam_gaugeDatum hG hGc x hb0, mul_zero, add_zero] at hgauss
  have hθ : ⟪q0.2, w - w 0 • e0⟫ = 0 := by
    simp only [q0, gaugeDatum, gaugeCovector, inner_smul_left, RCLike.conj_to_real, inner_e0, hb0,
      mul_zero]
  rw [hθ] at hgauss
  have he0 : fderiv ℝ (gaugeMap hG hR m c) x e0 = Real.exp (m (x 0)) • G y ξ := by
    rw [hDψ]; simp [show ((0 : E3), (0 : E3)) = (0 : P3) from rfl]
  rw [hψx, he0, hDψ, map_smul, hgξ, inner_smul_left, inner_add_right, inner_smul_right, hgauss,
    hunit, RCLike.conj_to_real]
  rw [show (2 : ℝ) * m (x 0) = m (x 0) + m (x 0) by ring, Real.exp_add]
  ring

/-! ## The gauged tensor -/

/-- The pulled-back metric `(ψ^*g)_{ij}(x) = g(ψ x)(Dψ e_i, Dψ e_j)`. -/
def gaugePullback (g : E3 → E3 →L[ℝ] E3) (m : ℝ → ℝ) (c : ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  ⟪g (gaugeMap hG hR m c x) (fderiv ℝ (gaugeMap hG hR m c) x (ev i)),
    fderiv ℝ (gaugeMap hG hR m c) x (ev j)⟫

/-- The gauged perturbation `f = ψ^*g - e^{2m(x₀)}δ`. -/
def gaugeTensor (g : E3 → E3 →L[ℝ] E3) (m : ℝ → ℝ) (c : ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  gaugePullback hG hR g m c i j x - (if i = j then Real.exp (2 * m (x 0)) else 0)

/-- **`f(∂₀, ·) = 0`.** The gauged perturbation satisfies the gauge of rung 2c wherever the
geodesic from the plane stays in the ball (in particular on `closedBall 0 R'` for a suitable
`R`, see the confinement lemmas). -/
theorem gaugeTensor_zero_left {g : E3 → E3 →L[ℝ] E3}
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) {m : ℝ → ℝ}
    (hm : Continuous m) {c : ℝ}
    (hGc : ∀ z : E3, z 0 = c → G z = Real.exp (-2 * m c) • ContinuousLinearMap.id ℝ E3)
    {x : E3} (hx : c ≤ x 0)
    (hball : ∀ t ∈ Icc 0 (gaugeTime m c (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum m c x)).1‖ ≤ R) (j : Fin 3) :
    gaugeTensor hG hR g m c 0 j x = 0 := by
  have h := gaugeMap_pullback_e0 hG hR hgG hm hGc hx hball (ev j)
  have he : ev 0 = e0 := rfl
  simp only [gaugeTensor, gaugePullback, he, h, ev_apply]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [Ne.symm hj]

/-! ## Where the metric is the background, the gauge is the identity -/

/-- The background cometric `e^{-2m(x₀)} I` of `g₀ = e^{2m(x₀)}δ`. -/
def heightCometric (m : ℝ → ℝ) : E3 → E3 →L[ℝ] E3 := conformalCometric (fun x : E3 => m (x 0))

/-- The point of the `x₀`-line through the foot of `x` at height `s`. -/
def linePoint (c : ℝ) (x : E3) (s : ℝ) : E3 := gaugeBase c x + (s - c) • e0

/-- The `g₀`-unit datum of that line at height `s`, covector `e^{m(s)} e₀`. -/
def lineDatum (m : ℝ → ℝ) (c : ℝ) (x : E3) (s : ℝ) : P3 :=
  (linePoint c x s, Real.exp (m s) • e0)

@[simp] lemma linePoint_zero (c : ℝ) (x : E3) (s : ℝ) : linePoint c x s 0 = s := by
  simp [linePoint]

lemma linePoint_self (c : ℝ) (x : E3) : linePoint c x (x 0) = x := by
  simp [linePoint, gaugeBase]

lemma lineDatum_start (m : ℝ → ℝ) (c : ℝ) (x : E3) : lineDatum m c x c = gaugeDatum m c x := by
  simp [lineDatum, linePoint, gaugeDatum, gaugeCovector]

lemma gradient_height {m : ℝ → ℝ} (hm : Differentiable ℝ m) (x : E3) :
    gradient (fun x : E3 => m (x 0)) x = deriv m (x 0) • e0 := by
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_gradient, real_inner_smul_left, inner_e0]
  have h : HasFDerivAt (fun x : E3 => m (x 0)) ((fderiv ℝ m (x 0)).comp proj0) x :=
    (hm (x 0)).hasFDerivAt.comp x proj0.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, proj0_apply]
  have h1 := (fderiv ℝ m (x 0)).map_smul (a 0) 1
  simp only [smul_eq_mul, mul_one] at h1
  rw [h1, fderiv_apply_one_eq_deriv]; ring

lemma contDiff_height {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => m (x 0)) := hm.comp proj0.contDiff

lemma isCometric_height {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) :
    IsCometric (heightCometric m) := isCometric_conformal (contDiff_height hm)

/-- **The `x₀`-lines are `g₀`-geodesics:** the Hamiltonian field of `g₀` at the line datum. -/
lemma hamField_height_lineDatum {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (c : ℝ) (x : E3)
    (s : ℝ) :
    hamField (metricHam (heightCometric m)) (lineDatum m c x s) =
      (Real.exp (-m s) • e0, deriv m s • e0) := by
  have hdm : Differentiable ℝ m := hm.differentiable (by simp)
  have hn : ‖Real.exp (m s) • e0‖ ^ 2 = Real.exp (2 * m s) := by
    rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]; push_cast; ring_nf
  have hmom := momGrad_metricHam (isCometric_height hm) (lineDatum m c x s)
  have hpos := posGrad_conformal (contDiff_height hm) (lineDatum m c x s)
  simp only [heightCometric] at hmom ⊢
  rw [hamField, hmom, hpos]
  have e1 : Real.exp (-2 * m s) * Real.exp (m s) = Real.exp (-m s) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-2 * m s) * Real.exp (2 * m s) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [lineDatum, conformalCometric, linePoint_zero, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, gradient_height hdm, hn, e1, e2]
  simp

/-- Where `G` agrees with the background near the point, so do the Hamiltonian fields. -/
lemma hamField_eq_of_eventuallyEq {G G' : E3 → E3 →L[ℝ] E3} {q : P3} (h : G =ᶠ[𝓝 q.1] G') :
    hamField (metricHam G) q = hamField (metricHam G') q := by
  have hH : metricHam G =ᶠ[𝓝 q] metricHam G' := by
    have h' : (fun z : P3 => G z.1) =ᶠ[𝓝 q] fun z : P3 => G' z.1 :=
      (continuous_fst.tendsto q).eventually h
    filter_upwards [h'] with z hz
    simp [metricHam, hz]
  simp only [hamField, momGrad, posGrad, hH.fderiv_eq]

lemma metricHam_lineDatum {m : ℝ → ℝ} {G : E3 → E3 →L[ℝ] E3} {c : ℝ} {x : E3} {s : ℝ}
    (h : G (linePoint c x s) = heightCometric m (linePoint c x s)) :
    metricHam G (lineDatum m c x s) = 1 / 2 := by
  have hn : ‖Real.exp (m s) • e0‖ ^ 2 = Real.exp (2 * m s) := by
    rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]; push_cast; ring_nf
  rw [metricHam, lineDatum]
  simp only [h, heightCometric, conformalCometric, linePoint_zero, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  rw [← Real.exp_add]; ring_nf; simp

/-- **Along a segment of the line where `g = g₀`, the `g`-geodesic is the line.** If the datum
`q` is the line datum at height `s₁`, and `G = e^{-2m(x₀)} I` near the line for heights in
`[s₁, s₂]`, inside `closedBall 0 R`, then `φ_{τ(s₂) - τ(s₁)} q` is the line datum at `s₂`. -/
theorem metricFlow_lineDatum {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {c : ℝ} {x : E3}
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hloc : ∀ s ∈ Icc s₁ s₂, G =ᶠ[𝓝 (linePoint c x s)] heightCometric m)
    (hball : ∀ s ∈ Icc s₁ s₂, ‖linePoint c x s‖ ≤ R) :
    metricFlow hG hR (gaugeTime m c s₂ - gaugeTime m c s₁) (lineDatum m c x s₁) =
      lineDatum m c x s₂ := by
  set q := lineDatum m c x s₁
  set W := hamCutoffField (metricHam G) hR
  have hH := contDiff_metricHam hG.smooth
  have hc := isCoerciveOn_metricHam hG R
  obtain ⟨-, K, -, hK⟩ := hamCutoffField_bounds hH hR hc
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := s₁) (b := s₂)).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hm.continuous).continuousOn
  set v : ℝ → P3 → P3 := fun s z => Real.exp (m s) • W z
  set Bn : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hv : ∀ s ∈ Ico s₁ s₂, LipschitzOnWith (Bn * K) (v s) univ := fun s hs => by
    refine (LipschitzWith.weaken ((lipschitzWith_smul (Real.exp (m s))).comp hK) ?_).lipschitzOnWith
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have := hB s (Ico_subset_Icc_self hs)
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnNorm, Bn]
    exact this.trans (le_max_left _ _)
  have hτ : ∀ s, HasDerivAt (gaugeTime m c) (Real.exp (m s)) s := fun s =>
    (hasStrictDerivAt_gaugeTime hm.continuous c s).hasDerivAt
  set f : ℝ → P3 := fun s => metricFlow hG hR (gaugeTime m c s - gaugeTime m c s₁) q
  set g : ℝ → P3 := fun s => lineDatum m c x s
  have hf' : ∀ s, HasDerivAt f (v s (f s)) s := fun s => by
    have h1 := hamFlow_hasDerivAt hH hR hc q (gaugeTime m c s - gaugeTime m c s₁)
    have h2 := (hτ s).sub_const (gaugeTime m c s₁)
    exact h1.scomp s h2
  have hdm : Differentiable ℝ m := hm.differentiable (by simp)
  have hg' : ∀ s ∈ Icc s₁ s₂, HasDerivAt g (v s (g s)) s := fun s hs => by
    have hl : HasDerivAt (fun s => linePoint c x s) e0 s := by
      have := ((hasDerivAt_id s).sub_const c).smul_const e0 |>.const_add (gaugeBase c x)
      simpa [linePoint] using this
    have hξ : HasDerivAt (fun s => Real.exp (m s) • e0) ((Real.exp (m s) * deriv m s) • e0) s :=
      ((hdm s).hasDerivAt.exp).smul_const e0
    have hd := hl.prodMk hξ
    have hGpt : G (linePoint c x s) = heightCometric m (linePoint c x s) := (hloc s hs).eq_of_nhds
    have hWv : W (g s) = hamField (metricHam (heightCometric m)) (lineDatum m c x s) := by
      rw [show W (g s) = hamField (metricHam G) (g s) from
        hamCutoffField_eq_field _ hR (hball s hs)
          (by rw [metricHam_lineDatum hGpt]; norm_num)]
      exact hamField_eq_of_eventuallyEq (hloc s hs)
    refine hd.congr_deriv ?_
    simp only [v, hWv, hamField_height_lineDatum hm, Prod.smul_mk, smul_smul]
    congr 1
    · rw [← Real.exp_add]; simp
  have heq := ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => univ) (K := Bn * K)
    (a := s₁) (b := s₂) (f := f) (g := g) hv
    (fun s _ => (hf' s).continuousAt.continuousWithinAt)
    (fun s _ => (hf' s).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun s hs => (hg' s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp [f, g, q, metricFlow_zero])
  exact heq ⟨hs, le_rfl⟩

/-- **Below or beside the perturbation the gauge is the identity.** If `G = g₀⁻¹` near the
`x₀`-segment from the plane up to `x`, inside `closedBall 0 R`, then `ψ(x) = x` (and the datum is
the line datum). -/
theorem gaugeMap_eq_self_of_segment {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {c : ℝ} {x : E3}
    (hx : c ≤ x 0)
    (hloc : ∀ s ∈ Icc c (x 0), G =ᶠ[𝓝 (linePoint c x s)] heightCometric m)
    (hball : ∀ s ∈ Icc c (x 0), ‖linePoint c x s‖ ≤ R) :
    metricFlow hG hR (gaugeTime m c (x 0)) (gaugeDatum m c x) = lineDatum m c x (x 0) ∧
      gaugeMap hG hR m c x = x := by
  have h := metricFlow_lineDatum hG hR hm hx hloc hball
  rw [show gaugeTime m c c = 0 by simp [gaugeTime], sub_zero, lineDatum_start] at h
  refine ⟨h, ?_⟩
  rw [gaugeMap, h, lineDatum, linePoint_self]

/-- The flow at a fixed time is injective. -/
lemma metricFlow_injective (t : ℝ) : Injective (metricFlow hG hR t) := fun a b h => by
  have := congrArg (metricFlow hG hR (-t)) h
  rwa [← metricFlow_add, ← metricFlow_add, neg_add_cancel, metricFlow_zero,
    metricFlow_zero] at this

/-- **The vertical lens condition** at height `b`: the `g`-geodesic shot from the foot of `x`
reaches height `b` exactly as the `g₀`-line does: same point, same covector, same time `τ(b)`.
This is the scattering relation and travel time restricted to the vertical family. -/
def VerticalLensAgree (m : ℝ → ℝ) (c b : ℝ) (x : E3) : Prop :=
  metricFlow hG hR (gaugeTime m c b) (gaugeDatum m c x) = lineDatum m c x b

/-- **Above the perturbation the gauge is the identity, given the vertical lens condition.** If
the line through `x` has `G = g₀⁻¹` near it for heights in `[x₀, b]` and the lens condition
holds at `b`, then `ψ(x) = x`. -/
theorem gaugeMap_eq_self_of_lens {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {c b : ℝ} {x : E3}
    (hxb : x 0 ≤ b) (hlens : VerticalLensAgree hG hR m c b x)
    (hloc : ∀ s ∈ Icc (x 0) b, G =ᶠ[𝓝 (linePoint c x s)] heightCometric m)
    (hball : ∀ s ∈ Icc (x 0) b, ‖linePoint c x s‖ ≤ R) :
    metricFlow hG hR (gaugeTime m c (x 0)) (gaugeDatum m c x) = lineDatum m c x (x 0) ∧
      gaugeMap hG hR m c x = x := by
  have h := metricFlow_lineDatum hG hR hm hxb hloc hball
  have h2 : metricFlow hG hR (gaugeTime m c b - gaugeTime m c (x 0))
      (metricFlow hG hR (gaugeTime m c (x 0)) (gaugeDatum m c x)) = lineDatum m c x b := by
    rw [← metricFlow_add, sub_add_cancel]; exact hlens
  have h3 := metricFlow_injective hG hR _ (h2.trans h.symm)
  refine ⟨h3, ?_⟩
  rw [gaugeMap, h3, lineDatum, linePoint_self]

/-- **Off a vertically convex perturbation region the gauge is the identity.** Let `G = g₀⁻¹`
off a closed set `K₀` that meets every `x₀`-line in a segment (`hvc`), let the column
`c ≤ x₀ ≤ b` over the foot of `x` lie in `closedBall 0 R`, and let the vertical lens condition hold
at `b`. Then `ψ(x) = x` for every `x ∉ K₀` with `c ≤ x₀ ≤ b`. -/
theorem gaugeMap_eq_self {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {c b : ℝ} {K₀ : Set E3}
    (hK₀ : IsClosed K₀) (hGK : ∀ z ∉ K₀, G z = heightCometric m z)
    (hvc : ∀ x : E3, ∀ s₁ s₂ s, s₁ ≤ s → s ≤ s₂ → linePoint c x s₁ ∈ K₀ → linePoint c x s₂ ∈ K₀ →
      linePoint c x s ∈ K₀)
    {x : E3} (hx : x ∉ K₀) (hcx : c ≤ x 0) (hxb : x 0 ≤ b)
    (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) (hlens : VerticalLensAgree hG hR m c b x) :
    gaugeMap hG hR m c x = x := by
  have hev : ∀ z ∉ K₀, G =ᶠ[𝓝 z] heightCometric m := fun z hz => by
    filter_upwards [hK₀.isOpen_compl.mem_nhds hz] with w hw using hGK w hw
  by_cases hbelow : ∃ s ∈ Icc c (x 0), linePoint c x s ∈ K₀
  · -- then the part above `x` misses `K₀`
    obtain ⟨s₁, hs₁, hK1⟩ := hbelow
    refine (gaugeMap_eq_self_of_lens hG hR hm hxb hlens (fun s hs => hev _ ?_)
      (fun s hs => hball s ⟨hcx.trans hs.1, hs.2⟩)).2
    intro hK2
    exact hx (by
      have := hvc x s₁ s (x 0) hs₁.2 hs.1 hK1 hK2
      rwa [linePoint_self] at this)
  · push Not at hbelow
    exact (gaugeMap_eq_self_of_segment hG hR hm hcx (fun s hs => hev _ (hbelow s hs))
      (fun s hs => hball s ⟨hs.1, hs.2.trans hxb⟩)).2

end

end MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
