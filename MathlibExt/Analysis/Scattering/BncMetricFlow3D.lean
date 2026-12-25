/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSmallBall3D
public import MathlibExt.Analysis.Scattering.BncDistanceTransport3D

/-!
# Boundary normal geodesics are geodesics of the general metric flow (BR2 J9b)

`BncChordReparam` writes the geodesics of a metric in boundary normal form
`g = dx₀² + ⟪H(x', x₀) ·, ·⟫` as solutions of a velocity system (`IsGeodesicOn H`, state
`(x', ẋ', x₀, ẋ₀)`); `MetricGeodesicFlow3D` writes geodesics of any smooth cometric `G` as the
Hamiltonian flow `metricFlow` on `(x, ξ)`. This file links the two.

* `hamilton_of_eulerLagrange` (any dimension, any smooth metric `g` with inverse `G`): a curve whose
  momentum `ξ = g(x) ẋ` satisfies the Euler–Lagrange equation `⟪ξ̇, a⟫ = ½ ⟪ẋ, ∂_a g(x) ẋ⟫` solves
  Hamilton's equations of `½ ⟪ξ, G(x) ξ⟫`. The proof differentiates `g G = id`, so no derivative of
  an inverse is computed.
* `bncG H`, `bncCometric H`: the metric and cometric of `dx₀² + ⟪H ·, ·⟫` as operator fields on
  `ℝ³` (normal coordinate first); `isCometric_bncCometric`, `bncG_comp_bncCometric`,
  `quadF_clmMetric_bncG` (the matrix of `bncG H` has the quadratic form of `bncMat H`),
  `bncMat_mulVec_bncCometric` (the inverse-matrix identity that
  `metricPolarCalib_le_riemCurveLen` takes).
* `hamilton_of_isGeodesicOn`: a solution `γ` of `IsGeodesicOn H γ S`, read as position
  `(x₀, x')` and momentum `(ẋ₀, H ẋ')`, solves Hamilton's equations of `bncCometric H` at every
  time of `[0, S]`. The tangential Euler–Lagrange equation is `geoA_spec`; the normal one is
  `geoP`.

Identifying such a curve with `metricFlow` itself (energy normalisation and uniqueness) is the
next piece.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncMetricFlow3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/-! ## Euler–Lagrange implies Hamilton, for a general metric -/

section Lagrange

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)

include hG in
lemma hasDerivAt_metricHam_line (x a ξ : Ed d) :
    HasDerivAt (fun s : ℝ => metricHam G (x + s • a, ξ)) (1 / 2 * ⟪ξ, fderiv ℝ G x a ξ⟫) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hGl : HasDerivAt (fun s : ℝ => G (x + s • a)) (fderiv ℝ G x a) 0 :=
    ((hG.smooth.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := ((hasDerivAt_const (0 : ℝ) ξ).inner ℝ
    (hGl.clm_apply (hasDerivAt_const (0 : ℝ) ξ))).const_mul
    (1 / 2 : ℝ)
  convert h using 1
  · funext s; simp [metricHam]
  · simp

include hG in
/-- The position gradient of `½ ⟪ξ, G(x) ξ⟫`. -/
lemma inner_posGrad_metricHam (q : Phase d) (a : Ed d) :
    ⟪posGrad (metricHam G) q, a⟫ = 1 / 2 * ⟪q.2, fderiv ℝ G q.1 a q.2⟫ := by
  rw [inner_posGrad]
  have hline : HasDerivAt (fun s : ℝ => q + s • ((a, 0) : Phase d)) ((a, 0) : Phase d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, 0) : Phase d)).const_add q
  have h1 := ((contDiff_metricHam hG.smooth).differentiable (by simp) q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • ((a, 0) : Phase d) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  have h2 := hasDerivAt_metricHam_line hG q.1 a q.2
  have he : (fun s : ℝ => metricHam G (q + s • ((a, 0) : Phase d))) =
      fun s : ℝ => metricHam G (q.1 + s • a, q.2) := by
    funext s; rcases q with ⟨q1, q2⟩; simp
  simp only [zero_smul, add_zero, Function.comp_def] at h1
  rw [he] at h1
  exact h1.unique h2

variable {g : Ed d → Ed d →L[ℝ] Ed d}

include hG in
/-- Differentiating `g G = id`: `∂_a G = -G (∂_a g) G`. -/
lemma fderiv_cometric_eq (hg : Differentiable ℝ g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d))
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ (Ed d)) (x a : Ed d) :
    fderiv ℝ G x a = -((G x).comp ((fderiv ℝ g x a).comp (G x))) := by
  have hl : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hGl : HasDerivAt (fun s : ℝ => G (x + s • a)) (fderiv ℝ G x a) 0 :=
    ((hG.smooth.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hgl : HasDerivAt (fun s : ℝ => g (x + s • a)) (fderiv ℝ g x a) 0 :=
    (hg x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hp := hgl.clm_comp hGl
  have hc : (fun s : ℝ => (g (x + s • a)).comp (G (x + s • a))) =
      fun _ => ContinuousLinearMap.id ℝ (Ed d) := by
    funext s; exact hgG _
  rw [hc] at hp
  have h0 := (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ (Ed d))).unique hp
  simp only [zero_smul, add_zero] at h0
  -- `0 = ∂g ∘ G + g ∘ ∂G`; compose with `G` on the left
  have h1 := congrArg (fun L => (G x).comp L) h0
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_add] at h1
  rw [show (G x).comp ((g x).comp (fderiv ℝ G x a)) = fderiv ℝ G x a by
    rw [← ContinuousLinearMap.comp_assoc, hGg x, ContinuousLinearMap.id_comp]] at h1
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa only [ContinuousLinearMap.comp_assoc] using h1.symm

include hG in
/-- **Euler–Lagrange ⇒ Hamilton.** If `g` is a smooth metric with inverse `G`, the curve `x` has
velocity `v`, and its momentum `ξ = g(x) v` has derivative `η` with
`⟪η, a⟫ = ½ ⟪v, ∂_a g(x) v⟫` for all `a`, then `(x, ξ)` solves Hamilton's equations of
`½ ⟪ξ, G(x) ξ⟫` at `t`. -/
theorem hamilton_of_eulerLagrange (hg : Differentiable ℝ g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d))
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ (Ed d))
    {x ξ : ℝ → Ed d} {t : ℝ} {v η : Ed d} (hx : HasDerivAt x v t) (hξ : HasDerivAt ξ η t)
    (hξt : ξ t = g (x t) v) (hEL : ∀ a, ⟪η, a⟫ = 1 / 2 * ⟪v, fderiv ℝ g (x t) a v⟫) :
    HasDerivAt (fun s => (x s, ξ s)) (hamField (metricHam G) (x t, ξ t)) t := by
  have hv : G (x t) (ξ t) = v := by
    rw [hξt]; exact congrArg (fun L : Ed d →L[ℝ] Ed d => L v) (hGg (x t))
  have hη : η = -posGrad (metricHam G) (x t, ξ t) := by
    refine ext_inner_right ℝ fun a => ?_
    rw [inner_neg_left, inner_posGrad_metricHam hG, fderiv_cometric_eq hG hg hgG hGg]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right]
    rw [← hG.symm, hv, hEL]
    ring
  have hm : momGrad (metricHam G) (x t, ξ t) = v := by rw [momGrad_metricHam hG]; exact hv
  simp only [hamField, hm, ← hη]
  exact hx.prodMk hξ

end Lagrange

/-! ## The metric and cometric of a boundary normal form -/

section Bnc

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncChordReparam
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-- The standard basis of `ℝ³`. -/
noncomputable def e3 (i : Fin 3) : Ed 3 := EuclideanSpace.single i 1

/-- The tangential projection `u ↦ (u₁, u₂)` as a continuous linear map. -/
noncomputable def tanL : Ed 3 →L[ℝ] V2 :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (e2 0) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (e2 1)

/-- The tangential embedding `w ↦ (0, w₀, w₁)` as a continuous linear map. -/
noncomputable def embT : V2 →L[ℝ] Ed 3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e3 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (e3 2)

/-- The normal part `u ↦ (u₀, 0, 0)`. -/
noncomputable def norL : Ed 3 →L[ℝ] Ed 3 := (EuclideanSpace.proj (0 : Fin 3)).smulRight (e3 0)

@[simp] lemma tanL_apply (u : Ed 3) : tanL u = tanPart u := by
  rw [tanPart_eq]; simp [tanL]

@[simp] lemma embT_apply (w : V2) : embT w = emb w 0 := by
  ext i; fin_cases i <;> simp [embT, emb, e3]

@[simp] lemma norL_apply (u : Ed 3) : norL u = emb 0 (u 0) := by
  ext i; fin_cases i <;> simp [norL, emb, e3]

lemma split3 (u : Ed 3) : u = emb 0 (u 0) + emb (tanPart u) 0 := by
  ext i; fin_cases i <;> simp [emb, tanPart]

lemma inner_emb (a b : V2) (x y : ℝ) : ⟪emb a x, emb b y⟫ = x * y + ⟪a, b⟫ := by
  simp [emb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]
  ring

lemma inner_emb_left (a : V2) (x : ℝ) (w : Ed 3) : ⟪emb a x, w⟫ = x * w 0 + ⟪a, tanPart w⟫ := by
  conv_lhs => rw [split3 w]
  rw [inner_add_right, inner_emb, inner_emb]; simp

lemma inner_emb_right (u : Ed 3) (b : V2) (y : ℝ) : ⟪u, emb b y⟫ = u 0 * y + ⟪tanPart u, b⟫ := by
  rw [real_inner_comm, inner_emb_left, real_inner_comm, mul_comm]

lemma contDiff_tanPart_fst : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => (tanPart x, x 0)) := by
  have := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞)) tanL).prodMk
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (EuclideanSpace.proj (0 : Fin 3)))
  simpa using this

/-- The metric `dx₀² + ⟪H(x', x₀) ·, ·⟫` as an operator field on `ℝ³`. -/
noncomputable def bncG (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x : Ed 3) : Ed 3 →L[ℝ] Ed 3 :=
  norL + embT ∘L H (tanPart x) (x 0) ∘L tanL

/-- Its cometric: the normal block `1` and the inverse of the tangential block. -/
noncomputable def bncCometric (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x : Ed 3) : Ed 3 →L[ℝ] Ed 3 :=
  norL + embT ∘L Ring.inverse (H (tanPart x) (x 0)) ∘L tanL

lemma bncG_apply (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x u : Ed 3) :
    bncG H x u = emb (H (tanPart x) (x 0) (tanPart u)) (u 0) := by
  rw [split3 (emb _ _)]; simp [bncG]

lemma bncCometric_apply (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x u : Ed 3) :
    bncCometric H x u = emb (Ring.inverse (H (tanPart x) (x 0)) (tanPart u)) (u 0) := by
  rw [split3 (emb _ _)]; simp [bncCometric]

variable {H : V2 → ℝ → (V2 →L[ℝ] V2)}

lemma bncG_comp_bncCometric (hH : IsBncMetric H) (x : Ed 3) :
    (bncG H x).comp (bncCometric H x) = ContinuousLinearMap.id ℝ (Ed 3) := by
  ext1 u
  rw [comp_apply, bncCometric_apply, bncG_apply, tanPart_emb, emb_zero,
    inverse_apply_self (hH.isUnit _ _), id_apply, emb_tanPart]

lemma bncCometric_comp_bncG (hH : IsBncMetric H) (x : Ed 3) :
    (bncCometric H x).comp (bncG H x) = ContinuousLinearMap.id ℝ (Ed 3) := by
  ext1 u
  rw [comp_apply, bncCometric_apply, bncG_apply, tanPart_emb, emb_zero,
    inverse_self_apply (hH.isUnit _ _), id_apply, emb_tanPart]

lemma contDiff_bncG (hH : IsBncMetric H) : ContDiff ℝ (⊤ : ℕ∞) (bncG H) := by
  have hHx : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => H (tanPart x) (x 0)) :=
    hH.smooth.comp contDiff_tanPart_fst
  exact contDiff_const.add (contDiff_const.clm_comp (hHx.clm_comp contDiff_const))

lemma isCometric_bncCometric (hH : IsBncMetric H) : IsCometric (bncCometric H) where
  smooth := by
    have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => Ring.inverse (H (tanPart x) (x 0))) :=
      (contDiff_inverse hH).comp contDiff_tanPart_fst
    exact contDiff_const.add (contDiff_const.clm_comp (hI.clm_comp contDiff_const))
  symm x u w := by
    rw [bncCometric_apply, bncCometric_apply, inner_emb_left, inner_emb_right]
    set T := H (tanPart x) (x 0)
    have hT := hH.isUnit (tanPart x) (x 0)
    congr 1
    conv_lhs => rw [← inverse_apply_self hT (tanPart w)]
    conv_rhs => rw [← inverse_apply_self hT (tanPart u)]
    rw [hH.symm, real_inner_comm]
  pos x u hu := by
    rw [bncCometric_apply, inner_emb_right]
    set T := H (tanPart x) (x 0)
    have hT := hH.isUnit (tanPart x) (x 0)
    set y := Ring.inverse T (tanPart u)
    have hy : tanPart u = T y := (inverse_apply_self hT _).symm
    by_cases ht : tanPart u = 0
    · have h0 : u 0 ≠ 0 := by
        intro h0; apply hu; rw [split3 u, h0, ht]; ext i; fin_cases i <;> simp [emb]
      have : y = 0 := by simp [y, ht]
      rw [this, ht, inner_zero_left, add_zero]; exact mul_self_pos.mpr h0
    · have hy0 : y ≠ 0 := by intro h; apply ht; rw [hy, h, map_zero]
      have h1 : 0 < ⟪T y, y⟫ := hH.pos (tanPart x) (x 0) y hy0
      rw [hy]
      nlinarith [mul_self_nonneg (u 0)]

lemma quadF_clmMetric_bncG (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x u : Ed 3) :
    quadF (clmMetric (bncG H)) x u = quadF (bncMat H) x u := by
  rw [quadF_clmMetric, quadF_bncMat, bncG_apply, inner_emb_left, real_inner_comm]; ring

/-! ## Boundary normal geodesics solve Hamilton's equations of `bncCometric` -/

lemma emb_eq (a : V2) (x : ℝ) : emb a x = embT a + x • e3 0 := by
  rw [embT_apply]; ext i; fin_cases i <;> simp [emb, e3]

lemma hasDerivAt_emb {a : ℝ → V2} {x : ℝ → ℝ} {a' : V2} {x' t : ℝ} (ha : HasDerivAt a a' t)
    (hx : HasDerivAt x x' t) : HasDerivAt (fun s => emb (a s) (x s)) (emb a' x') t := by
  simp_rw [emb_eq]
  exact (embT.hasFDerivAt.comp_hasDerivAt t ha).add (hx.smul_const _)

lemma fderiv_unc2_apply (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a : V2) (x : ℝ) (c : V2) (r : ℝ) :
    fderiv ℝ (MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H) (a, x) (c, r) =
      dTan H a x c + r • dNor H a x := by
  have hc : ((c, r) : V2 × ℝ) = (c, 0) + r • ((0 : V2), (1 : ℝ)) := by ext <;> simp
  rw [hc, map_add, map_smul]
  simp [dTan, dNor, MathlibExt.Analysis.Calculus.HadamardDivision.normalDeriv]

lemma fderiv_bncG (hH : IsBncMetric H) (x a : Ed 3) :
    fderiv ℝ (bncG H) x a =
      embT ∘L (dTan H (tanPart x) (x 0) (tanPart a) + a 0 • dNor H (tanPart x) (x 0)) ∘L tanL := by
  have hl : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have h1 : HasDerivAt (fun s : ℝ => bncG H (x + s • a)) (fderiv ℝ (bncG H) x a) 0 :=
    ((contDiff_bncG hH).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have hp : HasDerivAt (fun s : ℝ => (tanPart (x + s • a), (x + s • a) 0)) (tanPart a, a 0) 0 := by
    have := (tanL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).prodMk
      ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
    simpa using this
  have hU : HasDerivAt (fun s : ℝ => MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H
      (tanPart (x + s • a), (x + s • a) 0))
      (fderiv ℝ (MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H) (tanPart x, x 0) (tanPart a, a 0))
      0 :=
    (hH.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have h2 : HasDerivAt (fun s : ℝ => bncG H (x + s • a))
      (embT ∘L (fderiv ℝ (MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H) (tanPart x, x 0)
        (tanPart a, a 0)) ∘L tanL) 0 := by
    have h3 := (hasDerivAt_const (0 : ℝ) embT).clm_comp
      (hU.clm_comp (hasDerivAt_const (0 : ℝ) tanL))
    simpa [bncG, MathlibExt.Analysis.ODE.BncGeodesicField.unc2] using h3
  rw [h1.unique h2, fderiv_unc2_apply]

/-- Position, velocity and momentum `ξ = g(x) ẋ` in `ℝ³` of a boundary normal geodesic state
`(x', ẋ', x₀, ẋ₀)`. -/
def bncPos (X : V2 × V2 × ℝ × ℝ) : Ed 3 := emb X.1 X.2.2.1

/-- The velocity `(ẋ₀, ẋ')` in `ℝ³`. -/
def bncVel (X : V2 × V2 × ℝ × ℝ) : Ed 3 := emb X.2.1 X.2.2.2

/-- The momentum `g(x) ẋ = (ẋ₀, H(x) ẋ')`. -/
noncomputable def bncMom (H : V2 → ℝ → (V2 →L[ℝ] V2)) (X : V2 × V2 × ℝ × ℝ) : Ed 3 :=
  emb (H X.1 X.2.2.1 X.2.1) X.2.2.2

lemma bncMom_eq (H : V2 → ℝ → (V2 →L[ℝ] V2)) (X : V2 × V2 × ℝ × ℝ) :
    bncMom H X = bncG H (bncPos X) (bncVel X) := by
  simp [bncMom, bncG_apply, bncPos, bncVel]

/-- **J9b.** A solution of the boundary normal geodesic system of `H` solves Hamilton's equations
of the cometric `bncCometric H`, with position `bncPos` and momentum `bncMom H`. -/
theorem hamilton_of_isGeodesicOn (hH : IsBncMetric H) {γ : ℝ → V2 × V2 × ℝ × ℝ} {S : ℝ}
    (hγ : IsGeodesicOn H γ S) :
    ∀ t ∈ Icc 0 S, HasDerivAt (fun s => (bncPos (γ s), bncMom H (γ s)))
      (hamField (metricHam (bncCometric H)) (bncPos (γ t), bncMom H (γ t))) t := by
  intro t ht
  have hd := hγ t ht
  rw [geoField_apply] at hd
  set a := (γ t).1
  set b := (γ t).2.1
  set x := (γ t).2.2.1
  set v := (γ t).2.2.2
  have ha : HasDerivAt (fun s => (γ s).1) b t := hd.fst
  have hb : HasDerivAt (fun s => (γ s).2.1) (geoA H a x b v) t := hd.snd.fst
  have hx : HasDerivAt (fun s => (γ s).2.2.1) v t := hd.snd.snd.fst
  have hv : HasDerivAt (fun s => (γ s).2.2.2) (geoP H a x b v) t := hd.snd.snd.snd
  have hU : HasDerivAt (fun s => MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H
      ((γ s).1, (γ s).2.2.1))
      (fderiv ℝ (MathlibExt.Analysis.ODE.BncGeodesicField.unc2 H) (a, x) (b, v)) t :=
    (hH.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ha.prodMk hx)
  have hHb := hU.clm_apply hb
  have hmom : HasDerivAt (fun s => bncMom H (γ s))
      (emb ((dTan H a x b + v • dNor H a x) b + H a x (geoA H a x b v)) (geoP H a x b v)) t := by
    have := hasDerivAt_emb hHb hv
    rw [fderiv_unc2_apply] at this
    simpa [bncMom, MathlibExt.Analysis.ODE.BncGeodesicField.unc2] using this
  have hpos : HasDerivAt (fun s => bncPos (γ s)) (bncVel (γ t)) t := hasDerivAt_emb ha hx
  refine hamilton_of_eulerLagrange (isCometric_bncCometric hH)
    ((contDiff_bncG hH).differentiable (by simp)) (bncG_comp_bncCometric hH)
    (bncCometric_comp_bncG hH) hpos hmom (bncMom_eq H (γ t)) fun c => ?_
  rw [fderiv_bncG hH]
  change ⟪_, c⟫ = 1 / 2 * ⟪emb b v, embT ((dTan H (tanPart (emb a x)) (emb a x 0) (tanPart c) +
    c 0 • dNor H (tanPart (emb a x)) (emb a x 0)) (tanL (emb b v)))⟫
  simp only [tanPart_emb, emb_zero, tanL_apply, embT_apply, add_apply, smul_apply,
    inner_emb_left, inner_emb_right]
  rw [inner_add_left, geoA_spec hH, geoP]
  simp only [inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm (dNor H a x b) b, real_inner_comm (dTan H a x (tanPart c) b) b]
  ring

lemma tanPart_single (j : Fin 3) :
    tanPart (EuclideanSpace.single j (1 : ℝ)) =
      if j = 0 then 0 else if j = 1 then e2 0 else e2 1 := by
  fin_cases j <;> ext i <;> fin_cases i <;> simp [tanPart, e2]

lemma bncMat_eq_clmToMat (H : V2 → ℝ → (V2 →L[ℝ] V2)) (x : Ed 3) :
    bncMat H x = clmToMat (bncG H x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bncMat, hEnt, clmToMat, bncG_apply, tanPart_single, emb, e2,
      EuclideanSpace.inner_single_right]

/-- The inverse-matrix identity `bncMat H x · bncCometric H x v = v` in the form
`MetricChordCalibration3D.metricPolarCalib_le_riemCurveLen` takes. -/
lemma bncMat_mulVec_bncCometric (hH : IsBncMetric H) (x v : Ed 3) :
    (bncMat H x).mulVec (bncCometric H x v).ofLp = v.ofLp := by
  rw [bncMat_eq_clmToMat, clmToMat_mulVec, ← comp_apply, bncG_comp_bncCometric hH, id_apply]

end Bnc

end MathlibExt.Analysis.Scattering.BncMetricFlow3D
