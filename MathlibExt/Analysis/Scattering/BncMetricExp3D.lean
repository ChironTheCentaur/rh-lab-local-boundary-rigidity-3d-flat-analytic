/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncMetricFlow3D

/-!
# Boundary normal geodesics are the metric flow and the exponential map (BR2 J9b-2)

`BncMetricFlow3D.hamilton_of_isGeodesicOn` shows that a solution `γ` of the boundary normal
geodesic system `IsGeodesicOn H γ S`, read as position `bncPos` and momentum `bncMom H`, solves
Hamilton's equations of the cometric `bncCometric H`. This file identifies it with the flow.

* `metricHam_bnc`: the energy `½ ⟪ξ, G ξ⟫` of `(bncPos X, bncMom H X)` is
  `½ (⟪H ẋ', ẋ'⟫ + ẋ₀²)`; `metricNorm_bnc`: its `G`-length is `√(⟪H ẋ', ẋ'⟫ + ẋ₀²)`, which at a
  boundary state `(a, w, 0, λ)` is `bSpeed H a w λ`.
* `bnc_eq_metricFlow`: a solution starting on the energy band that stays in `closedBall 0 R` is
  `metricFlow` itself.
* `metricFlow_bnc`: any solution with non-zero initial velocity, run at unit speed
  (`σ = |ẋ|_g`): `metricFlow (σ t) (x(0), ξ(0)/σ) = (x(t), ξ(t)/σ)`.
* `metricExp_bnc`: `exp_{x(0)}(t ξ(0)) = x(t)` for `t ∈ [0, S]`.

So every chord of `BncBoundaryDistance3D` is an exponential-map geodesic of the metric `bncMat H`,
and the calibration and first-variation results of `MetricChordCalibration3D` and
`MetricFirstVariation3D` apply to it. Standard; a machine check, nothing new.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncMetricFlow3D

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/-! ## Hamilton implies Euler–Lagrange, for a general metric -/

section Lagrange

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {g : Ed d → Ed d →L[ℝ] Ed d}

include hG in
/-- **Hamilton ⇒ Euler–Lagrange.** If `(x, ξ)` solves Hamilton's equations of `½ ⟪ξ, G(x) ξ⟫` at
`t`, `g` is a smooth inverse of `G`, and `v = G(x) ξ` is the velocity, then `v` has a derivative
`w` with `g(x) w = η - ∂_v g(x) v`, where `η = ξ̇` satisfies `⟪η, a⟫ = ½ ⟪v, ∂_a g(x) v⟫`. -/
theorem eulerLagrange_of_hamilton (hg : Differentiable ℝ g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d))
    (hGg : ∀ x, (G x).comp (g x) = ContinuousLinearMap.id ℝ (Ed d))
    {x ξ : ℝ → Ed d} {t : ℝ}
    (h : HasDerivAt (fun s => (x s, ξ s)) (hamField (metricHam G) (x t, ξ t)) t) :
    HasDerivAt x (G (x t) (ξ t)) t ∧
    ∃ w, HasDerivAt (fun s => G (x s) (ξ s)) w t ∧
      g (x t) w = -posGrad (metricHam G) (x t, ξ t) -
        fderiv ℝ g (x t) (G (x t) (ξ t)) (G (x t) (ξ t)) ∧
      ∀ a, ⟪-posGrad (metricHam G) (x t, ξ t), a⟫ =
        1 / 2 * ⟪G (x t) (ξ t), fderiv ℝ g (x t) a (G (x t) (ξ t))⟫ := by
  have hx : HasDerivAt x (G (x t) (ξ t)) t := by
    have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t h
    simp only [hamField, momGrad_metricHam hG] at this
    exact this
  have hξ : HasDerivAt ξ (-posGrad (metricHam G) (x t, ξ t)) t := by
    have := (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t h
    simp only [hamField] at this
    exact this
  refine ⟨hx, _, (((hG.smooth.differentiable (by simp)) (x t)).hasFDerivAt.comp_hasDerivAt t
    hx).clm_apply hξ, ?_, fun a => ?_⟩
  · rw [map_add, fderiv_cometric_eq hG hg hgG hGg]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, Function.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (g (x t)) (G (x t)), hgG, id_apply,
      ← ContinuousLinearMap.comp_apply (g (x t)) (G (x t)), hgG, id_apply]
    abel
  · rw [inner_neg_left, inner_posGrad_metricHam hG, fderiv_cometric_eq hG hg hgG hGg]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right]
    rw [← hG.symm]
    ring

end Lagrange

section Bnc

open MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncChordReparam
  MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

variable {H : V2 → ℝ → (V2 →L[ℝ] V2)}

lemma emb_smul (c : ℝ) (a : V2) (x : ℝ) : emb (c • a) (c * x) = c • emb a x := by
  ext i; fin_cases i <;> simp [emb]

/-- The energy of a boundary normal state: `½ ⟪ξ, G ξ⟫ = ½ (⟪H ẋ', ẋ'⟫ + ẋ₀²)`. -/
lemma metricHam_bnc (hH : IsBncMetric H) (X : V2 × V2 × ℝ × ℝ) :
    metricHam (bncCometric H) (bncPos X, bncMom H X) =
      1 / 2 * (⟪H X.1 X.2.2.1 X.2.1, X.2.1⟫ + X.2.2.2 ^ 2) := by
  have h : bncCometric H (bncPos X) (bncMom H X) = bncVel X := by
    rw [bncMom_eq, ← comp_apply, bncCometric_comp_bncG hH, id_apply]
  simp only [metricHam]
  rw [h]
  simp only [bncMom, bncVel, inner_emb]
  ring

/-- The `G`-length of the momentum is the `g`-speed `√(⟪H ẋ', ẋ'⟫ + ẋ₀²)`. -/
lemma metricNorm_bnc (hH : IsBncMetric H) (X : V2 × V2 × ℝ × ℝ) :
    metricNorm (bncCometric H) (bncPos X) (bncMom H X) =
      Real.sqrt (⟪H X.1 X.2.2.1 X.2.1, X.2.1⟫ + X.2.2.2 ^ 2) := by
  have h := metricHam_bnc hH X
  simp only [metricHam] at h
  rw [metricNorm]
  congr 1
  linarith

/-- At a boundary state `(a, w, 0, λ)` the `G`-length of the momentum is `bSpeed H a w λ`. -/
lemma metricNorm_bnc_boundary (hH : IsBncMetric H) (a w : V2) (lam : ℝ) :
    metricNorm (bncCometric H) (bncPos (a, w, 0, lam)) (bncMom H (a, w, 0, lam)) =
      bSpeed H a w lam :=
  metricNorm_bnc hH _

lemma bncMom_ne_zero_of_pos {X : V2 × V2 × ℝ × ℝ} (hv : 0 < X.2.2.2) : bncMom H X ≠ 0 := by
  intro h
  have := congrArg (fun u : Ed 3 => u 0) h
  simp [bncMom, emb] at this
  linarith

/-- **J9b-2, unit band.** A boundary normal geodesic that starts on the energy band and stays in
`closedBall 0 R` is the metric flow of `bncCometric H`. -/
theorem bnc_eq_metricFlow (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {γ : ℝ → V2 × V2 × ℝ × ℝ}
    {S : ℝ} (hγ : IsGeodesicOn H γ S)
    (hE : metricHam (bncCometric H) (bncPos (γ 0), bncMom H (γ 0)) ∈ Icc (3 / 8 : ℝ) (5 / 8))
    (hball : ∀ t ∈ Icc 0 S, ‖bncPos (γ t)‖ ≤ R) :
    ∀ t ∈ Icc 0 S, (bncPos (γ t), bncMom H (γ t)) =
      metricFlow (isCometric_bncCometric hH) hR t (bncPos (γ 0), bncMom H (γ 0)) :=
  hamFlow_eq_of_hamilton (contDiff_metricHam (isCometric_bncCometric hH).smooth) hR
    (isCoerciveOn_metricHam (isCometric_bncCometric hH) R) hE rfl
    (fun s hs => ⟨hball s hs, hamilton_of_isGeodesicOn hH hγ s hs⟩)

/-- **J9b-2.** Any boundary normal geodesic with non-zero initial velocity, staying in
`closedBall 0 R` on `[0, S]`, run at unit speed: with `σ = |ẋ(0)|_g`,
`metricFlow (σ t) (x(0), ξ(0)/σ) = (x(t), ξ(t)/σ)`. -/
theorem metricFlow_bnc (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {γ : ℝ → V2 × V2 × ℝ × ℝ}
    {S : ℝ} (hγ : IsGeodesicOn H γ S) (h0 : bncMom H (γ 0) ≠ 0)
    (hball : ∀ t ∈ Icc 0 S, ‖bncPos (γ t)‖ ≤ R) :
    ∀ t ∈ Icc 0 S,
      metricFlow (isCometric_bncCometric hH) hR
        (metricNorm (bncCometric H) (bncPos (γ 0)) (bncMom H (γ 0)) * t)
        (bncPos (γ 0), metricDir (bncCometric H) (bncPos (γ 0)) (bncMom H (γ 0))) =
      (bncPos (γ t),
        (metricNorm (bncCometric H) (bncPos (γ 0)) (bncMom H (γ 0)))⁻¹ • bncMom H (γ t)) := by
  have hGb := isCometric_bncCometric hH
  set σ := metricNorm (bncCometric H) (bncPos (γ 0)) (bncMom H (γ 0)) with hσ
  have hσp : 0 < σ := metricNorm_pos hGb h0
  have hμ : 0 < σ⁻¹ := inv_pos.2 hσp
  have hγ' := hasDerivAt_timeScale hμ hγ
  have hpos : ∀ u, bncPos (timeScale σ⁻¹ γ u) = bncPos (γ (σ⁻¹ * u)) := fun u => rfl
  have hmom : ∀ u, bncMom H (timeScale σ⁻¹ γ u) = σ⁻¹ • bncMom H (γ (σ⁻¹ * u)) := fun u => by
    simp only [bncMom, timeScale, map_smul, emb_smul]
  have hS : S / σ⁻¹ = σ * S := by rw [div_inv_eq_mul, mul_comm]
  rw [hS] at hγ'
  have h0' : bncMom H (timeScale σ⁻¹ γ 0) = metricDir (bncCometric H) (bncPos (γ 0))
      (bncMom H (γ 0)) := by
    rw [hmom, mul_zero, metricDir]
  have hE : metricHam (bncCometric H) (bncPos (timeScale σ⁻¹ γ 0), bncMom H (timeScale σ⁻¹ γ 0))
      ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [h0', hpos, mul_zero, metricHam_metricDir hGb h0]; norm_num
  have hball' : ∀ u ∈ Icc 0 (σ * S), ‖bncPos (timeScale σ⁻¹ γ u)‖ ≤ R := by
    intro u hu
    rw [hpos]
    refine hball _ ⟨mul_nonneg hμ.le hu.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hu.2 hμ.le
    rwa [← mul_assoc, inv_mul_cancel₀ hσp.ne', one_mul] at this
  intro t ht
  have hu : σ * t ∈ Icc 0 (σ * S) :=
    ⟨mul_nonneg hσp.le ht.1, mul_le_mul_of_nonneg_left ht.2 hσp.le⟩
  have h := bnc_eq_metricFlow hH hR hγ' hE hball' (σ * t) hu
  rw [hpos, hmom, h0', hpos, mul_zero, ← mul_assoc, inv_mul_cancel₀ hσp.ne', one_mul] at h
  exact h.symm

/-- **J9b-2, exponential form.** `exp_{x(0)}(t ξ(0)) = x(t)` for `t ∈ [0, S]`, for a boundary
normal geodesic with non-zero initial velocity staying in `closedBall 0 R`. -/
theorem metricExp_bnc (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {γ : ℝ → V2 × V2 × ℝ × ℝ}
    {S : ℝ} (hγ : IsGeodesicOn H γ S) (h0 : bncMom H (γ 0) ≠ 0)
    (hball : ∀ t ∈ Icc 0 S, ‖bncPos (γ t)‖ ≤ R) :
    ∀ t ∈ Icc 0 S, metricExp (isCometric_bncCometric hH) hR (bncPos (γ 0))
      (t • bncMom H (γ 0)) = bncPos (γ t) := by
  have hGb := isCometric_bncCometric hH
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htp
  · rw [zero_smul, metricExp_zero]
  have h := congrArg Prod.fst (metricFlow_bnc hH hR hγ h0 hball t ht)
  rw [metricExp_smul hGb hR _ _ htp, mul_comm]
  exact h

/-- The boundary normal state `(x', ẋ', x₀, ẋ₀)` of a phase point `(x, ξ)`, with velocity
`ẋ = G(x) ξ`. -/
noncomputable def bncState (H : V2 → ℝ → (V2 →L[ℝ] V2)) (q : Phase 3) : V2 × V2 × ℝ × ℝ :=
  (tanPart q.1, tanPart (bncCometric H q.1 q.2), q.1 0, bncCometric H q.1 q.2 0)

@[simp] lemma bncPos_bncState (H : V2 → ℝ → (V2 →L[ℝ] V2)) (q : Phase 3) :
    bncPos (bncState H q) = q.1 := emb_tanPart q.1

lemma bncMom_bncState (hH : IsBncMetric H) (q : Phase 3) : bncMom H (bncState H q) = q.2 := by
  rw [bncMom_eq]
  have hv : bncVel (bncState H q) = bncCometric H q.1 q.2 := emb_tanPart _
  rw [hv, bncPos_bncState, ← comp_apply, bncG_comp_bncCometric hH, id_apply]

lemma bncState_bnc (hH : IsBncMetric H) (X : V2 × V2 × ℝ × ℝ) :
    bncState H (bncPos X, bncMom H X) = X := by
  have h : bncCometric H (bncPos X) (bncMom H X) = bncVel X := by
    rw [bncMom_eq, ← comp_apply, bncCometric_comp_bncG hH, id_apply]
  have h' : bncCometric H (emb X.1 X.2.2.1) (bncMom H X) = bncVel X := h
  simp only [bncState, bncPos]
  rw [h']
  simp [bncVel]

/-- **J9b-3 (converse of J9b).** A solution of Hamilton's equations of `bncCometric H`, read in
boundary normal form `bncState`, solves the boundary normal geodesic system at `t`. -/
theorem hasDerivAt_bncState (hH : IsBncMetric H) {x ξ : ℝ → Ed 3} {t : ℝ}
    (h : HasDerivAt (fun s => (x s, ξ s)) (hamField (metricHam (bncCometric H)) (x t, ξ t)) t) :
    HasDerivAt (fun s => bncState H (x s, ξ s)) (geoField H (bncState H (x t, ξ t))) t := by
  obtain ⟨hx, w, hw, hgw, hEL⟩ := eulerLagrange_of_hamilton (isCometric_bncCometric hH)
    ((contDiff_bncG hH).differentiable (by simp)) (bncG_comp_bncCometric hH)
    (bncCometric_comp_bncG hH) h
  set v := bncCometric H (x t) (ξ t)
  set η := -posGrad (metricHam (bncCometric H)) (x t, ξ t)
  set a := tanPart (x t)
  set r := x t 0
  have hgw' : emb (H a r (tanPart w)) (w 0) =
      η - emb ((dTan H a r (tanPart v) + v 0 • dNor H a r) (tanPart v)) 0 := by
    rw [← bncG_apply, hgw, fderiv_bncG hH]
    simp only [ContinuousLinearMap.comp_apply, tanL_apply, embT_apply]
    rfl
  -- normal component
  have hP : w 0 = geoP H a r (tanPart v) (v 0) := by
    have h1 := congrArg (fun u : Ed 3 => ⟪u, emb 0 1⟫) hgw'
    simp only [inner_emb, inner_sub_left, inner_zero_right, mul_one, add_zero] at h1
    rw [h1, hEL, fderiv_bncG hH]
    simp only [ContinuousLinearMap.comp_apply, embT_apply, tanL_apply, emb_zero, tanPart_emb,
      map_zero, zero_add, one_smul]
    have hv : v = emb (tanPart v) (v 0) := (emb_tanPart v).symm
    rw [hv, inner_emb, tanPart_emb, emb_zero, geoP, real_inner_comm]
    simp only [mul_zero, zero_add, sub_zero]
    rfl
  -- tangential component
  have hA : tanPart w = geoA H a r (tanPart v) (v 0) := by
    refine (eq_geoA_iff hH a r _ _ _).2 fun z => ?_
    have h1 := congrArg (fun u : Ed 3 => ⟪u, emb z 0⟫) hgw'
    simp only [inner_emb, inner_sub_left, mul_zero, zero_add] at h1
    rw [h1, hEL, fderiv_bncG hH]
    simp only [ContinuousLinearMap.comp_apply, embT_apply, tanL_apply, emb_zero, tanPart_emb,
      zero_smul, add_zero, add_apply, smul_apply]
    have hv : v = emb (tanPart v) (v 0) := (emb_tanPart v).symm
    rw [hv, inner_emb, tanPart_emb, emb_zero]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (dTan H a r z (tanPart v)) (tanPart v)]
    ring
  have htan := tanL.hasFDerivAt.comp_hasDerivAt t hx
  have htw := tanL.hasFDerivAt.comp_hasDerivAt t hw
  have h0x := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hx
  have h0w := (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hw
  rw [geoField_apply]
  have hd := htan.prodMk (htw.prodMk (h0x.prodMk h0w))
  convert hd using 1
  · funext s; simp only [bncState, Function.comp_apply, tanL_apply]; rfl
  · simp only [bncState, tanL_apply]
    rw [← hA, ← hP]; rfl

/-- **J9b-3, flow form.** The metric flow of `bncCometric H` from a point on the energy band,
while it stays in `closedBall 0 R`, read in boundary normal form, is a boundary normal geodesic. -/
theorem isGeodesicOn_metricFlow (hH : IsBncMetric H) {R : ℝ} (hR : 0 < R) {q : Phase 3}
    (hq : metricHam (bncCometric H) q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {T : ℝ}
    (hball : ∀ t ∈ Icc 0 T, ‖(metricFlow (isCometric_bncCometric hH) hR t q).1‖ ≤ R) :
    IsGeodesicOn H (fun t => bncState H (metricFlow (isCometric_bncCometric hH) hR t q)) T := by
  intro t ht
  have h := hamFlow_hasDerivAt_field (contDiff_metricHam (isCometric_bncCometric hH).smooth) hR
    (isCoerciveOn_metricHam (isCometric_bncCometric hH) R) hq (hball t ht)
  exact hasDerivAt_bncState hH
    (x := fun s => (metricFlow (isCometric_bncCometric hH) hR s q).1)
    (ξ := fun s => (metricFlow (isCometric_bncCometric hH) hR s q).2) h

end Bnc

end MathlibExt.Analysis.Scattering.BncMetricFlow3D
