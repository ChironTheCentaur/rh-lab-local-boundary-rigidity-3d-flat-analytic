/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncGeodesicField
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Chords of a metric in boundary normal form: rescaling and uniqueness

The ODE half of "equal boundary distances ⇒ equal return times" (BR2 piece J6-2). The geodesic
system of `g = dx₃² + ⟪H ·, ·⟫` (`BncGeodesicField`) in first-order form, state
`(x', ẋ', x₃, ẋ₃) ∈ V × V × ℝ × ℝ`, is `X' = geoField H X := rescaledField (geoA H) (geoP H) 1 X`.

* `geoA_smul`, `geoP_smul`: the accelerations are quadratic in the velocity.
* `hasDerivAt_timeScale`: if `γ` solves the system on `[0, S]`, then
  `t ↦ (x'(μt), μ ẋ'(μt), x₃(μt), μ ẋ₃(μt))` solves it on `[0, S/μ]` (`μ > 0`).
* `eqOn_of_geodesic`: two solutions on `[0, S]` with the same initial state agree there.
* `dir_eq_of_unit_eq`: if `w'/σ' = w/σ` with `σ = |(w, λ)|_g`, `σ' = |(w', λ')|_g` and
  `λ, λ' > 0`, then `(w', λ') = (σ'/σ) • (w, λ)`.
* `depth_eq_zero_of_reparam`: if an `Ĥ`-geodesic from `(a, μ w, 0, μ λ)` is on the boundary at
  time `s'`, every `Ĥ`-geodesic from `(a, w, 0, λ)` on `[0, μ s']` is on the boundary at `μ s'`.
-/

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.ODE.BncChordReparam

open MathlibExt.Analysis.ODE.RescaledSecondOrder MathlibExt.Analysis.ODE.RescaledJetStep
  MathlibExt.Analysis.ODE.BncGeodesicField

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The first-order geodesic field of `dx₃² + ⟪H ·, ·⟫`, state `(x', ẋ', x₃, ẋ₃)`. -/
noncomputable def geoField (H : V → ℝ → (V →L[ℝ] V)) (X : V × V × ℝ × ℝ) : V × V × ℝ × ℝ :=
  rescaledField (geoA H) (geoP H) 1 X

/-- `γ` solves the geodesic system of `H` on `[0, S]`. -/
def IsGeodesicOn (H : V → ℝ → (V →L[ℝ] V)) (γ : ℝ → V × V × ℝ × ℝ) (S : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, HasDerivAt γ (geoField H (γ t)) t

theorem geoField_apply (H : V → ℝ → (V →L[ℝ] V)) (X : V × V × ℝ × ℝ) :
    geoField H X = (X.2.1, geoA H X.1 X.2.2.1 X.2.1 X.2.2.2, X.2.2.2,
      geoP H X.1 X.2.2.1 X.2.1 X.2.2.2) := by
  simp [geoField, rescaledField]

theorem gradT_smul (Dt : V →L[ℝ] V →L[ℝ] V) (b : V) (c : ℝ) :
    gradT Dt (c • b) = c ^ 2 • gradT Dt b := by
  simp only [gradT, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ring

theorem rhsL_smul (Dt : V →L[ℝ] V →L[ℝ] V) (Dn : V →L[ℝ] V) (b : V) (v c : ℝ) :
    rhsL Dt Dn (c • b) (c * v) = c ^ 2 • rhsL Dt Dn b v := by
  simp only [rhsL, gradT_smul, map_smul, smul_apply, smul_sub, smul_smul]
  congr 1
  · congr 1
    · ring_nf
    · ring_nf
  · ring_nf

/-- The tangential acceleration is quadratic in the velocity. -/
theorem geoA_smul (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) (b : V) (v c : ℝ) :
    geoA H a x (c • b) (c * v) = c ^ 2 • geoA H a x b v := by
  simp only [geoA, rhsL_smul, map_smul]

omit [FiniteDimensional ℝ V] in
/-- The normal acceleration is quadratic in the velocity. -/
theorem geoP_smul (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) (b : V) (v c : ℝ) :
    geoP H a x (c • b) (c * v) = c ^ 2 * geoP H a x b v := by
  simp only [geoP, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- Time rescaling of a solution: `(x'(μt), μ ẋ'(μt), x₃(μt), μ ẋ₃(μt))`. -/
def timeScale (μ : ℝ) (γ : ℝ → V × V × ℝ × ℝ) (t : ℝ) : V × V × ℝ × ℝ :=
  ((γ (μ * t)).1, μ • (γ (μ * t)).2.1, (γ (μ * t)).2.2.1, μ * (γ (μ * t)).2.2.2)

/-- **Time rescaling.** For `μ > 0`, a solution on `[0, S]` gives a solution on `[0, S / μ]`. -/
theorem hasDerivAt_timeScale {H : V → ℝ → (V →L[ℝ] V)} {μ S : ℝ} (hμ : 0 < μ)
    {γ : ℝ → V × V × ℝ × ℝ} (hγ : IsGeodesicOn H γ S) :
    IsGeodesicOn H (timeScale μ γ) (S / μ) := by
  intro t ht
  have hts : μ * t ∈ Icc 0 S := by
    refine ⟨mul_nonneg hμ.le ht.1, ?_⟩
    have := ht.2; rw [le_div_iff₀ hμ] at this; linarith
  have hlin : HasDerivAt (fun t : ℝ => μ * t) μ t := by
    simpa using (hasDerivAt_id t).const_mul μ
  have hc : HasDerivAt (fun t => γ (μ * t)) (μ • geoField H (γ (μ * t))) t :=
    (hγ _ hts).scomp t hlin
  set M : (V × V × ℝ × ℝ) →L[ℝ] (V × V × ℝ × ℝ) :=
    (ContinuousLinearMap.id ℝ V).prodMap ((μ • ContinuousLinearMap.id ℝ V).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (μ • ContinuousLinearMap.id ℝ ℝ))) with hM
  have hd := M.hasFDerivAt.comp_hasDerivAt t hc
  have hfun : timeScale μ γ = M ∘ fun t => γ (μ * t) := by
    funext s; simp [timeScale, hM, coe_prodMap', Prod.map]
  rw [hfun]
  convert hd using 1
  simp only [hM, Function.comp_apply, coe_prodMap', Prod.map, id_apply, smul_apply,
    geoField_apply, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · simp only
    rw [show μ * (γ (μ * t)).2.2.2 = μ * (γ (μ * t)).2.2.2 from rfl, geoA_smul, smul_smul, sq]
  · simp only
    rw [geoP_smul]; ring

omit [FiniteDimensional ℝ V] in
theorem timeScale_zero (μ : ℝ) (γ : ℝ → V × V × ℝ × ℝ) :
    timeScale μ γ 0 = ((γ 0).1, μ • (γ 0).2.1, (γ 0).2.2.1, μ * (γ 0).2.2.2) := by
  simp [timeScale]

/-- **Uniqueness.** Two solutions of the geodesic system of a smooth metric on `[0, S]` with the
same initial state agree on `[0, S]`. -/
theorem eqOn_of_geodesic {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) {S : ℝ}
    {γ c : ℝ → V × V × ℝ × ℝ} (hγ : IsGeodesicOn H γ S) (hc : IsGeodesicOn H c S)
    (h0 : γ 0 = c 0) : EqOn γ c (Icc 0 S) := by
  have hA : ContDiff ℝ 1 (unc4 (geoA H)) := (contDiff_geoA hH).of_le (by exact_mod_cast le_top)
  have hP : ContDiff ℝ 1 (unc4 (geoP H)) :=
    (contDiff_geoP hH.smooth).of_le (by exact_mod_cast le_top)
  have hF : ContDiff ℝ 1 (geoField H) :=
    (contDiff_rescaledField hA hP).comp (contDiff_const.prodMk contDiff_id)
  have hγc : ContinuousOn γ (Icc 0 S) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcc : ContinuousOn c (Icc 0 S) := fun t ht => (hc t ht).continuousAt.continuousWithinAt
  obtain ⟨R1, hR1⟩ := (isCompact_Icc.image_of_continuousOn hγc).isBounded.subset_closedBall 0
  obtain ⟨R2, hR2⟩ := (isCompact_Icc.image_of_continuousOn hcc).isBounded.subset_closedBall 0
  set K := closedBall (0 : V × V × ℝ × ℝ) (max R1 R2)
  obtain ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => geoField H) (s := fun _ => K)
    (fun _ _ => hL) hγc (fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => ?_) hcc (fun t ht => (hc t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => ?_) h0
  · exact closedBall_subset_closedBall (le_max_left _ _)
      (hR1 (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
  · exact closedBall_subset_closedBall (le_max_right _ _)
      (hR2 (mem_image_of_mem _ (Ico_subset_Icc_self ht)))

omit [FiniteDimensional ℝ V] in
/-- **Directions from unit tangential parts.** Let `σ = √(⟪H₀ w, w⟫ + λ²)` and
`σ' = √(⟪H₀ w', w'⟫ + λ'²)` with `H₀` positive semidefinite and `λ, λ' > 0`. If
`w' / σ' = w / σ`, then `w' = (σ'/σ) w` and `λ' = (σ'/σ) λ`. -/
theorem dir_eq_of_unit_eq {H0 : V →L[ℝ] V} (hpsd : ∀ u, 0 ≤ ⟪H0 u, u⟫) {w w' : V} {lam lam' : ℝ}
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (h : (Real.sqrt (⟪H0 w', w'⟫ + lam' ^ 2))⁻¹ • w' = (Real.sqrt (⟪H0 w, w⟫ + lam ^ 2))⁻¹ • w) :
    w' = (Real.sqrt (⟪H0 w', w'⟫ + lam' ^ 2) / Real.sqrt (⟪H0 w, w⟫ + lam ^ 2)) • w ∧
      lam' = Real.sqrt (⟪H0 w', w'⟫ + lam' ^ 2) / Real.sqrt (⟪H0 w, w⟫ + lam ^ 2) * lam := by
  set σ := Real.sqrt (⟪H0 w, w⟫ + lam ^ 2)
  set σ' := Real.sqrt (⟪H0 w', w'⟫ + lam' ^ 2)
  have hq : 0 < ⟪H0 w, w⟫ + lam ^ 2 := by have := hpsd w; positivity
  have hq' : 0 < ⟪H0 w', w'⟫ + lam' ^ 2 := by have := hpsd w'; positivity
  have hσ : 0 < σ := Real.sqrt_pos.2 hq
  have hσ' : 0 < σ' := Real.sqrt_pos.2 hq'
  have hσ2 : σ ^ 2 = ⟪H0 w, w⟫ + lam ^ 2 := Real.sq_sqrt hq.le
  have hσ2' : σ' ^ 2 = ⟪H0 w', w'⟫ + lam' ^ 2 := Real.sq_sqrt hq'.le
  set μ := σ' / σ
  have hw : w' = μ • w := by
    have := congrArg (fun u => σ' • u) h
    simp only [smul_smul, mul_inv_cancel₀ hσ'.ne', one_smul] at this
    rw [this]; congr 1
  refine ⟨hw, ?_⟩
  have hin : ⟪H0 w', w'⟫ = μ ^ 2 * ⟪H0 w, w⟫ := by
    rw [hw, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hμσ : σ' = μ * σ := by simp only [μ]; field_simp
  have hl2 : lam' ^ 2 = (μ * lam) ^ 2 := by
    have : σ' ^ 2 = μ ^ 2 * σ ^ 2 := by rw [hμσ]; ring
    rw [hσ2', hσ2, hin] at this; nlinarith
  have hμ : 0 < μ := div_pos hσ' hσ
  have := (sq_eq_sq₀ hlam'.le (mul_pos hμ hlam).le).1 hl2
  exact this

/-- **Reparametrized chords.** If an `H`-geodesic `γ'` from `(a, μ w, 0, μ λ)` (`μ > 0`) on
`[0, s']` is on the boundary at `s'`, then every `H`-geodesic `γ` from `(a, w, 0, λ)` on
`[0, μ s']` is on the boundary at `μ s'`. -/
theorem depth_eq_zero_of_reparam {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) {a w : V}
    {lam μ s' : ℝ} (hμ : 0 < μ) (hs' : 0 ≤ s') {γ γ' : ℝ → V × V × ℝ × ℝ}
    (hγ' : IsGeodesicOn H γ' s') (hγ'0 : γ' 0 = (a, μ • w, 0, μ * lam))
    (hγ's : (γ' s').2.2.1 = 0) (hγ : IsGeodesicOn H γ (μ * s')) (hγ0 : γ 0 = (a, w, 0, lam)) :
    (γ (μ * s')).2.2.1 = 0 := by
  have hc := hasDerivAt_timeScale (inv_pos.2 hμ) hγ'
  rw [div_inv_eq_mul, mul_comm] at hc
  have hc0 : timeScale μ⁻¹ γ' 0 = γ 0 := by
    rw [timeScale_zero, hγ'0, hγ0]
    simp [smul_smul, inv_mul_cancel₀ hμ.ne', ← mul_assoc]
  have heq := eqOn_of_geodesic hH hγ hc hc0.symm
  rw [heq ⟨mul_nonneg hμ.le hs', le_rfl⟩]
  simp only [timeScale, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  exact hγ's

end MathlibExt.Analysis.ODE.BncChordReparam
