/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalLiouville3D
public import MathlibExt.Analysis.Scattering.ConformalExitTime3D

/-!
# Santaló's Formula for a Conformal Metric on a Cube (AH66S, rung R4c)

For the geodesic flow `φ` of `g = e^{2μ} I` (`conformalGeodesicFlow`) and the open cube
`Q_L = (-L/2, L/2)^d`, Santaló's formula writes the Liouville integral over `Q_L × band` as
an integral over inward boundary data `(y, v)` of the integral along the trajectory:
`∫_{Q × band} f e^{2dμ} dx dv =
  Σ_faces ∫_{y ∈ face} ∫_{v inward} e^{2dμ(y)} |v_i| ∫_0^{τ(y,v)} f(φ_t(y, v)) dt`.

We state it in **flow-box coordinates** on the phase space itself: for the face
`x_i = s L / 2` (`s = ±1`), a point `z : ℝ^d` encodes the face point
`facePoint z = z` with its `i`-th coordinate replaced by `s L / 2` (the other `d - 1` coordinates
are the face coordinates), and the time `faceTime z = L / 2 - s z_i`. Lebesgue measure `dz` is
then exactly `dσ(y) dt`, so the right side is Santaló's boundary integral with `t` ranging over
the times at which the trajectory is still inside the cube (`insideTimes`, which is `(0, τ)` for
the forward exit time `τ`).

## Main results
* `santalo_flowBox`: Santaló's formula, for every measurable `f ≥ 0` on phase space and every
  energy band `[a, b] ⊆ [3/4, 5/4]`, assuming only that every trajectory in the band starting in
  the cube eventually leaves it (`IsNonTrappingBand`).
* `santalo`: the same in boundary-measure form,
  `∫_{Q × [a,b]} F dLiouville = ∫ (∫_{(0, travelTime q)} F(φ_t q) dt) d(santaloMeasure)`, where
  `santaloMeasure μ L a b` is `Σ_faces e^{2dμ(y)} |v_i| dσ(y) dv` on inward data.
* `santaloMeasure_ae_support`, `santaloMeasure_ae_inflowChord`: almost every Santaló point is
  inward boundary data with energy in `[a, b]` whose chord stays inside the cube on
  `(0, travelTime)` and is back on the boundary at `travelTime`.
* `santalo_volume`: the volume form used by Mukhometov's argument,
  `∫_{∂₊} ∫_0^τ f(x(t)) dt = vol(B¹) (b^{d/2} - a^{d/2}) ∫_{Q_L} f e^{dμ} dx`.
* `IsNonTrapping.band`: unit-shell non-trapping (`IsNonTrapping`, R4b) implies the band version
  on `[3/4, 5/4]`, by rescaling velocities.

## Scope
The integrals are lower Lebesgue integrals (`ℝ≥0∞`-valued), so no integrability is needed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

variable {d : ℕ}

/-! ## Boundary data -/

/-- Sign of the face: `+1` for `true`, `-1` for `false`. -/
noncomputable def faceSign (s : Bool) : ℝ := if s then 1 else -1

/-- The open face `{x | x_i = s L / 2, |x_j| < L / 2 for j ≠ i}` of the cube. -/
def openFace (L : ℝ) (i : Fin d) (s : Bool) : Set (Ed d) :=
  {x | x i = faceSign s * L / 2 ∧ ∀ j, j ≠ i → |x j| < L / 2}

/-- Flow-box coordinates, space part: `z` with its `i`-th coordinate replaced by `s L / 2`. -/
noncomputable def facePoint (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) : Ed d :=
  z + (faceSign s * L / 2 - z i) • EuclideanSpace.single i 1

/-- Flow-box coordinates, time part: `t = L / 2 - s z_i` (distance of `z_i` to the face). -/
noncomputable def faceTime (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) : ℝ := L / 2 - faceSign s * z i

/-- The phase-space region `Q_L × {a ≤ E ≤ b}`. -/
def cubeBand (μ : Ed d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | q.1 ∈ openCube d L ∧ conformalEnergy μ q ∈ Icc a b}

/-! ## Flow-box coordinates -/

lemma faceSign_mul_self (s : Bool) : faceSign s * faceSign s = 1 := by
  cases s <;> simp [faceSign]

lemma abs_faceSign (s : Bool) : |faceSign s| = 1 := by
  cases s <;> simp [faceSign]

lemma facePoint_apply_self (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) :
    facePoint L i s z i = faceSign s * L / 2 := by
  simp [facePoint]

lemma facePoint_apply_ne (L : ℝ) {i j : Fin d} (h : j ≠ i) (s : Bool) (z : Ed d) :
    facePoint L i s z j = z j := by
  simp [facePoint, h]

lemma facePoint_mem_openFace_iff (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) :
    facePoint L i s z ∈ openFace L i s ↔ ∀ j, j ≠ i → |z j| < L / 2 := by
  simp only [openFace, mem_ofPred_eq, facePoint_apply_self, true_and]
  exact forall_congr' fun j => imp_congr_right fun h => by rw [facePoint_apply_ne L h]

/-- The `i`-th position coordinate as a continuous linear form on phase space. -/
noncomputable def posCoord (i : Fin d) : Phase d →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (Ed d) (Ed d))

@[simp] lemma posCoord_apply (i : Fin d) (h : Phase d) : posCoord i h = h.1 i := rfl

/-- Unit vector `(e_i, 0)` in phase space. -/
noncomputable def posUnit (i : Fin d) : Phase d := (EuclideanSpace.single i 1, 0)

/-- Derivative of `p ↦ ((facePoint p.1, p.2), faceTime p.1)`. -/
noncomputable def faceCoordDeriv (i : Fin d) (s : Bool) : Phase d →L[ℝ] Phase d × ℝ :=
  (ContinuousLinearMap.id ℝ (Phase d) - (posCoord i).smulRight (posUnit i)).prod
    (-faceSign s • posCoord i)

lemma hasFDerivAt_faceCoord (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    HasFDerivAt (fun p : Phase d => ((facePoint L i s p.1, p.2), faceTime L i s p.1))
      (faceCoordDeriv i s) p := by
  have hlin : (fun p : Phase d => ((facePoint L i s p.1, p.2), faceTime L i s p.1)) =
      fun p => faceCoordDeriv i s p + (((faceSign s * L / 2) • EuclideanSpace.single i 1, 0),
        L / 2) := by
    funext p
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [faceCoordDeriv, facePoint, posUnit, sub_smul]; abel
    · simp [faceCoordDeriv, posUnit]
    · simp [faceCoordDeriv, faceTime]; ring
  rw [hlin]
  exact (faceCoordDeriv i s).hasFDerivAt.add_const _

section Flow

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- Times `t > 0` such that the trajectory of `q` is in the open cube on all of `(0, t]`. -/
def insideTimes (L : ℝ) (q : Phase d) : Set ℝ :=
  {t | 0 < t ∧ ∀ s ∈ Ioc 0 t, (conformalGeodesicFlow hμ hR s q).1 ∈ openCube d L}

/-- **Non-trapping in an energy band** (hypothesis): every trajectory with energy in `[a, b]`
starting in the open cube leaves it at some time `t ≥ 0`. -/
def IsNonTrappingBand (L a b : ℝ) : Prop :=
  ∀ q : Phase d, q.1 ∈ openCube d L → conformalEnergy μ q ∈ Icc a b →
    ∃ t, 0 ≤ t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L

/-- Flow-box map of the face `(i, s)`: `(z, v) ↦ φ_{faceTime z}(facePoint z, v)`. -/
noncomputable def flowBoxMap (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) : Phase d :=
  conformalGeodesicFlow hμ hR (faceTime L i s p.1) (facePoint L i s p.1, p.2)

/-- Flow-box domain of the face `(i, s)`: the face point is on the open face, `v` points strictly
inward, the energy is in `[a, b]`, and the trajectory is inside the cube for times in
`(0, faceTime z]`. -/
def flowBoxDomain (L a b : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | facePoint L i s p.1 ∈ openFace L i s ∧ faceSign s * p.2 i < 0 ∧
    conformalEnergy μ (facePoint L i s p.1, p.2) ∈ Icc a b ∧
    faceTime L i s p.1 ∈ insideTimes hμ hR L (facePoint L i s p.1, p.2)}

/-! ## The Jacobian of the flow-box map -/

lemma cutoffField_fst_of_band {q : Phase d} (hq : ‖q.1‖ ≤ R)
    (hE : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4)) : (cutoffField μ hR q).1 = q.2 := by
  have hχ : spaceBump hR q.1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hq)
  have hψ : energyBump (conformalEnergy μ q) = 1 := by
    refine energyBump.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    simp only [energyBump]
    constructor <;> linarith [hE.1, hE.2]
  simp [cutoffField, hχ, hψ, conformalSpray]

lemma hasFDerivAt_jointFlow (p : Phase d × ℝ) :
    HasFDerivAt (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1)
      (fderiv ℝ (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) p) p :=
  ((conformalGeodesicFlow_contDiff hμ hR 1).differentiable (by simp) p).hasFDerivAt

lemma jointFlow_fderiv_inl (q : Phase d) (t : ℝ) (h : Phase d) :
    fderiv ℝ (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) (q, t) (h, 0) =
      fderiv ℝ (conformalGeodesicFlow hμ hR t) q h := by
  have h1 : HasFDerivAt (fun q' : Phase d => (q', t))
      ((ContinuousLinearMap.id ℝ (Phase d)).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const t q)
  have h2 := (hasFDerivAt_jointFlow hμ hR (q, t)).comp q h1
  have h3 := h2.unique (differentiable_conformalGeodesicFlow hμ hR t q).hasFDerivAt
  have := congrArg (fun A : Phase d →L[ℝ] Phase d => A h) h3
  simpa using this

lemma jointFlow_fderiv_inr (q : Phase d) (t : ℝ) :
    fderiv ℝ (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) (q, t) (0, 1) =
      cutoffField μ hR (conformalGeodesicFlow hμ hR t q) := by
  have h1 : HasDerivAt (fun t' : ℝ => (q, t')) ((0 : Phase d), (1 : ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
  have h2 := (hasFDerivAt_jointFlow hμ hR (q, t)).comp_hasDerivAt t h1
  exact h2.unique (conformalGeodesicFlow_hasDerivAt hμ hR q t)

lemma jointFlow_fderiv_apply (q : Phase d) (t : ℝ) (a : Phase d) (τ : ℝ) :
    fderiv ℝ (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) (q, t) (a, τ) =
      fderiv ℝ (conformalGeodesicFlow hμ hR t) q a +
        τ • cutoffField μ hR (conformalGeodesicFlow hμ hR t q) := by
  have : ((a, τ) : Phase d × ℝ) = (a, 0) + τ • ((0 : Phase d), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, jointFlow_fderiv_inl, jointFlow_fderiv_inr]

/-- The flow commutes with its field: `Dφ_t(p) W(p) = W(φ_t p)`. -/
lemma fderiv_flow_cutoffField (t : ℝ) (p : Phase d) :
    fderiv ℝ (conformalGeodesicFlow hμ hR t) p (cutoffField μ hR p) =
      cutoffField μ hR (conformalGeodesicFlow hμ hR t p) := by
  have h0 := conformalGeodesicFlow_hasDerivAt hμ hR p 0
  rw [conformalGeodesicFlow_zero] at h0
  have h1 := (differentiable_conformalGeodesicFlow hμ hR t p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h0 (conformalGeodesicFlow_zero hμ hR p).symm
  have h2 : HasDerivAt (fun s => conformalGeodesicFlow hμ hR t (conformalGeodesicFlow hμ hR s p))
      (cutoffField μ hR (conformalGeodesicFlow hμ hR t p)) 0 := by
    have h := (conformalGeodesicFlow_hasDerivAt hμ hR p (t + 0)).comp_const_add t 0
    rw [add_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (conformalGeodesicFlow_add hμ hR t s p).symm
  exact h1.unique h2

/-- Base point `(facePoint z, v)` of the flow box. -/
noncomputable abbrev faceBase (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) : Phase d :=
  (facePoint L i s p.1, p.2)

/-- The rank-one correction `id + h_i • (-s W(base) - (e_i, 0))` in the flow-box Jacobian. -/
noncomputable def flowBoxShear (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.id ℝ (Phase d) +
    (posCoord i).smulRight (-faceSign s • cutoffField μ hR (faceBase L i s p) - posUnit i)

/-- Jacobian of the flow-box map: `Dφ_t(base) ∘ (id + h_i • (-s W(base) - (e_i, 0)))`. -/
noncomputable def flowBoxDeriv (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    Phase d →L[ℝ] Phase d :=
  (fderiv ℝ (conformalGeodesicFlow hμ hR (faceTime L i s p.1)) (faceBase L i s p)).comp
    (flowBoxShear (μ := μ) hR L i s p)

lemma hasFDerivAt_flowBoxMap (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    HasFDerivAt (flowBoxMap hμ hR L i s) (flowBoxDeriv hμ hR L i s p) p := by
  have hc := (hasFDerivAt_jointFlow hμ hR (faceBase L i s p, faceTime L i s p.1)).comp p
    (hasFDerivAt_faceCoord L i s p)
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [flowBoxDeriv, flowBoxShear, faceCoordDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply]
  rw [jointFlow_fderiv_apply, ← fderiv_flow_cutoffField]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  module

lemma det_flowBoxShear (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    (flowBoxShear (μ := μ) hR L i s p).det =
      -faceSign s * (cutoffField μ hR (faceBase L i s p)).1 i := by
  have : ((flowBoxShear (μ := μ) hR L i s p : Phase d →L[ℝ] Phase d) : Phase d →ₗ[ℝ] Phase d) =
      LinearMap.transvection ((posCoord i : Phase d →L[ℝ] ℝ) : Phase d →ₗ[ℝ] ℝ)
        (-faceSign s • cutoffField μ hR (faceBase L i s p) - posUnit i) := by
    ext h <;> simp [flowBoxShear, LinearMap.transvection.apply]
  rw [ContinuousLinearMap.det, this, LinearMap.transvection.det]
  simp [posUnit]

lemma det_flowBoxDeriv (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    (flowBoxDeriv hμ hR L i s p).det =
      (fderiv ℝ (conformalGeodesicFlow hμ hR (faceTime L i s p.1)) (faceBase L i s p)).det *
        (-faceSign s * (cutoffField μ hR (faceBase L i s p)).1 i) := by
  rw [← det_flowBoxShear hR L i s p]
  exact LinearMap.det_comp _ _

/-! ## The flow-box map is an injective map into the cube band -/

lemma norm_le_of_forall_abs_le (hd : 0 < d) {L : ℝ} {x : Ed d} (hb : ∀ j, |x j| ≤ L / 2) :
    ‖x‖ ≤ Real.sqrt d * (L / 2) := by
  have hL : 0 ≤ L / 2 := (abs_nonneg _).trans (hb ⟨0, hd⟩)
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, (L / 2) ^ 2) := by
        gcongr with i
        rw [Real.norm_eq_abs]
        exact hb i
    _ = Real.sqrt d * (L / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]

lemma abs_le_of_mem_openFace {L : ℝ} (hL : 0 ≤ L) {i : Fin d} {s : Bool} {y : Ed d}
    (hy : y ∈ openFace L i s) (j : Fin d) : |y j| ≤ L / 2 := by
  by_cases hj : j = i
  · subst hj; rw [hy.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_two, abs_of_nonneg hL]
  · exact (hy.2 j hj).le

lemma not_mem_openCube_of_mem_openFace {L : ℝ} {i : Fin d} {s : Bool} {y : Ed d}
    (hy : y ∈ openFace L i s) : y ∉ openCube d L := fun h => by
  have := h i
  rw [hy.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_two] at this
  linarith [le_abs_self L]

lemma faceBase_mem_closedBall {L : ℝ} (hL : 0 ≤ L) (hRL : Real.sqrt d * L / 2 ≤ R) {i : Fin d}
    {s : Bool} {y : Ed d} (hy : y ∈ openFace L i s) : ‖y‖ ≤ R := by
  have := norm_le_of_forall_abs_le (Fin.pos i) (abs_le_of_mem_openFace hL hy)
  linarith

lemma flowBoxDomain_traj_norm_le {L a b : ℝ} (hL : 0 ≤ L) (hRL : Real.sqrt d * L / 2 ≤ R)
    {i : Fin d} {s : Bool} {p : Phase d} (hp : p ∈ flowBoxDomain hμ hR L a b i s) :
    ∀ u ∈ Icc 0 (faceTime L i s p.1),
      ‖(conformalGeodesicFlow hμ hR u (faceBase L i s p)).1‖ ≤ R := by
  intro u hu
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, conformalGeodesicFlow_zero]; exact faceBase_mem_closedBall hL hRL hp.1
  · have hin := hp.2.2.2.2 u ⟨h0, hu.2⟩
    have := norm_le_of_forall_abs_le (Fin.pos i) fun j => (hin j).le
    linarith

lemma flowBoxMap_mem_cubeBand {L a b : ℝ} {i : Fin d} {s : Bool} {p : Phase d}
    (hp : p ∈ flowBoxDomain hμ hR L a b i s) : flowBoxMap hμ hR L i s p ∈ cubeBand μ L a b :=
  ⟨hp.2.2.2.2 _ ⟨hp.2.2.2.1, le_rfl⟩, by
    rw [flowBoxMap, conformalGeodesicFlow_energy]; exact hp.2.2.1⟩

/-- Two flow-box points with the same image have the same base point and time. -/
lemma flowBoxMap_eq_imp {L a b : ℝ} {i i' : Fin d} {s s' : Bool} {p p' : Phase d}
    (hp : p ∈ flowBoxDomain hμ hR L a b i s) (hp' : p' ∈ flowBoxDomain hμ hR L a b i' s')
    (h : flowBoxMap hμ hR L i s p = flowBoxMap hμ hR L i' s' p') :
    faceBase L i s p = faceBase L i' s' p' ∧ faceTime L i s p.1 = faceTime L i' s' p'.1 := by
  set t := faceTime L i s p.1
  set t' := faceTime L i' s' p'.1
  have back : ∀ (b : Phase d) (u v : ℝ), conformalGeodesicFlow hμ hR (-u)
      (conformalGeodesicFlow hμ hR v b) = conformalGeodesicFlow hμ hR (v - u) b := fun b u v => by
    rw [← conformalGeodesicFlow_add]; ring_nf
  have key : ∀ {i i' : Fin d} {s s' : Bool} {p p' : Phase d},
      p ∈ flowBoxDomain hμ hR L a b i s → p' ∈ flowBoxDomain hμ hR L a b i' s' →
      flowBoxMap hμ hR L i s p = flowBoxMap hμ hR L i' s' p' →
      faceTime L i s p.1 ≤ faceTime L i' s' p'.1 →
      faceBase L i s p = faceBase L i' s' p' ∧ faceTime L i s p.1 = faceTime L i' s' p'.1 := by
    intro i i' s s' p p' hp hp' h hle
    have h1 := congrArg (conformalGeodesicFlow hμ hR (-faceTime L i s p.1)) h
    simp only [flowBoxMap] at h1
    rw [back, back, sub_self, conformalGeodesicFlow_zero] at h1
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, sub_self, conformalGeodesicFlow_zero] at h1
      exact ⟨h1, heq⟩
    · exfalso
      have hin := hp'.2.2.2.2 (faceTime L i' s' p'.1 - faceTime L i s p.1)
        ⟨sub_pos.2 hlt, by linarith [hp.2.2.2.1]⟩
      change (conformalGeodesicFlow hμ hR _ (faceBase L i' s' p')).1 ∈ _ at hin
      rw [← h1] at hin
      exact not_mem_openCube_of_mem_openFace hp.1 hin
  rcases le_total t t' with hle | hle
  · exact key hp hp' h hle
  · obtain ⟨h1, h2⟩ := key hp' hp h.symm hle
    exact ⟨h1.symm, h2.symm⟩

lemma eq_of_faceBase_eq {L : ℝ} {i : Fin d} {s : Bool} {p p' : Phase d}
    (hb : faceBase L i s p = faceBase L i s p') (ht : faceTime L i s p.1 = faceTime L i s p'.1) :
    p = p' := by
  have h2 : p.2 = p'.2 := (Prod.ext_iff.1 hb).2
  have h1 : facePoint L i s p.1 = facePoint L i s p'.1 := (Prod.ext_iff.1 hb).1
  refine Prod.ext ?_ h2
  ext j
  by_cases hj : j = i
  · subst hj
    have := faceSign_mul_self s
    simp only [faceTime] at ht
    have : faceSign s * (faceSign s * p.1 j) = faceSign s * (faceSign s * p'.1 j) := by
      rw [show faceSign s * p.1 j = faceSign s * p'.1 j by linarith]
    rwa [← mul_assoc, ← mul_assoc, faceSign_mul_self, one_mul, one_mul] at this
  · have := congrArg (fun y : Ed d => y j) h1
    simpa [facePoint_apply_ne L hj] using this

lemma injOn_flowBoxMap (L a b : ℝ) (i : Fin d) (s : Bool) :
    InjOn (flowBoxMap hμ hR L i s) (flowBoxDomain hμ hR L a b i s) := fun p hp p' hp' h => by
  obtain ⟨h1, h2⟩ := flowBoxMap_eq_imp hμ hR hp hp' h
  exact eq_of_faceBase_eq h1 h2

lemma face_eq_of_flowBoxMap_eq {L a b : ℝ} (hL : 0 < L) {i i' : Fin d} {s s' : Bool}
    {p p' : Phase d} (hp : p ∈ flowBoxDomain hμ hR L a b i s)
    (hp' : p' ∈ flowBoxDomain hμ hR L a b i' s')
    (h : flowBoxMap hμ hR L i s p = flowBoxMap hμ hR L i' s' p') : i = i' ∧ s = s' := by
  have hb := (flowBoxMap_eq_imp hμ hR hp hp' h).1
  have hy : facePoint L i s p.1 = facePoint L i' s' p'.1 := congrArg Prod.fst hb
  have hf := hp.1
  have hf' := hp'.1
  rw [hy] at hf
  by_cases hi : i = i'
  · subst hi
    refine ⟨rfl, ?_⟩
    have := hf.1.symm.trans hf'.1
    cases s <;> cases s' <;> simp [faceSign] at this ⊢ <;> linarith
  · exfalso
    have h1 := hf.2 i' (Ne.symm hi)
    rw [hf'.1, abs_div, abs_mul, abs_faceSign, one_mul, abs_two] at h1
    linarith [le_abs_self L]

/-! ## Measurability of the flow-box domain -/

lemma isOpen_setOf_forall_Icc {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {G : X × ℝ → Z} (hG : Continuous G) {U : Set Z} (hU : IsOpen U) (a b : ℝ) :
    IsOpen {x | ∀ l ∈ Icc a b, G (x, l) ∈ U} := by
  let F : C(X, C(ℝ, Z)) := (⟨G, hG⟩ : C(X × ℝ, Z)).curry
  have : {x | ∀ l ∈ Icc a b, G (x, l) ∈ U} = F ⁻¹' {f | MapsTo f (Icc a b) U} := by
    ext x; simp [F, MapsTo]
  rw [this]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).preimage F.continuous

lemma continuous_jointFlow :
    Continuous (fun p : Phase d × ℝ => conformalGeodesicFlow hμ hR p.2 p.1) :=
  (conformalGeodesicFlow_contDiff hμ hR 0).continuous

/-- The graph `{(q, t) | t ∈ insideTimes q}` is measurable: it is a countable intersection of
open conditions over compact time ranges. -/
lemma measurableSet_insideGraph (L : ℝ) :
    MeasurableSet {x : Phase d × ℝ | x.2 ∈ insideTimes hμ hR L x.1} := by
  set G : (Phase d × ℝ) × ℝ → Ed d := fun x => (conformalGeodesicFlow hμ hR (x.2 * x.1.2) x.1.1).1
  have hG : Continuous G :=
    continuous_fst.comp ((continuous_jointFlow hμ hR).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_snd.comp continuous_fst))))
  have hins : {x : Phase d × ℝ | x.2 ∈ insideTimes hμ hR L x.1} =
      {x | 0 < x.2} ∩ ⋂ n : ℕ, {x | ∀ l ∈ Icc (1 / ((n : ℝ) + 1)) 1, G (x, l) ∈ openCube d L} := by
    ext ⟨q, t⟩
    simp only [insideTimes, mem_ofPred_eq, mem_inter_iff, mem_iInter, G]
    constructor
    · rintro ⟨ht, hall⟩
      refine ⟨ht, fun n l hl => hall _ ⟨mul_pos ((by positivity : (0 : ℝ) < 1 / (n + 1)).trans_le
        hl.1) ht, mul_le_of_le_one_left ht.le hl.2⟩⟩
    · rintro ⟨ht, hall⟩
      refine ⟨ht, fun u hu => ?_⟩
      have hl0 : 0 < u / t := div_pos hu.1 ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hl0
      have := hall n (u / t) ⟨hn.le, (div_le_one ht).2 hu.2⟩
      rwa [div_mul_cancel₀ _ ht.ne'] at this
  rw [hins]
  exact (measurableSet_lt measurable_const measurable_snd).inter (MeasurableSet.iInter fun n =>
    (isOpen_setOf_forall_Icc hG (isOpen_openCube L) _ _).measurableSet)

lemma measurableSet_flowBoxDomain (L a b : ℝ) (i : Fin d) (s : Bool) :
    MeasurableSet (flowBoxDomain hμ hR L a b i s) := by
  have hfp : Continuous (fun p : Phase d => facePoint L i s p.1) := by
    unfold facePoint; fun_prop
  have hft : Continuous (fun p : Phase d => faceTime L i s p.1) := by
    unfold faceTime; fun_prop
  have hfb : Continuous (fun p : Phase d => faceBase L i s p) := by
    unfold faceBase; fun_prop
  have hE := (contDiff_conformalEnergy (n := 0) (contDiff_zero.2 hμ.continuous)).continuous
  have h4 : MeasurableSet
      {p : Phase d | faceTime L i s p.1 ∈ insideTimes hμ hR L (faceBase L i s p)} :=
    measurableSet_insideGraph hμ hR L |>.preimage (hfb.measurable.prodMk hft.measurable)
  have hface : IsOpen {p : Phase d | ∀ j, j ≠ i → |p.1 j| < L / 2} := by
    have : {p : Phase d | ∀ j, j ≠ i → |p.1 j| < L / 2} =
        ⋂ j ∈ ({i}ᶜ : Set (Fin d)), {p : Phase d | |p.1 j| < L / 2} := by ext; simp
    rw [this]
    exact (Set.toFinite _).isOpen_biInter fun j _ =>
      isOpen_lt ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_fst).abs) continuous_const
  have h1 : MeasurableSet {p : Phase d | facePoint L i s p.1 ∈ openFace L i s} := by
    simp_rw [facePoint_mem_openFace_iff]; exact hface.measurableSet
  have h2 : MeasurableSet {p : Phase d | faceSign s * p.2 i < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h3 : MeasurableSet {p : Phase d | conformalEnergy μ (facePoint L i s p.1, p.2) ∈ Icc a b} :=
    measurableSet_Icc.preimage (hE.comp hfb).measurable
  exact h1.inter (h2.inter (h3.inter h4))

/-! ## Every point of the cube band is reached, up to a null set -/

/-- Backward exit: under non-trapping, every point of the cube band came in through the boundary
at a time `τ > 0` ago and stayed inside since. -/
lemma exists_backward_entry {L a b : ℝ} (hNT : IsNonTrappingBand hμ hR L a b) {q : Phase d}
    (hq : q ∈ cubeBand μ L a b) : ∃ τ, 0 < τ ∧
      (conformalGeodesicFlow hμ hR (-τ) q).1 ∈ frontier (openCube d L) ∧
      ∀ u ∈ Ioc 0 τ, (conformalGeodesicFlow hμ hR u (conformalGeodesicFlow hμ hR (-τ) q)).1 ∈
        openCube d L := by
  set σq := velFlip q
  obtain ⟨t, ht0, hout⟩ := hNT σq hq.1 (by rw [conformalEnergy_velFlip]; exact hq.2)
  set τ := exitTime hμ hR L σq
  have hmem : 0 ≤ τ ∧ (conformalGeodesicFlow hμ hR τ σq).1 ∉ openCube d L :=
    (isClosed_exitSet hμ hR L σq).csInf_mem ⟨t, ht0, hout⟩ (bddBelow_exitSet hμ hR σq)
  have hτ : 0 < τ := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · have := hmem.2; rw [← h, conformalGeodesicFlow_zero] at this; exact absurd hq.1 this
  have hflip : ∀ u, conformalGeodesicFlow hμ hR (-u) q =
      velFlip (conformalGeodesicFlow hμ hR u σq) := fun u => by
    rw [conformalGeodesicFlow_flip hμ hR (-u) q, neg_neg]
  have hback : ∀ u, conformalGeodesicFlow hμ hR u (conformalGeodesicFlow hμ hR (-τ) q) =
      velFlip (conformalGeodesicFlow hμ hR (τ - u) σq) := fun u => by
    rw [← conformalGeodesicFlow_add, show u + -τ = -(τ - u) by ring, hflip]
  refine ⟨τ, hτ, ?_, fun u hu => ?_⟩
  · rw [hflip, (isOpen_openCube L).frontier_eq]
    refine ⟨?_, hmem.2⟩
    have hc := (continuous_flow_fst hμ hR σq).continuousWithinAt (s := Ico 0 τ) (x := τ)
    have hne : (𝓝[Ico 0 τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (show (0 : ℝ) ≠ τ from hτ.ne)]
      exact ⟨hτ.le, le_rfl⟩
    exact mem_closure_of_tendsto hc
      (eventually_mem_nhdsWithin.mono fun t ht => mem_openCube_of_lt_exitTime hμ hR ht.1 ht.2)
  · rw [hback]
    exact mem_openCube_of_lt_exitTime hμ hR (by linarith [hu.2]) (by linarith [hu.1])

/-- Flow-box points that are not in the domain but still matter: tangential velocity, or a face
point on an edge of the cube. -/
def badSet (L : ℝ) (i : Fin d) : Set (Phase d) :=
  {p | p.2 i = 0} ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), ({p | p.1 j = L / 2} ∪ {p | p.1 j = -(L / 2)})

lemma faceSign_decide {L : ℝ} {y : ℝ} (hy : |y| = L / 2) :
    y = faceSign (decide (0 ≤ y)) * L / 2 := by
  by_cases h : 0 ≤ y
  · simp [faceSign, h]; rw [abs_of_nonneg h] at hy; linarith
  · simp [faceSign, h]; rw [abs_of_neg (not_le.1 h)] at hy; linarith

lemma flowBox_cover {L a b : ℝ} (hL : 0 ≤ L) (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 4 ≤ a)
    (hb : b ≤ 5 / 4) (hNT : IsNonTrappingBand hμ hR L a b) {q : Phase d}
    (hq : q ∈ cubeBand μ L a b) :
    ∃ i : Fin d, ∃ s : Bool, ∃ p, (p ∈ flowBoxDomain hμ hR L a b i s ∨ p ∈ badSet L i) ∧
      flowBoxMap hμ hR L i s p = q := by
  obtain ⟨τ, hτ, hfr, hin⟩ := exists_backward_entry hμ hR hNT hq
  set p0 := conformalGeodesicFlow hμ hR (-τ) q
  set y := p0.1
  have hcl : ∀ j, |y j| ≤ L / 2 := closure_openCube_subset L (frontier_subset_closure hfr)
  have hnot : y ∉ openCube d L := by
    have := hfr; rw [(isOpen_openCube L).frontier_eq] at this; exact this.2
  obtain ⟨i, hi⟩ : ∃ i, ¬ |y i| < L / 2 := by
    by_contra h; push Not at h; exact hnot h
  have hyi : |y i| = L / 2 := le_antisymm (hcl i) (not_lt.1 hi)
  set s := decide (0 ≤ y i)
  have hys : y i = faceSign s * L / 2 := faceSign_decide hyi
  set z : Ed d := y + (faceSign s * (L / 2 - τ) - y i) • EuclideanSpace.single i 1
  have hzi : z i = faceSign s * (L / 2 - τ) := by simp [z]
  have hzj : ∀ j, j ≠ i → z j = y j := fun j hj => by simp [z, hj]
  have hfp : facePoint L i s z = y := by
    ext j
    by_cases hj : j = i
    · subst hj; rw [facePoint_apply_self, hys]
    · rw [facePoint_apply_ne L hj, hzj j hj]
  have hft : faceTime L i s z = τ := by
    simp only [faceTime, hzi]
    have := faceSign_mul_self s
    calc L / 2 - faceSign s * (faceSign s * (L / 2 - τ))
        = L / 2 - (faceSign s * faceSign s) * (L / 2 - τ) := by ring
      _ = τ := by rw [this]; ring
  have hbase : ((facePoint L i s z, p0.2) : Phase d) = p0 := by rw [hfp]
  have hmap : flowBoxMap hμ hR L i s (z, p0.2) = q := by
    simp only [flowBoxMap]
    rw [hft, hbase, ← conformalGeodesicFlow_add, add_neg_cancel, conformalGeodesicFlow_zero]
  refine ⟨i, s, (z, p0.2), ?_, hmap⟩
  by_cases hedge : ∃ j, j ≠ i ∧ ¬ |y j| < L / 2
  · obtain ⟨j, hj, hyj⟩ := hedge
    right; right
    refine mem_biUnion (x := j) (by simpa using hj) ?_
    have := le_antisymm (hcl j) (not_lt.1 hyj)
    simp only [mem_union, mem_ofPred_eq, hzj j hj]
    rcases abs_eq (by linarith [abs_nonneg (y j)] : 0 ≤ L / 2) |>.1 this with h | h
    · exact Or.inl h
    · exact Or.inr h
  push Not at hedge
  have hface : facePoint L i s z ∈ openFace L i s := by
    rw [hfp]; exact ⟨hys, hedge⟩
  have hE : conformalEnergy μ p0 = conformalEnergy μ q := conformalGeodesicFlow_energy hμ hR q _
  have hEb : conformalEnergy μ p0 ∈ Icc a b := hE ▸ hq.2
  rcases lt_trichotomy (faceSign s * p0.2 i) 0 with hneg | hzero | hpos
  · left
    refine ⟨hface, hneg, by rw [hbase]; exact hEb, ?_⟩
    rw [hft, hbase]
    exact ⟨hτ, hin⟩
  · right; left
    have h1 : faceSign s ≠ 0 := by cases s <;> simp [faceSign]
    exact (mul_eq_zero.1 hzero).resolve_left h1
  · exfalso
    -- the trajectory would leave through the face right after time 0
    have hyR : ‖y‖ ≤ R := faceBase_mem_closedBall hL hRL hface |>.trans_eq' (by rw [hfp])
    have hW : (cutoffField μ hR p0).1 = p0.2 :=
      cutoffField_fst_of_band hR hyR ⟨ha.trans hEb.1, hEb.2.trans hb⟩
    set g : ℝ → ℝ := fun u => faceSign s * (conformalGeodesicFlow hμ hR u p0).1 i
    have hg : HasDerivAt g (faceSign s * p0.2 i) 0 := by
      have h0 := conformalGeodesicFlow_hasDerivAt hμ hR p0 0
      rw [conformalGeodesicFlow_zero] at h0
      have h1 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 h0)
      have h2 := ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1)
      have h3 := h2.const_mul (faceSign s)
      simpa [g, hW] using h3
    have hmax : IsLocalMaxOn g (Ici 0) 0 := by
      have hmem : Icc (0 : ℝ) τ ∈ 𝓝[Ici 0] 0 := Icc_mem_nhdsGE hτ
      refine Filter.mem_of_superset hmem fun u hu => ?_
      simp only [mem_ofPred_eq, g, conformalGeodesicFlow_zero]
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, conformalGeodesicFlow_zero]
      · have := (hin u ⟨h, hu.2⟩) i
        have h2 : faceSign s * p0.1 i = L / 2 := by
          change faceSign s * y i = L / 2
          rw [hys, ← mul_div_assoc, ← mul_assoc, faceSign_mul_self, one_mul]
        rw [h2]
        have := (le_abs_self (faceSign s * (conformalGeodesicFlow hμ hR u p0).1 i))
        rw [abs_mul, abs_faceSign, one_mul] at this
        linarith [(hin u ⟨h, hu.2⟩) i]
    have hy1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset (by
        rw [zero_add, segment_eq_Icc zero_le_one]; exact Icc_subset_Ici_self)
    have := hmax.hasFDerivWithinAt_nonpos hg.hasDerivWithinAt hy1
    simp at this
    linarith

lemma volume_setOf_clm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : Measure E)
    [m.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) (c : ℝ) :
    m {p | ℓ p = c} = 0 := by
  have hker : (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) ≠ ⊤ := fun h => by
    have : e ∈ LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    simp [he] at this
  have hset : {p | ℓ p = c} = (fun p => (-c) • e + p) ⁻¹'
      (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) : Set E) := by
    ext p; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_smul, he, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add]
  exact Measure.addHaar_submodule m _ hker

lemma volume_badSet (L : ℝ) (i : Fin d) : (volume : Measure (Phase d)) (badSet L i) = 0 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hv : (volume : Measure (Phase d)) {p | p.2 i = 0} = 0 :=
    volume_setOf_clm_eq volume
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)))
      (e := ((0 : Ed d), EuclideanSpace.single i (1 : ℝ))) (by simp) 0
  have hx : ∀ (j : Fin d) (c : ℝ), (volume : Measure (Phase d)) {p | p.1 j = c} = 0 :=
    fun j c => volume_setOf_clm_eq volume (posCoord j) (e := posUnit j)
      (by simp [posUnit]) c
  refine measure_union_null hv ((measure_biUnion_null_iff (to_countable _)).2 fun j _ => ?_)
  exact measure_union_null (hx j _) (hx j _)

lemma volume_image_badSet (L : ℝ) (i : Fin d) (s : Bool) :
    (volume : Measure (Phase d)) (flowBoxMap hμ hR L i s '' badSet L i) = 0 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun p _ => (hasFDerivAt_flowBoxMap hμ hR L i s p).differentiableAt.differentiableWithinAt)
    (volume_badSet L i)

/-! ## Santaló's formula -/

include hμ in
lemma measurable_liouvilleWeight_phase :
    Measurable fun q : Phase d => ENNReal.ofReal (liouvilleWeight d μ q.1) :=
  ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul hμ.continuous)).measurable.comp measurable_fst)

include hμ in
lemma measurableSet_cubeBand (L a b : ℝ) : MeasurableSet (cubeBand μ L a b) :=
  ((isOpen_openCube L).measurableSet.preimage measurable_fst).inter
    (measurableSet_Icc.preimage
      (contDiff_conformalEnergy (n := 0) (contDiff_zero.2 hμ.continuous)).continuous.measurable)

/-- **Santaló's formula** (flow-box form). For the conformal metric `e^{2μ} I`, a cube inside
`closedBall 0 R`, an energy band `[a, b] ⊆ [3/4, 5/4]` in which the flow is non-trapping, and any
measurable `f ≥ 0` on phase space:
`∫_{Q_L × [a,b]} f dLiouville = Σ_{i, s} ∫_{flowBoxDomain} e^{2dμ(y)} |v_i| f(φ_t(y, v)) dz dv`
with `y = facePoint z`, `t = faceTime z`. -/
theorem santalo_flowBox {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4) (hNT : IsNonTrappingBand hμ hR L a b)
    {f : Phase d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in cubeBand μ L a b, f q ∂(liouvillePhase d μ) =
      ∑ i : Fin d, ∑ s : Bool, ∫⁻ p in flowBoxDomain hμ hR L a b i s,
        ENNReal.ofReal (liouvilleWeight d μ (facePoint L i s p.1) * |p.2 i|) *
          f (flowBoxMap hμ hR L i s p) := by
  have hHaar : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set w : Phase d → ℝ≥0∞ := fun q => ENNReal.ofReal (liouvilleWeight d μ q.1)
  set D : Fin d × Bool → Set (Phase d) := fun k => flowBoxDomain hμ hR L a b k.1 k.2
  set U : Fin d × Bool → Set (Phase d) := fun k => flowBoxMap hμ hR L k.1 k.2 '' D k
  have hD : ∀ k, MeasurableSet (D k) := fun k => measurableSet_flowBoxDomain hμ hR L a b k.1 k.2
  have hU : ∀ k, MeasurableSet (U k) := fun k =>
    (hD k).image_of_continuousOn_injOn
      (fun p _ => (hasFDerivAt_flowBoxMap hμ hR L k.1 k.2 p).continuousAt.continuousWithinAt)
      (injOn_flowBoxMap hμ hR L a b k.1 k.2)
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [U, D, mem_image] at hx hx'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', h⟩ := hx'
    obtain ⟨h1, h2⟩ := face_eq_of_flowBoxMap_eq hμ hR hL hp hp' h.symm
    exact hne (by subst h1; subst h2; rfl)
  have hsub : (⋃ k, U k) ⊆ cubeBand μ L a b := by
    intro q hq
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
    exact flowBoxMap_mem_cubeBand hμ hR hp
  have hcov : cubeBand μ L a b \ (⋃ k, U k) ⊆
      ⋃ k : Fin d × Bool, flowBoxMap hμ hR L k.1 k.2 '' badSet L k.1 := by
    rintro q ⟨hq, hnot⟩
    obtain ⟨i, s, p, hp | hp, rfl⟩ := flowBox_cover hμ hR hL.le hRL ha hb hNT hq
    · exact absurd (mem_iUnion.2 ⟨(i, s), mem_image_of_mem _ hp⟩) hnot
    · exact mem_iUnion.2 ⟨(i, s), mem_image_of_mem _ hp⟩
  have hae : cubeBand μ L a b =ᵐ[volume] ⋃ k, U k := by
    refine ae_eq_set.2 ⟨measure_mono_null hcov (measure_iUnion_null fun k => ?_), ?_⟩
    · exact volume_image_badSet hμ hR L k.1 k.2
    · rw [Set.sdiff_eq_empty.2 hsub, measure_empty]
  rw [liouvillePhase, setLIntegral_withDensity_eq_setLIntegral_mul volume
      (measurable_liouvilleWeight_phase hμ) hf (measurableSet_cubeBand hμ L a b),
    setLIntegral_congr hae, lintegral_iUnion hU hdisj, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  change ∫⁻ q in flowBoxMap hμ hR L i s '' flowBoxDomain hμ hR L a b i s, (w * f) q = _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_flowBoxDomain hμ hR L a b i s)
      (fun p _ => (hasFDerivAt_flowBoxMap hμ hR L i s p).hasFDerivWithinAt)
      (injOn_flowBoxMap hμ hR L a b i s)]
  refine setLIntegral_congr_fun (measurableSet_flowBoxDomain hμ hR L a b i s) fun p hp => ?_
  have htraj := flowBoxDomain_traj_norm_le hμ hR hL.le hRL hp
  have ht0 : 0 ≤ faceTime L i s p.1 := hp.2.2.2.1.le
  have hyR : ‖(faceBase L i s p).1‖ ≤ R := faceBase_mem_closedBall hL.le hRL hp.1
  have hW : (cutoffField μ hR (faceBase L i s p)).1 = p.2 :=
    cutoffField_fst_of_band hR hyR ⟨ha.trans hp.2.2.1.1, hp.2.2.1.2.trans hb⟩
  have hdet := det_fderiv_flow_pos hμ hR ht0 htraj
  have hliou := liouvilleWeight_mul_det_flow hμ hR ht0 htraj
  have hvi : -faceSign s * p.2 i = |p.2 i| := by
    have h1 : |faceSign s * p.2 i| = |p.2 i| := by rw [abs_mul, abs_faceSign, one_mul]
    rw [← h1, abs_of_neg hp.2.1]; ring
  rw [det_flowBoxDeriv, hW, hvi, abs_mul, abs_of_pos hdet, abs_abs]
  simp only [Pi.mul_apply, w, flowBoxMap]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  change _ = liouvilleWeight d μ (faceBase L i s p).1 * |p.2 i|
  rw [← hliou]
  ring

/-! ## From flow-box time to the travel-time integral -/

/-- Fubini in the normal coordinate: integrating `G(p, faceTime p)` over phase space equals
integrating `∫ G(p, t) dt` over the unit slab `faceTime p ∈ (0, 1)`, when `G` does not see the
`i`-th position coordinate. -/
lemma lintegral_faceTime_eq (L : ℝ) (i : Fin d) (s : Bool) {G : Phase d × ℝ → ℝ≥0∞}
    (hG : Measurable G) (hinv : ∀ p (c : ℝ) t, G (p + c • posUnit i, t) = G (p, t)) :
    ∫⁻ p, G (p, faceTime L i s p.1) =
      ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
        ∫⁻ t, G (p, t) := by
  have hHaar : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hft : Measurable (fun p : Phase d => faceTime L i s p.1) := by
    unfold faceTime; fun_prop
  have hind : Measurable fun x : ℝ => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) x :=
    measurable_const.indicator measurableSet_Ioo
  have hshift : ∀ (p : Phase d) (u : ℝ),
      faceTime L i s (p + (-faceSign s * u) • posUnit i).1 = faceTime L i s p.1 + u := by
    intro p u
    simp only [faceTime, Prod.fst_add, Prod.smul_fst, posUnit, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    have := faceSign_mul_self s
    linear_combination u * this
  symm
  calc ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
          ∫⁻ t, G (p, t)
      = ∫⁻ p, ∫⁻ u, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
          G (p, faceTime L i s p.1 - u) := by
        refine lintegral_congr fun p => ?_
        have h := lintegral_sub_left_eq_self (fun t => G (p, t)) (faceTime L i s p.1)
          (μ := volume)
        rw [← h, ← lintegral_const_mul' _ _ (by unfold indicator; split_ifs <;> simp)]
    _ = ∫⁻ u, ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
          G (p, faceTime L i s p.1 - u) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hind.comp (hft.comp measurable_fst)).mul (hG.comp (measurable_fst.prodMk
          ((hft.comp measurable_fst).sub measurable_snd)))
    _ = ∫⁻ u, ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
          (faceTime L i s p.1 + u) * G (p, faceTime L i s p.1) := by
        refine lintegral_congr fun u => ?_
        rw [← lintegral_add_right_eq_self _ ((-faceSign s * u) • posUnit i)]
        refine lintegral_congr fun p => ?_
        simp only [hshift, add_sub_cancel_right, hinv]
    _ = ∫⁻ p, ∫⁻ u, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
          (faceTime L i s p.1 + u) * G (p, faceTime L i s p.1) := by
        refine (lintegral_lintegral_swap (Measurable.aemeasurable ?_)).symm
        exact (hind.comp ((hft.comp measurable_fst).add measurable_snd)).mul
          (hG.comp (measurable_fst.prodMk (hft.comp measurable_fst)))
    _ = ∫⁻ p, G (p, faceTime L i s p.1) := by
        refine lintegral_congr fun p => ?_
        rw [lintegral_mul_const (r := G (p, faceTime L i s p.1))
          (f := fun u => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1 + u))
          (hind.comp (measurable_const.add measurable_id))]
        have : ∫⁻ u, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
            (faceTime L i s p.1 + u) = 1 := by
          have h := lintegral_add_left_eq_self
            (fun u => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) u) (faceTime L i s p.1)
            (μ := volume)
          rw [h, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
          simp
        rw [this, one_mul]

/-- **Travel time** of a boundary point: `inf {t > 0 | x(t) ∉ Q_L}` (`0` if never). For an
interior point it is the exit time; for an inward boundary point it is the length of the chord. -/
noncomputable def travelTime (L : ℝ) (q : Phase d) : ℝ :=
  sInf {t | 0 < t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L}

/-- Inward boundary data of the face `(i, s)` in flow-box coordinates, with the time coordinate
cut to the unit slab `faceTime z ∈ (0, 1)` (so `dz` restricted here is `dσ(y)` on the face). -/
def faceSlab (L a b : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | facePoint L i s p.1 ∈ openFace L i s ∧ faceSign s * p.2 i < 0 ∧
    conformalEnergy μ (facePoint L i s p.1, p.2) ∈ Icc a b ∧ faceTime L i s p.1 ∈ Ioo 0 1}

/-- **Santaló boundary measure** on inward boundary data with energy in `[a, b]`:
`Σ_{faces} e^{2dμ(y)} |⟨ν, v⟩| dσ(y) dv`, as a measure on phase space supported on
`frontier Q_L × {a ≤ E ≤ b}`. -/
noncomputable def santaloMeasure (μ : Ed d → ℝ) (L a b : ℝ) : Measure (Phase d) :=
  ∑ i : Fin d, ∑ s : Bool,
    ((volume.restrict (faceSlab (μ := μ) L a b i s)).withDensity
      (fun p : Phase d => ENNReal.ofReal (liouvilleWeight d μ (facePoint L i s p.1) * |p.2 i|))).map
      (fun p : Phase d => (facePoint L i s p.1, p.2))

/-! ## Inflow chords -/

lemma facePoint_add_single (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) (c : ℝ) :
    facePoint L i s (z + c • EuclideanSpace.single i 1) = facePoint L i s z := by
  ext j
  by_cases hj : j = i
  · subst hj; simp only [facePoint_apply_self]
  · simp [facePoint_apply_ne L hj, hj]

lemma faceBase_add_posUnit (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) (c : ℝ) :
    faceBase L i s (p + c • posUnit i) = faceBase L i s p := by
  simp [faceBase, posUnit, facePoint_add_single]

lemma openFace_subset_frontier {L : ℝ} (hL : 0 < L) (i : Fin d) (s : Bool) :
    openFace L i s ⊆ frontier (openCube d L) := by
  intro y hy
  rw [(isOpen_openCube L).frontier_eq]
  refine ⟨?_, not_mem_openCube_of_mem_openFace hy⟩
  have hc : Continuous fun t : ℝ => y - (t * faceSign s) • EuclideanSpace.single i (1 : ℝ) := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ => y - (t * faceSign s) • EuclideanSpace.single i (1 : ℝ))
      (𝓝[>] 0) (𝓝 y) := by
    have := hc.continuousAt (x := 0) |>.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  refine mem_closure_of_tendsto hlim ?_
  have hmem : Ioo (0 : ℝ) L ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hL
  refine Filter.mem_of_superset hmem fun t ht j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one, hy.1]
    have hs := faceSign_mul_self s
    have : faceSign s * L / 2 - t * faceSign s = faceSign s * (L / 2 - t) := by ring
    rw [this, abs_mul, abs_faceSign, one_mul, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · simpa [PiLp.single_apply, hj] using hy.2 j hj

/-- Inward boundary data with energy in `[a, b]`: a point of an open face with velocity pointing
strictly into the cube. -/
def inflowSet (μ : Ed d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | (∃ i : Fin d, ∃ s : Bool, q.1 ∈ openFace L i s ∧ faceSign s * q.2 i < 0) ∧
    conformalEnergy μ q ∈ Icc a b}

lemma measurableSet_openFace (L : ℝ) (i : Fin d) (s : Bool) :
    MeasurableSet (openFace (d := d) L i s) := by
  have : openFace (d := d) L i s =
      {x | x i = faceSign s * L / 2} ∩ ⋂ j ∈ ({i}ᶜ : Set (Fin d)), {x : Ed d | |x j| < L / 2} := by
    ext; simp [openFace]
  rw [this]
  refine (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (MeasurableSet.biInter (to_countable _) fun j _ => measurableSet_lt (by fun_prop)
      measurable_const)

include hμ in
lemma measurableSet_inflowSet (L a b : ℝ) : MeasurableSet (inflowSet μ L a b) := by
  have hE := (contDiff_conformalEnergy (n := 0) (contDiff_zero.2 hμ.continuous)).continuous
  have : inflowSet μ L a b = (⋃ i : Fin d, ⋃ s : Bool,
      (Prod.fst ⁻¹' openFace L i s ∩ {q : Phase d | faceSign s * q.2 i < 0})) ∩
        (conformalEnergy μ ⁻¹' Icc a b) := by
    ext; simp [inflowSet]
  rw [this]
  exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s =>
    ((measurableSet_openFace L i s).preimage measurable_fst).inter
      (measurableSet_lt (by fun_prop) measurable_const)).inter
    (measurableSet_Icc.preimage hE.measurable)

include hμ in
lemma santaloMeasure_compl_inflowSet (L a b : ℝ) :
    santaloMeasure μ L a b (inflowSet μ L a b)ᶜ = 0 := by
  have hm := (measurableSet_inflowSet hμ L a b).compl
  simp only [santaloMeasure, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  intro i s
  have hg : Measurable (fun p : Phase d => (facePoint L i s p.1, p.2)) := by
    unfold facePoint; fun_prop
  rw [Measure.map_apply hg hm]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (hm.preimage hg)]
  convert measure_empty (μ := (volume : Measure (Phase d)))
  ext p
  constructor
  · rintro ⟨hc, hp⟩
    exact absurd ⟨⟨i, s, hp.1, hp.2.1⟩, hp.2.2.1⟩ hc
  · intro h; exact h.elim

include hμ in
lemma ae_mem_inflowSet (L a b : ℝ) : ∀ᵐ q ∂(santaloMeasure μ L a b), q ∈ inflowSet μ L a b :=
  ae_iff.2 (by simpa [compl_def] using santaloMeasure_compl_inflowSet hμ L a b)

/-- If the trajectory is inside the cube up to time `t₀`, it leaves after `t₀`, at the travel
time, and the travel time is attained. -/
lemma travelTime_spec {L a b : ℝ} (hNT : IsNonTrappingBand hμ hR L a b) {q : Phase d}
    (hE : conformalEnergy μ q ∈ Icc a b) {t₀ : ℝ} (ht₀ : t₀ ∈ insideTimes hμ hR L q) :
    t₀ < travelTime hμ hR L q ∧
      (conformalGeodesicFlow hμ hR (travelTime hμ hR L q) q).1 ∉ openCube d L := by
  set S := {t | 0 < t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L}
  have hin0 := ht₀.2 t₀ ⟨ht₀.1, le_rfl⟩
  obtain ⟨t₁, ht₁, hout⟩ := hNT _ hin0 (by rw [conformalGeodesicFlow_energy]; exact hE)
  rw [← conformalGeodesicFlow_add] at hout
  have hgt : ∀ u ∈ S, t₀ < u := fun u hu => by
    by_contra h; push Not at h; exact hu.2 (ht₀.2 u ⟨hu.1, h⟩)
  have hS : S = {t | t₀ ≤ t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L} := by
    ext u; constructor
    · intro hu; exact ⟨(hgt u hu).le, hu.2⟩
    · intro hu
      refine ⟨ht₀.1.trans_le hu.1, hu.2⟩
  have hcl : IsClosed S := by
    rw [hS]
    exact (isClosed_le continuous_const continuous_id).inter
      ((isOpen_openCube L).isClosed_compl.preimage (continuous_flow_fst hμ hR q))
  have hmem : travelTime hμ hR L q ∈ S :=
    hcl.csInf_mem ⟨t₁ + t₀, by linarith [ht₀.1], hout⟩ ⟨0, fun _ hu => hu.1.le⟩
  exact ⟨hgt _ hmem, hmem.2⟩

lemma insideTimes_eq_Ioo {L a b : ℝ} (hNT : IsNonTrappingBand hμ hR L a b) {q : Phase d}
    (hE : conformalEnergy μ q ∈ Icc a b) :
    insideTimes hμ hR L q = Ioo 0 (travelTime hμ hR L q) := by
  set S := {t | 0 < t ∧ (conformalGeodesicFlow hμ hR t q).1 ∉ openCube d L}
  have hbdd : BddBelow S := ⟨0, fun _ hu => hu.1.le⟩
  ext t
  constructor
  · intro ht
    exact ⟨ht.1, (travelTime_spec hμ hR hNT hE ht).1⟩
  · rintro ⟨ht0, ht⟩
    refine ⟨ht0, fun u hu => ?_⟩
    by_contra hout
    exact absurd ((csInf_le hbdd ⟨hu.1, hout⟩).trans hu.2) (not_le.2 ht)

lemma inflowChord_of_mem {L a b : ℝ} (hL : 0 < L) (hNT : IsNonTrappingBand hμ hR L a b)
    {q : Phase d} (hq : q ∈ inflowSet μ L a b) :
    q.1 ∈ frontier (openCube d L) ∧
      conformalEnergy μ q ∈ Icc a b ∧ 0 ≤ travelTime hμ hR L q ∧
      (∀ t ∈ Ioo 0 (travelTime hμ hR L q), (conformalGeodesicFlow hμ hR t q).1 ∈ openCube d L) ∧
      (conformalGeodesicFlow hμ hR (travelTime hμ hR L q) q).1 ∈ frontier (openCube d L) := by
  obtain ⟨⟨i, s, hface, _⟩, hE⟩ := hq
  have hfr := openFace_subset_frontier hL i s hface
  have hnn : 0 ≤ travelTime hμ hR L q := Real.sInf_nonneg fun _ hu => hu.1.le
  have hins := insideTimes_eq_Ioo hμ hR hNT hE
  have hin : ∀ t ∈ Ioo 0 (travelTime hμ hR L q),
      (conformalGeodesicFlow hμ hR t q).1 ∈ openCube d L := fun t ht => by
    rw [← hins] at ht; exact ht.2 t ⟨ht.1, le_rfl⟩
  refine ⟨hfr, hE, hnn, hin, ?_⟩
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, conformalGeodesicFlow_zero]; exact hfr
  · set τ := travelTime hμ hR L q
    have hhalf : τ / 2 ∈ insideTimes hμ hR L q := by rw [hins]; constructor <;> linarith
    have hout := (travelTime_spec hμ hR hNT hE hhalf).2
    rw [(isOpen_openCube L).frontier_eq]
    refine ⟨?_, hout⟩
    have hc := (continuous_flow_fst hμ hR q).continuousWithinAt (s := Ioo 0 τ) (x := τ)
    have hne : (𝓝[Ioo 0 τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos.ne]
      exact ⟨hpos.le, le_rfl⟩
    exact mem_closure_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t ht => hin t ht)

/-- **Santaló's formula** (boundary-measure form): for every measurable `F ≥ 0` on phase space,
`∫_{Q_L × [a,b]} F dLiouville = ∫_{∂₊} ∫_0^{τ(q)} F(φ_t q) dt dsantaloMeasure(q)`. -/
theorem santalo {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4) (hNT : IsNonTrappingBand hμ hR L a b)
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in cubeBand μ L a b, F q ∂(liouvillePhase d μ) =
      ∫⁻ q, (∫⁻ t in Ioo 0 (travelTime hμ hR L q), F (conformalGeodesicFlow hμ hR t q))
        ∂(santaloMeasure μ L a b) := by
  set M := {x : Phase d × ℝ | x.2 ∈ insideTimes hμ hR L x.1}
  have hM : MeasurableSet M := measurableSet_insideGraph hμ hR L
  have hFφ : Measurable fun x : Phase d × ℝ => F (conformalGeodesicFlow hμ hR x.2 x.1) :=
    hF.comp (continuous_jointFlow hμ hR).measurable
  set Φ' : Phase d → ℝ≥0∞ := fun q =>
    ∫⁻ t, M.indicator (fun x => F (conformalGeodesicFlow hμ hR x.2 x.1)) (q, t)
  have hΦ' : Measurable Φ' := (hFφ.indicator hM).lintegral_prod_right'
  have hΦeq : ∀ q, q ∈ inflowSet μ L a b →
      ∫⁻ t in Ioo 0 (travelTime hμ hR L q), F (conformalGeodesicFlow hμ hR t q) = Φ' q := by
    intro q hq
    rw [← insideTimes_eq_Ioo hμ hR hNT hq.2]
    change ∫⁻ t in Prod.mk q ⁻¹' M, F (conformalGeodesicFlow hμ hR t q) = Φ' q
    rw [← lintegral_indicator (measurable_prodMk_left hM)]
    rfl
  rw [lintegral_congr_ae ((ae_mem_inflowSet hμ L a b).mono fun q hq => hΦeq q hq),
    santalo_flowBox hμ hR hL hRL ha hb hNT hF]
  simp only [santaloMeasure]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hg : Measurable (fun p : Phase d => (facePoint L i s p.1, p.2)) := by
    unfold facePoint; fun_prop
  have hfb : Measurable (fun p : Phase d => faceBase L i s p) := hg
  have hft : Measurable (fun p : Phase d => faceTime L i s p.1) := by
    unfold faceTime; fun_prop
  set K : Phase d → ℝ≥0∞ := fun y => ENNReal.ofReal (liouvilleWeight d μ y.1 * |y.2 i|)
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    (((Real.continuous_exp.comp (continuous_const.mul hμ.continuous)).measurable.comp
      measurable_fst).mul ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_snd).abs.measurable))
  set B0 : Set (Phase d) := {y | y.1 ∈ openFace L i s ∧ faceSign s * y.2 i < 0 ∧
    conformalEnergy μ y ∈ Icc a b}
  have hB0 : MeasurableSet B0 := by
    have hE := (contDiff_conformalEnergy (n := 0) (contDiff_zero.2 hμ.continuous)).continuous
    exact ((measurableSet_openFace L i s).preimage measurable_fst).inter
      ((measurableSet_lt (measurable_const.mul (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)).comp continuous_snd).measurable) measurable_const).inter
        (measurableSet_Icc.preimage hE.measurable))
  set G : Phase d × ℝ → ℝ≥0∞ := fun x => B0.indicator K (faceBase L i s x.1) *
    M.indicator (fun y => F (conformalGeodesicFlow hμ hR y.2 y.1)) (faceBase L i s x.1, x.2)
  have hG : Measurable G :=
    ((hK.indicator hB0).comp (hfb.comp measurable_fst)).mul
      ((hFφ.indicator hM).comp ((hfb.comp measurable_fst).prodMk measurable_snd))
  have hGinv : ∀ p (c : ℝ) t, G (p + c • posUnit i, t) = G (p, t) := fun p c t => by
    simp only [G, faceBase_add_posUnit]
  have key := lintegral_faceTime_eq L i s hG hGinv
  rw [lintegral_map hΦ' hg, lintegral_withDensity_eq_lintegral_mul _
    (g := fun p : Phase d => Φ' (facePoint L i s p.1, p.2))
    (f := fun p : Phase d => ENNReal.ofReal (liouvilleWeight d μ (facePoint L i s p.1) * |p.2 i|))
    (hK.comp hfb) (hΦ'.comp hg),
    ← lintegral_indicator (measurableSet_flowBoxDomain hμ hR L a b i s)]
  have hslab : MeasurableSet (faceSlab (μ := μ) L a b i s) := by
    have : faceSlab (μ := μ) L a b i s =
        (fun p : Phase d => faceBase L i s p) ⁻¹' B0 ∩
          (fun p : Phase d => faceTime L i s p.1) ⁻¹' Ioo 0 1 := by
      ext p; simp only [faceSlab, B0, mem_ofPred_eq, mem_inter_iff, mem_preimage, faceBase]
      tauto
    rw [this]; exact (hB0.preimage hfb).inter (measurableSet_Ioo.preimage hft)
  calc ∫⁻ p, (flowBoxDomain hμ hR L a b i s).indicator (fun p =>
          ENNReal.ofReal (liouvilleWeight d μ (facePoint L i s p.1) * |p.2 i|) *
            F (flowBoxMap hμ hR L i s p)) p
      = ∫⁻ p, G (p, faceTime L i s p.1) := by
        refine lintegral_congr fun p => ?_
        have hdom : p ∈ flowBoxDomain hμ hR L a b i s ↔ faceBase L i s p ∈ B0 ∧
            (faceBase L i s p, faceTime L i s p.1) ∈ M := by
          simp only [flowBoxDomain, B0, M, faceBase, mem_ofPred_eq]; tauto
        simp only [G]
        by_cases h1 : faceBase L i s p ∈ B0
        · by_cases h2 : (faceBase L i s p, faceTime L i s p.1) ∈ M
          · rw [indicator_of_mem (hdom.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
            rfl
          · rw [indicator_of_notMem (fun h => h2 (hdom.1 h).2), indicator_of_notMem h2, mul_zero]
        · rw [indicator_of_notMem (fun h => h1 (hdom.1 h).1), indicator_of_notMem h1, zero_mul]
    _ = ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
          ∫⁻ t, G (p, t) := key
    _ = ∫⁻ p, ((K ∘ fun p : Phase d => (facePoint L i s p.1, p.2)) *
          (Φ' ∘ fun p : Phase d => (facePoint L i s p.1, p.2))) p
          ∂(volume.restrict (faceSlab (μ := μ) L a b i s)) := by
        rw [← lintegral_indicator hslab]
        refine lintegral_congr fun p => ?_
        simp only [G, Φ']
        rw [lintegral_const_mul _ (f := fun t => M.indicator
          (fun y => F (conformalGeodesicFlow hμ hR y.2 y.1)) (faceBase L i s p, t))
          ((hFφ.indicator hM).comp measurable_prodMk_left)]
        have hsl : p ∈ faceSlab (μ := μ) L a b i s ↔ faceBase L i s p ∈ B0 ∧
            faceTime L i s p.1 ∈ Ioo (0 : ℝ) 1 := by
          simp only [faceSlab, B0, faceBase, mem_ofPred_eq]; tauto
        by_cases h1 : faceBase L i s p ∈ B0
        · by_cases h2 : faceTime L i s p.1 ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem (hsl.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2,
              one_mul]
            rfl
          · rw [indicator_of_notMem (fun h => h2 (hsl.1 h).2), indicator_of_notMem h2, zero_mul]
        · rw [indicator_of_notMem (fun h => h1 (hsl.1 h).1), indicator_of_notMem h1, zero_mul,
            mul_zero]

include hμ in
/-- The Santaló measure lives on inward boundary data with energy in `[a, b]`. -/
theorem santaloMeasure_ae_support {L a b : ℝ} (hL : 0 < L) :
    ∀ᵐ q ∂(santaloMeasure μ L a b), q.1 ∈ frontier (openCube d L) ∧
      conformalEnergy μ q ∈ Icc a b :=
  (ae_mem_inflowSet hμ L a b).mono fun q hq => by
    obtain ⟨⟨i, s, hface, _⟩, hE⟩ := hq
    exact ⟨openFace_subset_frontier hL i s hface, hE⟩

/-- Almost every Santaló boundary point is the start of an inflow chord: it is on the boundary
with energy in `[a, b]`, the trajectory is inside the cube for `0 < t < travelTime`, and at
`travelTime` it is back on the boundary. -/
theorem santaloMeasure_ae_inflowChord {L a b : ℝ} (hL : 0 < L)
    (hNT : IsNonTrappingBand hμ hR L a b) :
    ∀ᵐ q ∂(santaloMeasure μ L a b), q.1 ∈ frontier (openCube d L) ∧
      conformalEnergy μ q ∈ Icc a b ∧ 0 ≤ travelTime hμ hR L q ∧
      (∀ t ∈ Ioo 0 (travelTime hμ hR L q), (conformalGeodesicFlow hμ hR t q).1 ∈ openCube d L) ∧
      (conformalGeodesicFlow hμ hR (travelTime hμ hR L q) q).1 ∈ frontier (openCube d L) :=
  (ae_mem_inflowSet hμ L a b).mono fun _ hq => inflowChord_of_mem hμ hR hL hNT hq

/-! ## The volume form -/

/-- The velocity shell `{v | a ≤ e^{2μ(x)} |v|² ≤ b}` over `x`. -/
lemma volume_energyShell (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (x : Ed d) :
    (volume : Measure (Ed d)) {v | conformalEnergy μ (x, v) ∈ Icc a b} =
      ENNReal.ofReal ((Real.sqrt b ^ d - Real.sqrt a ^ d) * Real.exp (-(d * μ x))) *
        volume (ball (0 : Ed d) 1) := by
  have : Nontrivial (Ed d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  set e := Real.exp (-μ x)
  have he : 0 < e := Real.exp_pos _
  have he2 : Real.exp (2 * μ x) * e ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have hed : e ^ d = Real.exp (-(d * μ x)) := by rw [← Real.exp_nat_mul]; ring_nf
  rcases le_or_gt a b with hab | hab
  · have hb : 0 ≤ b := ha.trans hab
    set r₁ := Real.sqrt a * e
    set r₂ := Real.sqrt b * e
    have hr₁ : 0 ≤ r₁ := by positivity
    have hr₁₂ : r₁ ≤ r₂ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) he.le
    have hshell : {v : Ed d | conformalEnergy μ (x, v) ∈ Icc a b} =
        closedBall 0 r₂ \ ball 0 r₁ := by
      ext v
      simp only [conformalEnergy, mem_ofPred_eq, mem_Icc, Set.mem_sdiff, mem_closedBall,
        dist_zero_right, mem_ball, not_lt]
      have hn := norm_nonneg v
      have k1 : r₁ ^ 2 = a * e ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
      have k2 : r₂ ^ 2 = b * e ^ 2 := by rw [mul_pow, Real.sq_sqrt hb]
      have hx : 0 < Real.exp (2 * μ x) := Real.exp_pos _
      rw [← sq_le_sq₀ hr₁ hn, ← sq_le_sq₀ hn (by positivity), k1, k2]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg e)]
        · nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg e)]
      · rintro ⟨h1, h2⟩
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left h2 hx.le]
        · nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
    rw [hshell, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁₂))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall _ _ (hr₁.trans hr₁₂), Measure.addHaar_ball _ _ hr₁,
      finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 2
    simp only [r₁, r₂, mul_pow, ← hed]
    ring
  · have hempty : {v : Ed d | conformalEnergy μ (x, v) ∈ Icc a b} = ∅ := by
      ext v; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h; linarith
    have hneg : (Real.sqrt b ^ d - Real.sqrt a ^ d) * Real.exp (-(d * μ x)) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have := pow_le_pow_left₀ (Real.sqrt_nonneg b) (Real.sqrt_le_sqrt hab.le) d
      linarith
    rw [hempty, measure_empty, ENNReal.ofReal_of_nonpos hneg, zero_mul]

include hμ in
/-- Liouville integral of a function of position over the cube band:
`∫_{Q × [a,b]} g(x) e^{2dμ} dx dv = c ∫_Q g e^{dμ} dx`. -/
lemma lintegral_cubeBand_fst {L a b : ℝ} (ha : 0 < a) {g : Ed d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q in cubeBand μ L a b, g q.1 ∂(liouvillePhase d μ) =
      (ENNReal.ofReal (Real.sqrt b ^ d - Real.sqrt a ^ d) * volume (ball (0 : Ed d) 1)) *
        ∫⁻ x in openCube d L, g x * ENNReal.ofReal (Real.exp (d * μ x)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : cubeBand μ L a b = ∅ := by
      ext q
      simp only [cubeBand, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, -⟩
      have : q.2 = 0 := Subsingleton.elim _ _
      simp [conformalEnergy, this] at h1
      linarith
    simp [this]
  have hw := measurable_liouvilleWeight_phase hμ (d := d)
  have hcb := measurableSet_cubeBand hμ (d := d) L a b
  have hE := (contDiff_conformalEnergy (n := 0) (contDiff_zero.2 hμ.continuous)).continuous
  rw [liouvillePhase, setLIntegral_withDensity_eq_setLIntegral_mul _ (g := fun q : Phase d => g q.1)
    hw (hg.comp measurable_fst) hcb, ← lintegral_indicator hcb, Measure.volume_eq_prod,
    lintegral_prod _ ((hw.mul (show Measurable fun q : Phase d => g q.1 from
      hg.comp measurable_fst)).indicator hcb).aemeasurable,
    ← lintegral_indicator (isOpen_openCube L).measurableSet,
    ← lintegral_const_mul _ (f := (openCube d L).indicator
      (fun x => g x * ENNReal.ofReal (Real.exp (d * μ x))))
      ((hg.mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hμ.continuous)).measurable)).indicator
        (isOpen_openCube L).measurableSet)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ openCube d L
  · have hset : MeasurableSet {v : Ed d | conformalEnergy μ (x, v) ∈ Icc a b} :=
      measurableSet_Icc.preimage (hE.comp (Continuous.prodMk_right x)).measurable
    have : (fun v => (cubeBand μ L a b).indicator
        ((fun q : Phase d => ENNReal.ofReal (liouvilleWeight d μ q.1)) * fun q => g q.1) (x, v)) =
        {v : Ed d | conformalEnergy μ (x, v) ∈ Icc a b}.indicator
          (fun _ => ENNReal.ofReal (liouvilleWeight d μ x) * g x) := by
      funext v; simp [indicator, cubeBand, hx]
    rw [this, lintegral_indicator_const hset, volume_energyShell hd ha.le, indicator_of_mem hx]
    simp only [liouvilleWeight]
    rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
    have h : ENNReal.ofReal (Real.exp (2 * d * μ x)) * ENNReal.ofReal (Real.exp (-(d * μ x))) =
        ENNReal.ofReal (Real.exp (d * μ x)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    calc _ = (ENNReal.ofReal (Real.exp (2 * d * μ x)) * ENNReal.ofReal (Real.exp (-(d * μ x)))) *
          (ENNReal.ofReal (Real.sqrt b ^ d - Real.sqrt a ^ d) * volume (ball (0 : Ed d) 1) *
            g x) := by ring
      _ = _ := by rw [h]; ring
  · rw [indicator_of_notMem hx]
    have : (fun v => (cubeBand μ L a b).indicator
        ((fun q : Phase d => ENNReal.ofReal (liouvilleWeight d μ q.1)) * fun q => g q.1) (x, v)) =
        fun _ => 0 := by
      funext v; simp [indicator, cubeBand, hx]
    rw [this, lintegral_zero, mul_zero]

/-- **Santaló's formula, volume form** (the shape used by Mukhometov's argument): for continuous
`f ≥ 0` on `ℝ^d`, with `c = vol(B¹) (b^{d/2} - a^{d/2})` the velocity volume of the band,
`∫_{∂₊} ∫_0^{τ} f(x(t)) dt = c ∫_{Q_L} f e^{dμ} dx` (`e^{dμ} dx` = Riemannian volume of `g`). -/
theorem santalo_volume {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4) (hNT : IsNonTrappingBand hμ hR L a b)
    (f : Ed d → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ q, (∫⁻ t in Ioo 0 (travelTime hμ hR L q),
        ENNReal.ofReal (f (conformalGeodesicFlow hμ hR t q).1)) ∂(santaloMeasure μ L a b) =
      (ENNReal.ofReal (Real.sqrt b ^ d - Real.sqrt a ^ d) * volume (ball (0 : Ed d) 1)) *
        ∫⁻ x in openCube d L, ENNReal.ofReal (f x * Real.exp (d * μ x)) := by
  have hF : Measurable fun q : Phase d => ENNReal.ofReal (f q.1) :=
    ENNReal.measurable_ofReal.comp (hf.measurable.comp measurable_fst)
  rw [← santalo hμ hR hL hRL ha hb hNT hF,
    lintegral_cubeBand_fst hμ (g := fun x => ENNReal.ofReal (f x)) (by linarith)
      (ENNReal.measurable_ofReal.comp hf.measurable)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (hf0 x)]

/-- The band constant is finite and, for `a < b` and `d ≥ 1`, nonzero. -/
theorem santaloConst_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hd : 0 < d) :
    ENNReal.ofReal (Real.sqrt b ^ d - Real.sqrt a ^ d) * volume (ball (0 : Ed d) 1) ≠ 0 ∧
      ENNReal.ofReal (Real.sqrt b ^ d - Real.sqrt a ^ d) * volume (ball (0 : Ed d) 1) ≠ ⊤ := by
  have hlt : Real.sqrt a ^ d < Real.sqrt b ^ d :=
    pow_lt_pow_left₀ (Real.sqrt_lt_sqrt ha hab) (Real.sqrt_nonneg _) hd.ne'
  refine ⟨mul_ne_zero (by simpa using hlt) (measure_ball_pos _ _ one_pos).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩

lemma conformalSpray_smul (μ : Ed d → ℝ) (x v : Ed d) (r : ℝ) :
    conformalSpray μ (x, r • v) =
      (r • (conformalSpray μ (x, v)).1, r ^ 2 • (conformalSpray μ (x, v)).2) := by
  simp only [conformalSpray, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, smul_add, smul_smul]
  congr 1
  congr 1; ring_nf

/-- Unit-shell non-trapping implies non-trapping in the band `[3/4, 5/4]` (scaling `v ↦ r v`). -/
theorem IsNonTrapping.band {L T : ℝ} (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT : IsNonTrapping hμ hR L T) : IsNonTrappingBand hμ hR L (3 / 4) (5 / 4) := by
  intro q hq hE
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exfalso
      have : q.2 = 0 := Subsingleton.elim _ _
      have h0 : conformalEnergy μ q = 0 := by simp [conformalEnergy, this]
      rw [h0] at hE; linarith [hE.1]
    · exact h
  set r := Real.sqrt (conformalEnergy μ q)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith [hE.1])
  have hr2 : r ^ 2 = conformalEnergy μ q := Real.sq_sqrt (by linarith [hE.1])
  set q₁ : Phase d := (q.1, r⁻¹ • q.2)
  have hE₁ : conformalEnergy μ q₁ = 1 := by
    have h1 : conformalEnergy μ q₁ = conformalEnergy μ q * (r ^ 2)⁻¹ := by
      simp only [conformalEnergy, q₁, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        mul_pow, inv_pow]
      ring
    rw [h1, hr2, mul_inv_cancel₀ (by linarith [hE.1])]
  obtain ⟨h0, hout⟩ := exitTime_mem hμ hR hNT (q := q₁) (subset_closure hq) hE₁
  set τ := exitTime hμ hR L q₁
  have hpos := exitTime_pos hμ hR hNT (q := q₁) hq hE₁
  have hcl : ∀ u ∈ Icc 0 τ, (conformalGeodesicFlow hμ hR u q₁).1 ∈ closure (openCube d L) := by
    intro u hu
    rcases hu.2.lt_or_eq with h | h
    · exact subset_closure (mem_openCube_of_lt_exitTime hμ hR hu.1 h)
    · rw [h]; exact frontier_subset_closure (exitTime_mem_frontier hμ hR hNT (q := q₁) hq hE₁)
  have hball : ∀ u ∈ Icc 0 τ, ‖(conformalGeodesicFlow hμ hR u q₁).1‖ ≤ R := fun u hu => by
    have := norm_le_of_mem_closure_openCube hd (hcl u hu); linarith
  -- the rescaled unit-speed curve solves the cut-off ODE from `q`
  set γ : ℝ → Phase d := fun u =>
    ((conformalGeodesicFlow hμ hR (r * u) q₁).1, r • (conformalGeodesicFlow hμ hR (r * u) q₁).2)
  have hγ0 : γ 0 = q := by
    simp only [γ, mul_zero, conformalGeodesicFlow_zero, q₁, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul]
  have hγ : ∀ u ∈ Icc 0 (τ / r), HasDerivAt γ (cutoffField μ hR (γ u)) u := by
    intro u hu
    have hru : r * u ∈ Icc 0 τ := ⟨by nlinarith [hu.1], by
      have := hu.2; rw [le_div_iff₀ hr] at this; linarith⟩
    have hW := conformalGeodesicFlow_hasDerivAt hμ hR q₁ (r * u)
    have hE1 : conformalEnergy μ (conformalGeodesicFlow hμ hR (r * u) q₁) = 1 := by
      rw [conformalGeodesicFlow_energy, hE₁]
    rw [cutoffField_eq_spray hR (hball _ hru) hE1] at hW
    have hc : HasDerivAt (fun u => conformalGeodesicFlow hμ hR (r * u) q₁)
        (r • conformalSpray μ (conformalGeodesicFlow hμ hR (r * u) q₁)) u := by
      have := hW.scomp u ((hasDerivAt_id u).const_mul r)
      rw [mul_one] at this
      exact this
    set Lr : Phase d →L[ℝ] Phase d :=
      (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod (r • ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
    have hd' := Lr.hasFDerivAt.comp_hasDerivAt u hc
    have hγE : conformalEnergy μ (γ u) = r ^ 2 := by
      simp only [γ, conformalEnergy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
      have := hE1; simp only [conformalEnergy] at this
      nlinarith [this]
    have hγR : ‖(γ u).1‖ ≤ R := hball _ hru
    have hfield : (cutoffField μ hR (γ u)) = conformalSpray μ (γ u) := by
      have hχ : spaceBump hR (γ u).1 = 1 :=
        (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hγR)
      have hψ : energyBump (conformalEnergy μ (γ u)) = 1 := by
        refine energyBump.one_of_mem_closedBall ?_
        rw [hγE, hr2, mem_closedBall, Real.dist_eq, abs_le]
        simp only [energyBump]
        constructor <;> linarith [hE.1, hE.2]
      simp [cutoffField, hχ, hψ]
    rw [hfield]
    have hfun : γ = Lr ∘ fun u => conformalGeodesicFlow hμ hR (r * u) q₁ := by
      funext u; simp [γ, Lr]
    rw [hfun]
    refine hd'.congr_deriv ?_
    simp only [Function.comp_apply, Lr, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd', map_smul]
    rw [conformalSpray_smul]
    simp only [Prod.smul_mk, smul_smul, Prod.mk.eta, sq]
  obtain ⟨_, K, _, hK⟩ := cutoffField_bounds hμ hR
  have hKflow := (cutoffField_bounds hμ hR).choose_spec.choose_spec.2
  have heq : ∀ u ∈ Icc 0 (τ / r), γ u = conformalGeodesicFlow hμ hR u q := by
    refine fun u hu => ODE_solution_unique_of_mem_Icc_right (v := fun _ => cutoffField μ hR)
      (s := fun _ => univ) (fun _ _ => hKflow.lipschitzOnWith)
      (fun u hu => (hγ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hγ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun u _ => (conformalGeodesicFlow_hasDerivAt hμ hR q u).continuousAt.continuousWithinAt)
      (fun u _ => (conformalGeodesicFlow_hasDerivAt hμ hR q u).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (by rw [hγ0, conformalGeodesicFlow_zero]) hu
  refine ⟨τ / r, div_nonneg h0 hr.le, ?_⟩
  rw [← heq _ ⟨div_nonneg h0 hr.le, le_rfl⟩]
  simp only [γ, mul_div_cancel₀ _ hr.ne']
  exact hout

end Flow

end MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
