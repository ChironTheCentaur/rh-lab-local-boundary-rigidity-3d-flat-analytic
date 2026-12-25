/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricLiouville3D
public import MathlibExt.Analysis.Scattering.MetricExitTime3D
public import MathlibExt.Analysis.Scattering.ConformalSantalo3D

/-!
# Santaló's Formula for a General Metric on a Cube (AH66H, rung G4)

For the Hamiltonian flow `φ = hamFlow` of a smooth Hamiltonian `H(x, ξ)` that is even in `ξ`
(in particular the geodesic Hamiltonian `½ ⟨ξ, G(x) ξ⟩` of an arbitrary smooth metric
`g = G⁻¹`, no conformal structure), and the open cube `Q_L = (-L/2, L/2)^d`, Santaló's formula
writes the phase-space integral over `Q_L × {a ≤ H ≤ b}` as an integral over inward boundary
data of the integral along the trajectory:

  `∫_{Q × band} F dx dξ = Σ_faces ∫_{y ∈ face} ∫_{ξ inward} |∂_{ξ_i} H(y, ξ)|
      ∫_0^{τ(y, ξ)} F(φ_t(y, ξ)) dt dξ dσ(y)`.

In momentum coordinates the invariant measure is plain `dx dξ` (G2, `det_fderiv_hamFlow`), and
the boundary weight is the normal component of the velocity `ẋ = ∂_ξ H` (for the metric case,
`(G(y) ξ)_i`). Inward means `faceSign s * ∂_{ξ_i} H < 0`.

The flow-box geometry (`facePoint`, `faceTime`, `openFace`, `lintegral_faceTime_eq`, ...) is
reused from the conformal file `ConformalSantalo3D` (AH66S, #1028). New here: the badSet
`{∂_{ξ_i} H = 0}` is not a hyperplane, and is shown null by Fubini over the face point under
`MomGradNondeg H` (proved for every cometric, `momGradNondeg_metricHam`).

## Main results
* `santaloH_flowBox`, `santaloH`: Santaló's formula for any smooth even `H` with
  `MomGradNondeg H`, band `[a, b] ⊆ [3/8, 5/8]`, non-trapping in the band
  (`IsNonTrappingBandH`).
* `santaloMeasureH_ae_inflowChord`: a.e. Santaló point starts an inflow chord.
* `lintegral_cubeBandH_fst`, `santaloH_volume`: `∫_{∂₊} ∫_0^τ f(x(t)) dt = ∫_Q f(x) |S_x| dx`
  with `S_x = {ξ | H(x, ξ) ∈ [a, b]}`.
* `volume_metricShell`: for a cometric, `|S_x| = vol(B¹) ((2b)^{d/2} - (2a)^{d/2}) / √det G(x)`
  (spectral theorem), so `santalo_volume_metric` is the Riemannian volume form
  `∫_{∂₊} ∫_0^τ f = c ∫_Q f √det g dx`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-- The phase-space region `Q_L × {a ≤ H ≤ b}`. -/
def cubeBandH (H : Phase d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | q.1 ∈ openCube d L ∧ H q ∈ Icc a b}

/-- **Non-degenerate velocity** (hypothesis on `H`): for every base point and every coordinate,
the momenta with vanishing `i`-th velocity component form a null set. -/
def MomGradNondeg (H : Phase d → ℝ) : Prop :=
  ∀ (x : Ed d) (i : Fin d), (volume : Measure (Ed d)) {ξ | momGrad H (x, ξ) i = 0} = 0

/-- Inward boundary data of the face `(i, s)` in flow-box coordinates, with the time coordinate
cut to the unit slab `faceTime z ∈ (0, 1)` (so `dz` restricted here is `dσ(y)` on the face). -/
def faceSlabH (H : Phase d → ℝ) (L a b : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | facePoint L i s p.1 ∈ openFace L i s ∧ faceSign s * momGrad H (faceBase L i s p) i < 0 ∧
    H (faceBase L i s p) ∈ Icc a b ∧ faceTime L i s p.1 ∈ Ioo 0 1}

/-- **Santaló boundary measure** of `H` on inward boundary data with energy in `[a, b]`:
`Σ_{faces} |∂_{ξ_i} H(y, ξ)| dσ(y) dξ` (normal velocity times surface measure times momentum
measure), as a measure on phase space supported on `frontier Q_L × {a ≤ H ≤ b}`. -/
noncomputable def santaloMeasureH (H : Phase d → ℝ) (L a b : ℝ) : Measure (Phase d) :=
  ∑ i : Fin d, ∑ s : Bool,
    ((volume.restrict (faceSlabH H L a b i s)).withDensity
      (fun p : Phase d => ENNReal.ofReal |momGrad H (faceBase L i s p) i|)).map
      (fun p : Phase d => faceBase L i s p)

/-- Inward boundary data with energy in `[a, b]`: a point of an open face whose velocity
`∂_ξ H` points strictly into the cube. -/
def inflowSetH (H : Phase d → ℝ) (L a b : ℝ) : Set (Phase d) :=
  {q | (∃ i : Fin d, ∃ s : Bool, q.1 ∈ openFace L i s ∧ faceSign s * momGrad H q i < 0) ∧
    H q ∈ Icc a b}

lemma momGrad_fst_hamCutoffField {H : Phase d → ℝ} {R : ℝ} (hR : 0 < R) {q : Phase d}
    (hq : ‖q.1‖ ≤ R) (hH : H q ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    (hamCutoffField H hR q).1 = momGrad H q := by
  rw [hamCutoffField_eq_field H hR hq hH]; rfl

section Flow

variable {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) {R : ℝ} (hR : 0 < R)
  (hc : IsCoerciveOn H R)

include hH in
lemma continuous_momGrad : Continuous (momGrad H) := by
  have hH' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) H := by simpa using hH
  exact (contDiff_momGrad hH').continuous

/-- Times `t > 0` such that the trajectory of `q` is in the open cube on all of `(0, t]`. -/
def insideTimesH (L : ℝ) (q : Phase d) : Set ℝ :=
  {t | 0 < t ∧ ∀ s ∈ Ioc 0 t, (hamFlow hH hR hc s q).1 ∈ openCube d L}

/-- Flow-box map of the face `(i, s)`: `(z, ξ) ↦ φ_{faceTime z}(facePoint z, ξ)`. -/
noncomputable def hamFlowBoxMap (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) : Phase d :=
  hamFlow hH hR hc (faceTime L i s p.1) (faceBase L i s p)

/-- Flow-box domain of the face `(i, s)`: the face point is on the open face, the velocity
`∂_ξ H` points strictly inward, the energy is in `[a, b]`, and the trajectory is inside the cube
for times in `(0, faceTime z]`. -/
def hamFlowBoxDomain (L a b : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | facePoint L i s p.1 ∈ openFace L i s ∧ faceSign s * momGrad H (faceBase L i s p) i < 0 ∧
    H (faceBase L i s p) ∈ Icc a b ∧
    faceTime L i s p.1 ∈ insideTimesH hH hR hc L (faceBase L i s p)}

/-! ## The Jacobian of the flow-box map -/

lemma hasFDerivAt_jointHamFlow (p : Phase d × ℝ) :
    HasFDerivAt (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1)
      (fderiv ℝ (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) p) p :=
  ((hamFlow_contDiff hH hR hc 1).differentiable (by simp) p).hasFDerivAt

lemma jointHamFlow_fderiv_inl (q : Phase d) (t : ℝ) (h : Phase d) :
    fderiv ℝ (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) (q, t) (h, 0) =
      fderiv ℝ (hamFlow hH hR hc t) q h := by
  have h1 : HasFDerivAt (fun q' : Phase d => (q', t))
      ((ContinuousLinearMap.id ℝ (Phase d)).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const t q)
  have h2 := (hasFDerivAt_jointHamFlow hH hR hc (q, t)).comp q h1
  have h3 := h2.unique (differentiable_hamFlow hH hR hc t q).hasFDerivAt
  have := congrArg (fun A : Phase d →L[ℝ] Phase d => A h) h3
  simpa using this

lemma jointHamFlow_fderiv_inr (q : Phase d) (t : ℝ) :
    fderiv ℝ (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) (q, t) (0, 1) =
      hamCutoffField H hR (hamFlow hH hR hc t q) := by
  have h1 : HasDerivAt (fun t' : ℝ => (q, t')) ((0 : Phase d), (1 : ℝ)) t :=
    (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
  have h2 := (hasFDerivAt_jointHamFlow hH hR hc (q, t)).comp_hasDerivAt t h1
  exact h2.unique (hamFlow_hasDerivAt hH hR hc q t)

lemma jointHamFlow_fderiv_apply (q : Phase d) (t : ℝ) (a : Phase d) (τ : ℝ) :
    fderiv ℝ (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) (q, t) (a, τ) =
      fderiv ℝ (hamFlow hH hR hc t) q a + τ • hamCutoffField H hR (hamFlow hH hR hc t q) := by
  have : ((a, τ) : Phase d × ℝ) = (a, 0) + τ • ((0 : Phase d), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, jointHamFlow_fderiv_inl, jointHamFlow_fderiv_inr]

/-- The flow commutes with its field: `Dφ_t(p) W(p) = W(φ_t p)`. -/
lemma fderiv_hamFlow_hamCutoffField (t : ℝ) (p : Phase d) :
    fderiv ℝ (hamFlow hH hR hc t) p (hamCutoffField H hR p) =
      hamCutoffField H hR (hamFlow hH hR hc t p) := by
  have h0 := hamFlow_hasDerivAt hH hR hc p 0
  rw [hamFlow_zero] at h0
  have h1 := (differentiable_hamFlow hH hR hc t p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h0 (hamFlow_zero hH hR hc p).symm
  have h2 : HasDerivAt (fun s => hamFlow hH hR hc t (hamFlow hH hR hc s p))
      (hamCutoffField H hR (hamFlow hH hR hc t p)) 0 := by
    have h := (hamFlow_hasDerivAt hH hR hc p (t + 0)).comp_const_add t 0
    rw [add_zero] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (hamFlow_add hH hR hc t s p).symm
  exact h1.unique h2

/-- The rank-one correction `id + h_i • (-s W(base) - (e_i, 0))` in the flow-box Jacobian. -/
noncomputable def hamFlowBoxShear (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    Phase d →L[ℝ] Phase d :=
  ContinuousLinearMap.id ℝ (Phase d) +
    (posCoord i).smulRight (-faceSign s • hamCutoffField H hR (faceBase L i s p) - posUnit i)

/-- Jacobian of the flow-box map. -/
noncomputable def hamFlowBoxDeriv (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    Phase d →L[ℝ] Phase d :=
  (fderiv ℝ (hamFlow hH hR hc (faceTime L i s p.1)) (faceBase L i s p)).comp
    (hamFlowBoxShear (H := H) hR L i s p)

lemma hasFDerivAt_hamFlowBoxMap (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    HasFDerivAt (hamFlowBoxMap hH hR hc L i s) (hamFlowBoxDeriv hH hR hc L i s p) p := by
  have hc' := (hasFDerivAt_jointHamFlow hH hR hc (faceBase L i s p, faceTime L i s p.1)).comp p
    (hasFDerivAt_faceCoord L i s p)
  refine hc'.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp only [hamFlowBoxDeriv, hamFlowBoxShear, faceCoordDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply]
  rw [jointHamFlow_fderiv_apply, ← fderiv_hamFlow_hamCutoffField]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  module

lemma det_hamFlowBoxShear (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    (hamFlowBoxShear (H := H) hR L i s p).det =
      -faceSign s * (hamCutoffField H hR (faceBase L i s p)).1 i := by
  have : ((hamFlowBoxShear (H := H) hR L i s p : Phase d →L[ℝ] Phase d) :
      Phase d →ₗ[ℝ] Phase d) =
      LinearMap.transvection ((posCoord i : Phase d →L[ℝ] ℝ) : Phase d →ₗ[ℝ] ℝ)
        (-faceSign s • hamCutoffField H hR (faceBase L i s p) - posUnit i) := by
    ext h <;> simp [hamFlowBoxShear, LinearMap.transvection.apply]
  rw [ContinuousLinearMap.det, this, LinearMap.transvection.det]
  simp [posUnit]

lemma det_hamFlowBoxDeriv (L : ℝ) (i : Fin d) (s : Bool) (p : Phase d) :
    (hamFlowBoxDeriv hH hR hc L i s p).det =
      (fderiv ℝ (hamFlow hH hR hc (faceTime L i s p.1)) (faceBase L i s p)).det *
        (-faceSign s * (hamCutoffField H hR (faceBase L i s p)).1 i) := by
  rw [← det_hamFlowBoxShear hR L i s p]
  exact LinearMap.det_comp _ _

/-! ## The flow-box map is an injective map into the cube band -/

lemma hamFlowBoxDomain_traj_norm_le {L a b : ℝ} (hL : 0 ≤ L) (hRL : Real.sqrt d * L / 2 ≤ R)
    {i : Fin d} {s : Bool} {p : Phase d} (hp : p ∈ hamFlowBoxDomain hH hR hc L a b i s) :
    ∀ u ∈ Icc 0 (faceTime L i s p.1), ‖(hamFlow hH hR hc u (faceBase L i s p)).1‖ ≤ R := by
  intro u hu
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, hamFlow_zero]; exact faceBase_mem_closedBall hL hRL hp.1
  · have hin := hp.2.2.2.2 u ⟨h0, hu.2⟩
    have := norm_le_of_forall_abs_le (Fin.pos i) fun j => (hin j).le
    linarith

lemma hamFlowBoxMap_mem_cubeBandH {L a b : ℝ} {i : Fin d} {s : Bool} {p : Phase d}
    (hp : p ∈ hamFlowBoxDomain hH hR hc L a b i s) :
    hamFlowBoxMap hH hR hc L i s p ∈ cubeBandH H L a b :=
  ⟨hp.2.2.2.2 _ ⟨hp.2.2.2.1, le_rfl⟩, by
    rw [hamFlowBoxMap, hamFlow_ham hH hR hc]; exact hp.2.2.1⟩

/-- Two flow-box points with the same image have the same base point and time. -/
lemma hamFlowBoxMap_eq_imp {L a b : ℝ} {i i' : Fin d} {s s' : Bool} {p p' : Phase d}
    (hp : p ∈ hamFlowBoxDomain hH hR hc L a b i s)
    (hp' : p' ∈ hamFlowBoxDomain hH hR hc L a b i' s')
    (h : hamFlowBoxMap hH hR hc L i s p = hamFlowBoxMap hH hR hc L i' s' p') :
    faceBase L i s p = faceBase L i' s' p' ∧ faceTime L i s p.1 = faceTime L i' s' p'.1 := by
  have back : ∀ (b : Phase d) (u v : ℝ), hamFlow hH hR hc (-u)
      (hamFlow hH hR hc v b) = hamFlow hH hR hc (v - u) b := fun b u v => by
    rw [← hamFlow_add]; ring_nf
  have key : ∀ {i i' : Fin d} {s s' : Bool} {p p' : Phase d},
      p ∈ hamFlowBoxDomain hH hR hc L a b i s → p' ∈ hamFlowBoxDomain hH hR hc L a b i' s' →
      hamFlowBoxMap hH hR hc L i s p = hamFlowBoxMap hH hR hc L i' s' p' →
      faceTime L i s p.1 ≤ faceTime L i' s' p'.1 →
      faceBase L i s p = faceBase L i' s' p' ∧ faceTime L i s p.1 = faceTime L i' s' p'.1 := by
    intro i i' s s' p p' hp hp' h hle
    have h1 := congrArg (hamFlow hH hR hc (-faceTime L i s p.1)) h
    simp only [hamFlowBoxMap] at h1
    rw [back, back, sub_self, hamFlow_zero] at h1
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, sub_self, hamFlow_zero] at h1
      exact ⟨h1, heq⟩
    · exfalso
      have hin := hp'.2.2.2.2 (faceTime L i' s' p'.1 - faceTime L i s p.1)
        ⟨sub_pos.2 hlt, by linarith [hp.2.2.2.1]⟩
      rw [← h1] at hin
      exact not_mem_openCube_of_mem_openFace hp.1 hin
  rcases le_total (faceTime L i s p.1) (faceTime L i' s' p'.1) with hle | hle
  · exact key hp hp' h hle
  · obtain ⟨h1, h2⟩ := key hp' hp h.symm hle
    exact ⟨h1.symm, h2.symm⟩

lemma injOn_hamFlowBoxMap (L a b : ℝ) (i : Fin d) (s : Bool) :
    InjOn (hamFlowBoxMap hH hR hc L i s) (hamFlowBoxDomain hH hR hc L a b i s) :=
  fun p hp p' hp' h => by
    obtain ⟨h1, h2⟩ := hamFlowBoxMap_eq_imp hH hR hc hp hp' h
    exact eq_of_faceBase_eq h1 h2

lemma face_eq_of_hamFlowBoxMap_eq {L a b : ℝ} (hL : 0 < L) {i i' : Fin d} {s s' : Bool}
    {p p' : Phase d} (hp : p ∈ hamFlowBoxDomain hH hR hc L a b i s)
    (hp' : p' ∈ hamFlowBoxDomain hH hR hc L a b i' s')
    (h : hamFlowBoxMap hH hR hc L i s p = hamFlowBoxMap hH hR hc L i' s' p') :
    i = i' ∧ s = s' := by
  have hb := (hamFlowBoxMap_eq_imp hH hR hc hp hp' h).1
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

lemma continuous_jointHamFlow :
    Continuous (fun p : Phase d × ℝ => hamFlow hH hR hc p.2 p.1) :=
  (hamFlow_contDiff hH hR hc 0).continuous

lemma measurableSet_insideGraphH (L : ℝ) :
    MeasurableSet {x : Phase d × ℝ | x.2 ∈ insideTimesH hH hR hc L x.1} := by
  set G : (Phase d × ℝ) × ℝ → Ed d := fun x => (hamFlow hH hR hc (x.2 * x.1.2) x.1.1).1
  have hG : Continuous G :=
    continuous_fst.comp ((continuous_jointHamFlow hH hR hc).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_snd.comp continuous_fst))))
  have hins : {x : Phase d × ℝ | x.2 ∈ insideTimesH hH hR hc L x.1} =
      {x | 0 < x.2} ∩ ⋂ n : ℕ, {x | ∀ l ∈ Icc (1 / ((n : ℝ) + 1)) 1, G (x, l) ∈ openCube d L} := by
    ext ⟨q, t⟩
    simp only [insideTimesH, mem_ofPred_eq, mem_inter_iff, mem_iInter, G]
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

lemma continuous_faceBase (L : ℝ) (i : Fin d) (s : Bool) :
    Continuous (fun p : Phase d => faceBase L i s p) := by
  unfold faceBase facePoint; fun_prop

lemma continuous_faceTime (L : ℝ) (i : Fin d) (s : Bool) :
    Continuous (fun p : Phase d => faceTime L i s p.1) := by
  unfold faceTime; fun_prop

lemma measurableSet_hamFlowBoxDomain (L a b : ℝ) (i : Fin d) (s : Bool) :
    MeasurableSet (hamFlowBoxDomain hH hR hc L a b i s) := by
  have hfb := continuous_faceBase (d := d) L i s
  have hft := continuous_faceTime (d := d) L i s
  have hmg := continuous_momGrad hH
  have h4 : MeasurableSet
      {p : Phase d | faceTime L i s p.1 ∈ insideTimesH hH hR hc L (faceBase L i s p)} :=
    measurableSet_insideGraphH hH hR hc L |>.preimage (hfb.measurable.prodMk hft.measurable)
  have hface : IsOpen {p : Phase d | ∀ j, j ≠ i → |p.1 j| < L / 2} := by
    have : {p : Phase d | ∀ j, j ≠ i → |p.1 j| < L / 2} =
        ⋂ j ∈ ({i}ᶜ : Set (Fin d)), {p : Phase d | |p.1 j| < L / 2} := by ext; simp
    rw [this]
    exact (Set.toFinite _).isOpen_biInter fun j _ =>
      isOpen_lt ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_fst).abs) continuous_const
  have h1 : MeasurableSet {p : Phase d | facePoint L i s p.1 ∈ openFace L i s} := by
    simp_rw [facePoint_mem_openFace_iff]; exact hface.measurableSet
  have h2 : MeasurableSet {p : Phase d | faceSign s * momGrad H (faceBase L i s p) i < 0} :=
    measurableSet_lt (continuous_const.mul (((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 _)).comp (hmg.comp hfb))).measurable measurable_const
  have h3 : MeasurableSet {p : Phase d | H (faceBase L i s p) ∈ Icc a b} :=
    measurableSet_Icc.preimage (hH.continuous.comp hfb).measurable
  exact h1.inter (h2.inter (h3.inter h4))

/-! ## Every point of the cube band is reached, up to a null set -/

/-- Flow-box points that are not in the domain but still matter: tangential velocity
(`∂_{ξ_i} H = 0` at the face point), or a face point on an edge of the cube. -/
def badSetH (H : Phase d → ℝ) (L : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | momGrad H (faceBase L i s p) i = 0} ∪
    ⋃ j ∈ ({i}ᶜ : Set (Fin d)), ({p | p.1 j = L / 2} ∪ {p | p.1 j = -(L / 2)})

variable (hEven : ∀ q, H (velFlip q) = H q)

include hEven in
lemma hamFlowBox_cover {L a b : ℝ} (hL : 0 ≤ L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8) (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hq : q ∈ cubeBandH H L a b) :
    ∃ i : Fin d, ∃ s : Bool, ∃ p,
      (p ∈ hamFlowBoxDomain hH hR hc L a b i s ∨ p ∈ badSetH H L i s) ∧
      hamFlowBoxMap hH hR hc L i s p = q := by
  obtain ⟨τ, hτ, hfr, hin⟩ := exists_backward_entry_ham hH hR hc hEven hNT hq.1 hq.2
  set p0 := hamFlow hH hR hc (-τ) q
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
  have hbase : faceBase L i s (z, p0.2) = p0 := by
    change ((facePoint L i s z, p0.2) : Phase d) = p0
    rw [hfp]
  have hmap : hamFlowBoxMap hH hR hc L i s (z, p0.2) = q := by
    simp only [hamFlowBoxMap]
    rw [hft, hbase, ← hamFlow_add, add_neg_cancel, hamFlow_zero]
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
  have hE : H p0 = H q := hamFlow_ham hH hR hc q _
  have hEb : H p0 ∈ Icc a b := hE ▸ hq.2
  rcases lt_trichotomy (faceSign s * momGrad H p0 i) 0 with hneg | hzero | hpos
  · left
    refine ⟨hface, by rw [hbase]; exact hneg, by rw [hbase]; exact hEb, ?_⟩
    rw [hft, hbase]
    exact ⟨hτ, hin⟩
  · right; left
    have h1 : faceSign s ≠ 0 := by cases s <;> simp [faceSign]
    change momGrad H (faceBase L i s (z, p0.2)) i = 0
    rw [hbase]
    exact (mul_eq_zero.1 hzero).resolve_left h1
  · exfalso
    -- the trajectory would leave through the face right after time 0
    have hyR : ‖y‖ ≤ R := faceBase_mem_closedBall hL hRL hface |>.trans_eq' (by rw [hfp])
    have hW : (hamCutoffField H hR p0).1 = momGrad H p0 :=
      momGrad_fst_hamCutoffField hR hyR ⟨ha.trans hEb.1, hEb.2.trans hb⟩
    set g : ℝ → ℝ := fun u => faceSign s * (hamFlow hH hR hc u p0).1 i
    have hg : HasDerivAt g (faceSign s * momGrad H p0 i) 0 := by
      have h0 := hamFlow_hasDerivAt hH hR hc p0 0
      rw [hamFlow_zero] at h0
      have h1 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt 0 h0)
      have h2 := ((EuclideanSpace.proj i : Ed d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1)
      have h3 := h2.const_mul (faceSign s)
      simpa [g, hW] using h3
    have hmax : IsLocalMaxOn g (Ici 0) 0 := by
      have hmem : Icc (0 : ℝ) τ ∈ 𝓝[Ici 0] 0 := Icc_mem_nhdsGE hτ
      refine Filter.mem_of_superset hmem fun u hu => ?_
      simp only [mem_ofPred_eq, g, hamFlow_zero]
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, hamFlow_zero]
      · have h2 : faceSign s * p0.1 i = L / 2 := by
          change faceSign s * y i = L / 2
          rw [hys, ← mul_div_assoc, ← mul_assoc, faceSign_mul_self, one_mul]
        rw [h2]
        have := (le_abs_self (faceSign s * (hamFlow hH hR hc u p0).1 i))
        rw [abs_mul, abs_faceSign, one_mul] at this
        linarith [(hin u ⟨h, hu.2⟩) i]
    have hy1 : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset (by
        rw [zero_add, segment_eq_Icc zero_le_one]; exact Icc_subset_Ici_self)
    have := hmax.hasFDerivWithinAt_nonpos hg.hasDerivWithinAt hy1
    simp at this
    linarith

include hH in
/-- The tangential set `{∂_{ξ_i} H(facePoint z, ξ) = 0}` is null, by Fubini over `z`. -/
lemma volume_setOf_momGrad_faceBase_eq_zero (hnd : MomGradNondeg H) (L : ℝ) (i : Fin d)
    (s : Bool) : (volume : Measure (Phase d)) {p | momGrad H (faceBase L i s p) i = 0} = 0 := by
  have hm : MeasurableSet {p : Phase d | momGrad H (faceBase L i s p) i = 0} :=
    measurableSet_eq_fun ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
      ((continuous_momGrad hH).comp (continuous_faceBase L i s))).measurable) measurable_const
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  exact Eventually.of_forall fun z => hnd (facePoint L i s z) i

include hH in
lemma volume_badSetH (hnd : MomGradNondeg H) (L : ℝ) (i : Fin d) (s : Bool) :
    (volume : Measure (Phase d)) (badSetH H L i s) = 0 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hx : ∀ (j : Fin d) (c : ℝ), (volume : Measure (Phase d)) {p | p.1 j = c} = 0 :=
    fun j c => volume_setOf_clm_eq volume (posCoord j) (e := posUnit j)
      (by simp [posUnit]) c
  refine measure_union_null (volume_setOf_momGrad_faceBase_eq_zero hH hnd L i s)
    ((measure_biUnion_null_iff (to_countable _)).2 fun j _ => ?_)
  exact measure_union_null (hx j _) (hx j _)

lemma volume_image_badSetH (hnd : MomGradNondeg H) (L : ℝ) (i : Fin d) (s : Bool) :
    (volume : Measure (Phase d)) (hamFlowBoxMap hH hR hc L i s '' badSetH H L i s) = 0 := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun p _ =>
      (hasFDerivAt_hamFlowBoxMap hH hR hc L i s p).differentiableAt.differentiableWithinAt)
    (volume_badSetH hH hnd L i s)

/-! ## Santaló's formula -/

include hH in
lemma measurableSet_cubeBandH (L a b : ℝ) : MeasurableSet (cubeBandH H L a b) :=
  ((isOpen_openCube L).measurableSet.preimage measurable_fst).inter
    (measurableSet_Icc.preimage hH.continuous.measurable)

include hEven in
/-- **Santaló's formula** (flow-box form) for a general Hamiltonian: for a cube inside
`closedBall 0 R`, an energy band `[a, b] ⊆ [3/8, 5/8]` in which the flow is non-trapping, and any
measurable `f ≥ 0` on phase space:
`∫_{Q_L × [a,b]} f dx dξ = Σ_{i, s} ∫_{flowBoxDomain} |∂_{ξ_i} H(y, ξ)| f(φ_t(y, ξ)) dz dξ`
with `y = facePoint z`, `t = faceTime z`. -/
theorem santaloH_flowBox (hnd : MomGradNondeg H) {L a b : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8)
    (hNT : IsNonTrappingBandH hH hR hc L a b) (f : Phase d → ℝ≥0∞) :
    ∫⁻ q in cubeBandH H L a b, f q =
      ∑ i : Fin d, ∑ s : Bool, ∫⁻ p in hamFlowBoxDomain hH hR hc L a b i s,
        ENNReal.ofReal |momGrad H (faceBase L i s p) i| * f (hamFlowBoxMap hH hR hc L i s p) := by
  have hHaar : (volume : Measure (Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set D : Fin d × Bool → Set (Phase d) := fun k => hamFlowBoxDomain hH hR hc L a b k.1 k.2
  set U : Fin d × Bool → Set (Phase d) := fun k => hamFlowBoxMap hH hR hc L k.1 k.2 '' D k
  have hD : ∀ k, MeasurableSet (D k) := fun k =>
    measurableSet_hamFlowBoxDomain hH hR hc L a b k.1 k.2
  have hU : ∀ k, MeasurableSet (U k) := fun k =>
    (hD k).image_of_continuousOn_injOn
      (fun p _ => (hasFDerivAt_hamFlowBoxMap hH hR hc L k.1 k.2 p).continuousAt.continuousWithinAt)
      (injOn_hamFlowBoxMap hH hR hc L a b k.1 k.2)
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [U, D, mem_image] at hx hx'
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', h⟩ := hx'
    obtain ⟨h1, h2⟩ := face_eq_of_hamFlowBoxMap_eq hH hR hc hL hp hp' h.symm
    exact hne (by subst h1; subst h2; rfl)
  have hsub : (⋃ k, U k) ⊆ cubeBandH H L a b := by
    intro q hq
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
    exact hamFlowBoxMap_mem_cubeBandH hH hR hc hp
  have hcov : cubeBandH H L a b \ (⋃ k, U k) ⊆
      ⋃ k : Fin d × Bool, hamFlowBoxMap hH hR hc L k.1 k.2 '' badSetH H L k.1 k.2 := by
    rintro q ⟨hq, hnot⟩
    obtain ⟨i, s, p, hp | hp, rfl⟩ := hamFlowBox_cover hH hR hc hEven hL.le hRL ha hb hNT hq
    · exact absurd (mem_iUnion.2 ⟨(i, s), mem_image_of_mem _ hp⟩) hnot
    · exact mem_iUnion.2 ⟨(i, s), mem_image_of_mem _ hp⟩
  have hae : cubeBandH H L a b =ᵐ[volume] ⋃ k, U k := by
    refine ae_eq_set.2 ⟨measure_mono_null hcov (measure_iUnion_null fun k => ?_), ?_⟩
    · exact volume_image_badSetH hH hR hc hnd L k.1 k.2
    · rw [Set.sdiff_eq_empty.2 hsub, measure_empty]
  rw [setLIntegral_congr hae, lintegral_iUnion hU hdisj, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  change ∫⁻ q in hamFlowBoxMap hH hR hc L i s '' hamFlowBoxDomain hH hR hc L a b i s, f q = _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_hamFlowBoxDomain hH hR hc L a b i s)
      (fun p _ => (hasFDerivAt_hamFlowBoxMap hH hR hc L i s p).hasFDerivWithinAt)
      (injOn_hamFlowBoxMap hH hR hc L a b i s)]
  refine setLIntegral_congr_fun (measurableSet_hamFlowBoxDomain hH hR hc L a b i s)
    fun p hp => ?_
  have htraj := hamFlowBoxDomain_traj_norm_le hH hR hc hL.le hRL hp
  have ht0 : 0 ≤ faceTime L i s p.1 := hp.2.2.2.1.le
  have hyR : ‖(faceBase L i s p).1‖ ≤ R := faceBase_mem_closedBall hL.le hRL hp.1
  have hW : (hamCutoffField H hR (faceBase L i s p)).1 = momGrad H (faceBase L i s p) :=
    momGrad_fst_hamCutoffField hR hyR ⟨ha.trans hp.2.2.1.1, hp.2.2.1.2.trans hb⟩
  rw [det_hamFlowBoxDeriv, det_fderiv_hamFlow hH hR hc ht0 htraj, hW, one_mul, abs_mul,
    abs_neg, abs_faceSign, one_mul]


/-- **Travel time** of a boundary point: `inf {t > 0 | x(t) ∉ Q_L}` (`0` if never). For an
interior point it is the exit time; for an inward boundary point it is the length of the chord. -/
noncomputable def travelTimeH (L : ℝ) (q : Phase d) : ℝ :=
  sInf {t | 0 < t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L}

/-! ## Inflow chords -/

include hH in
lemma measurableSet_inflowSetH (L a b : ℝ) : MeasurableSet (inflowSetH H L a b) := by
  have hmg := continuous_momGrad hH
  have : inflowSetH H L a b = (⋃ i : Fin d, ⋃ s : Bool,
      (Prod.fst ⁻¹' openFace L i s ∩ {q : Phase d | faceSign s * momGrad H q i < 0})) ∩
        (H ⁻¹' Icc a b) := by
    ext; simp [inflowSetH]
  rw [this]
  exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s =>
    ((measurableSet_openFace L i s).preimage measurable_fst).inter
      (measurableSet_lt (continuous_const.mul (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 _)).comp hmg)).measurable measurable_const)).inter
    (measurableSet_Icc.preimage hH.continuous.measurable)

include hH in
lemma santaloMeasureH_compl_inflowSetH (L a b : ℝ) :
    santaloMeasureH H L a b (inflowSetH H L a b)ᶜ = 0 := by
  have hm := (measurableSet_inflowSetH hH L a b).compl
  simp only [santaloMeasureH, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  intro i s
  have hg : Measurable (fun p : Phase d => faceBase L i s p) :=
    (continuous_faceBase L i s).measurable
  rw [Measure.map_apply hg hm]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (hm.preimage hg)]
  convert measure_empty (μ := (volume : Measure (Phase d)))
  ext p
  constructor
  · rintro ⟨hc, hp⟩
    exact absurd ⟨⟨i, s, hp.1, hp.2.1⟩, hp.2.2.1⟩ hc
  · intro h; exact h.elim

include hH in
lemma ae_mem_inflowSetH (L a b : ℝ) : ∀ᵐ q ∂(santaloMeasureH H L a b), q ∈ inflowSetH H L a b :=
  ae_iff.2 (by simpa [compl_def] using santaloMeasureH_compl_inflowSetH hH L a b)

/-- If the trajectory is inside the cube up to time `t₀`, it leaves after `t₀`, at the travel
time, and the travel time is attained. -/
lemma travelTimeH_spec {L a b : ℝ} (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hE : H q ∈ Icc a b) {t₀ : ℝ} (ht₀ : t₀ ∈ insideTimesH hH hR hc L q) :
    t₀ < travelTimeH hH hR hc L q ∧
      (hamFlow hH hR hc (travelTimeH hH hR hc L q) q).1 ∉ openCube d L := by
  set S := {t | 0 < t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L}
  have hin0 := ht₀.2 t₀ ⟨ht₀.1, le_rfl⟩
  obtain ⟨t₁, ht₁, hout⟩ := hNT _ hin0 (by rw [hamFlow_ham hH hR hc]; exact hE)
  rw [← hamFlow_add] at hout
  have hgt : ∀ u ∈ S, t₀ < u := fun u hu => by
    by_contra h; push Not at h; exact hu.2 (ht₀.2 u ⟨hu.1, h⟩)
  have hS : S = {t | t₀ ≤ t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L} := by
    ext u; constructor
    · intro hu; exact ⟨(hgt u hu).le, hu.2⟩
    · intro hu
      refine ⟨ht₀.1.trans_le hu.1, hu.2⟩
  have hcl : IsClosed S := by
    rw [hS]
    exact (isClosed_le continuous_const continuous_id).inter
      ((isOpen_openCube L).isClosed_compl.preimage (continuous_hamFlow_fst hH hR hc q))
  have hmem : travelTimeH hH hR hc L q ∈ S :=
    hcl.csInf_mem ⟨t₁ + t₀, by linarith [ht₀.1], hout⟩ ⟨0, fun _ hu => hu.1.le⟩
  exact ⟨hgt _ hmem, hmem.2⟩

lemma insideTimesH_eq_Ioo {L a b : ℝ} (hNT : IsNonTrappingBandH hH hR hc L a b) {q : Phase d}
    (hE : H q ∈ Icc a b) :
    insideTimesH hH hR hc L q = Ioo 0 (travelTimeH hH hR hc L q) := by
  set S := {t | 0 < t ∧ (hamFlow hH hR hc t q).1 ∉ openCube d L}
  have hbdd : BddBelow S := ⟨0, fun _ hu => hu.1.le⟩
  ext t
  constructor
  · intro ht
    exact ⟨ht.1, (travelTimeH_spec hH hR hc hNT hE ht).1⟩
  · rintro ⟨ht0, ht⟩
    refine ⟨ht0, fun u hu => ?_⟩
    by_contra hout
    exact absurd ((csInf_le hbdd ⟨hu.1, hout⟩).trans hu.2) (not_le.2 ht)

lemma inflowChordH_of_mem {L a b : ℝ} (hL : 0 < L) (hNT : IsNonTrappingBandH hH hR hc L a b)
    {q : Phase d} (hq : q ∈ inflowSetH H L a b) :
    q.1 ∈ frontier (openCube d L) ∧
      H q ∈ Icc a b ∧ 0 ≤ travelTimeH hH hR hc L q ∧
      (∀ t ∈ Ioo 0 (travelTimeH hH hR hc L q), (hamFlow hH hR hc t q).1 ∈ openCube d L) ∧
      (hamFlow hH hR hc (travelTimeH hH hR hc L q) q).1 ∈ frontier (openCube d L) := by
  obtain ⟨⟨i, s, hface, _⟩, hE⟩ := hq
  have hfr := openFace_subset_frontier hL i s hface
  have hnn : 0 ≤ travelTimeH hH hR hc L q := Real.sInf_nonneg fun _ hu => hu.1.le
  have hins := insideTimesH_eq_Ioo hH hR hc hNT hE
  have hin : ∀ t ∈ Ioo 0 (travelTimeH hH hR hc L q),
      (hamFlow hH hR hc t q).1 ∈ openCube d L := fun t ht => by
    rw [← hins] at ht; exact ht.2 t ⟨ht.1, le_rfl⟩
  refine ⟨hfr, hE, hnn, hin, ?_⟩
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, hamFlow_zero]; exact hfr
  · set τ := travelTimeH hH hR hc L q
    have hhalf : τ / 2 ∈ insideTimesH hH hR hc L q := by rw [hins]; constructor <;> linarith
    have hout := (travelTimeH_spec hH hR hc hNT hE hhalf).2
    rw [(isOpen_openCube L).frontier_eq]
    refine ⟨?_, hout⟩
    have hct := (continuous_hamFlow_fst hH hR hc q).continuousWithinAt (s := Ioo 0 τ) (x := τ)
    have hne : (𝓝[Ioo 0 τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos.ne]
      exact ⟨hpos.le, le_rfl⟩
    exact mem_closure_of_tendsto hct (eventually_mem_nhdsWithin.mono fun t ht => hin t ht)

include hEven in
/-- **Santaló's formula** (boundary-measure form): for every measurable `F ≥ 0` on phase space,
`∫_{Q_L × [a,b]} F dx dξ = ∫_{∂₊} ∫_0^{τ(q)} F(φ_t q) dt dsantaloMeasure(q)`. -/
theorem santaloH (hnd : MomGradNondeg H) {L a b : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8)
    (hNT : IsNonTrappingBandH hH hR hc L a b)
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in cubeBandH H L a b, F q =
      ∫⁻ q, (∫⁻ t in Ioo 0 (travelTimeH hH hR hc L q), F (hamFlow hH hR hc t q))
        ∂(santaloMeasureH H L a b) := by
  set M := {x : Phase d × ℝ | x.2 ∈ insideTimesH hH hR hc L x.1}
  have hM : MeasurableSet M := measurableSet_insideGraphH hH hR hc L
  have hFφ : Measurable fun x : Phase d × ℝ => F (hamFlow hH hR hc x.2 x.1) :=
    hF.comp (continuous_jointHamFlow hH hR hc).measurable
  set Φ' : Phase d → ℝ≥0∞ := fun q =>
    ∫⁻ t, M.indicator (fun x => F (hamFlow hH hR hc x.2 x.1)) (q, t)
  have hΦ' : Measurable Φ' := (hFφ.indicator hM).lintegral_prod_right'
  have hΦeq : ∀ q, q ∈ inflowSetH H L a b →
      ∫⁻ t in Ioo 0 (travelTimeH hH hR hc L q), F (hamFlow hH hR hc t q) = Φ' q := by
    intro q hq
    rw [← insideTimesH_eq_Ioo hH hR hc hNT hq.2]
    change ∫⁻ t in Prod.mk q ⁻¹' M, F (hamFlow hH hR hc t q) = Φ' q
    rw [← lintegral_indicator (measurable_prodMk_left hM)]
    rfl
  rw [lintegral_congr_ae ((ae_mem_inflowSetH hH L a b).mono fun q hq => hΦeq q hq),
    santaloH_flowBox hH hR hc hEven hnd hL hRL ha hb hNT F]
  simp only [santaloMeasureH]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfb : Measurable (fun p : Phase d => faceBase L i s p) :=
    (continuous_faceBase L i s).measurable
  have hg := hfb
  have hft : Measurable (fun p : Phase d => faceTime L i s p.1) := by
    unfold faceTime; fun_prop
  have hmi : Continuous fun y : Phase d => momGrad H y i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_momGrad hH)
  set K : Phase d → ℝ≥0∞ := fun y => ENNReal.ofReal |momGrad H y i|
  have hK : Measurable K := ENNReal.measurable_ofReal.comp hmi.abs.measurable
  set B0 : Set (Phase d) := {y | y.1 ∈ openFace L i s ∧ faceSign s * momGrad H y i < 0 ∧
    H y ∈ Icc a b}
  have hB0 : MeasurableSet B0 :=
    ((measurableSet_openFace L i s).preimage measurable_fst).inter
      ((measurableSet_lt (measurable_const.mul hmi.measurable) measurable_const).inter
        (measurableSet_Icc.preimage hH.continuous.measurable))
  set G : Phase d × ℝ → ℝ≥0∞ := fun x => B0.indicator K (faceBase L i s x.1) *
    M.indicator (fun y => F (hamFlow hH hR hc y.2 y.1)) (faceBase L i s x.1, x.2)
  have hG : Measurable G :=
    ((hK.indicator hB0).comp (hfb.comp measurable_fst)).mul
      ((hFφ.indicator hM).comp ((hfb.comp measurable_fst).prodMk measurable_snd))
  have hGinv : ∀ p (c : ℝ) t, G (p + c • posUnit i, t) = G (p, t) := fun p c t => by
    simp only [G, faceBase_add_posUnit]
  have key := lintegral_faceTime_eq L i s hG hGinv
  rw [lintegral_map hΦ' hg, lintegral_withDensity_eq_lintegral_mul _
    (g := fun p : Phase d => Φ' (faceBase L i s p))
    (f := fun p : Phase d => ENNReal.ofReal |momGrad H (faceBase L i s p) i|)
    (hK.comp hfb) (hΦ'.comp hg),
    ← lintegral_indicator (measurableSet_hamFlowBoxDomain hH hR hc L a b i s)]
  have hslab : MeasurableSet (faceSlabH H L a b i s) := by
    have : faceSlabH H L a b i s =
        (fun p : Phase d => faceBase L i s p) ⁻¹' B0 ∩
          (fun p : Phase d => faceTime L i s p.1) ⁻¹' Ioo 0 1 := by
      ext p; simp only [faceSlabH, B0, mem_ofPred_eq, mem_inter_iff, mem_preimage, faceBase]
      tauto
    rw [this]; exact (hB0.preimage hfb).inter (measurableSet_Ioo.preimage hft)
  calc ∫⁻ p, (hamFlowBoxDomain hH hR hc L a b i s).indicator (fun p =>
          ENNReal.ofReal |momGrad H (faceBase L i s p) i| *
            F (hamFlowBoxMap hH hR hc L i s p)) p
      = ∫⁻ p, G (p, faceTime L i s p.1) := by
        refine lintegral_congr fun p => ?_
        have hdom : p ∈ hamFlowBoxDomain hH hR hc L a b i s ↔ faceBase L i s p ∈ B0 ∧
            (faceBase L i s p, faceTime L i s p.1) ∈ M := by
          simp only [hamFlowBoxDomain, B0, M, faceBase, mem_ofPred_eq]; tauto
        simp only [G]
        by_cases h1 : faceBase L i s p ∈ B0
        · by_cases h2 : (faceBase L i s p, faceTime L i s p.1) ∈ M
          · rw [indicator_of_mem (hdom.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
            rfl
          · rw [indicator_of_notMem (fun h => h2 (hdom.1 h).2), indicator_of_notMem h2, mul_zero]
        · rw [indicator_of_notMem (fun h => h1 (hdom.1 h).1), indicator_of_notMem h1, zero_mul]
    _ = ∫⁻ p, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) (faceTime L i s p.1) *
          ∫⁻ t, G (p, t) := key
    _ = ∫⁻ p, ((K ∘ fun p : Phase d => faceBase L i s p) *
          (Φ' ∘ fun p : Phase d => faceBase L i s p)) p
          ∂(volume.restrict (faceSlabH H L a b i s)) := by
        rw [← lintegral_indicator hslab]
        refine lintegral_congr fun p => ?_
        simp only [G, Φ']
        rw [lintegral_const_mul _ (f := fun t => M.indicator
          (fun y => F (hamFlow hH hR hc y.2 y.1)) (faceBase L i s p, t))
          ((hFφ.indicator hM).comp measurable_prodMk_left)]
        have hsl : p ∈ faceSlabH H L a b i s ↔ faceBase L i s p ∈ B0 ∧
            faceTime L i s p.1 ∈ Ioo (0 : ℝ) 1 := by
          simp only [faceSlabH, B0, faceBase, mem_ofPred_eq]; tauto
        by_cases h1 : faceBase L i s p ∈ B0
        · by_cases h2 : faceTime L i s p.1 ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem (hsl.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2,
              one_mul]
            rfl
          · rw [indicator_of_notMem (fun h => h2 (hsl.1 h).2), indicator_of_notMem h2, zero_mul]
        · rw [indicator_of_notMem (fun h => h1 (hsl.1 h).1), indicator_of_notMem h1, zero_mul,
            mul_zero]

include hH in
/-- The Santaló measure lives on inward boundary data with energy in `[a, b]`. -/
theorem santaloMeasureH_ae_support {L a b : ℝ} (hL : 0 < L) :
    ∀ᵐ q ∂(santaloMeasureH H L a b), q.1 ∈ frontier (openCube d L) ∧
      H q ∈ Icc a b :=
  (ae_mem_inflowSetH hH L a b).mono fun q hq => by
    obtain ⟨⟨i, s, hface, _⟩, hE⟩ := hq
    exact ⟨openFace_subset_frontier hL i s hface, hE⟩

/-- Almost every Santaló boundary point is the start of an inflow chord: it is on the boundary
with energy in `[a, b]`, the trajectory is inside the cube for `0 < t < travelTime`, and at
`travelTime` it is back on the boundary. -/
theorem santaloMeasureH_ae_inflowChord {L a b : ℝ} (hL : 0 < L)
    (hNT : IsNonTrappingBandH hH hR hc L a b) :
    ∀ᵐ q ∂(santaloMeasureH H L a b), q.1 ∈ frontier (openCube d L) ∧
      H q ∈ Icc a b ∧ 0 ≤ travelTimeH hH hR hc L q ∧
      (∀ t ∈ Ioo 0 (travelTimeH hH hR hc L q), (hamFlow hH hR hc t q).1 ∈ openCube d L) ∧
      (hamFlow hH hR hc (travelTimeH hH hR hc L q) q).1 ∈ frontier (openCube d L) :=
  (ae_mem_inflowSetH hH L a b).mono fun _ hq => inflowChordH_of_mem hH hR hc hL hNT hq


/-! ## The volume form -/

include hH in
/-- Phase-space integral of a function of position over the cube band:
`∫_{Q × [a,b]} g(x) dx dξ = ∫_Q g(x) |{ξ | H(x, ξ) ∈ [a, b]}| dx`. -/
lemma lintegral_cubeBandH_fst {L a b : ℝ} {g : Ed d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q in cubeBandH H L a b, g q.1 =
      ∫⁻ x in openCube d L, g x * volume {ξ : Ed d | H (x, ξ) ∈ Icc a b} := by
  have hcb := measurableSet_cubeBandH hH (d := d) L a b
  rw [← lintegral_indicator hcb, Measure.volume_eq_prod,
    lintegral_prod ((cubeBandH H L a b).indicator (fun q : Phase d => g q.1))
      (((hg.comp measurable_fst).indicator hcb).aemeasurable),
    ← lintegral_indicator (isOpen_openCube L).measurableSet]
  refine lintegral_congr fun x => ?_
  have hset : MeasurableSet {ξ : Ed d | H (x, ξ) ∈ Icc a b} :=
    measurableSet_Icc.preimage (hH.continuous.comp (Continuous.prodMk_right x)).measurable
  by_cases hx : x ∈ openCube d L
  · have : (fun ξ => (cubeBandH H L a b).indicator (fun q : Phase d => g q.1) (x, ξ)) =
        {ξ : Ed d | H (x, ξ) ∈ Icc a b}.indicator (fun _ => g x) := by
      funext ξ; simp [indicator, cubeBandH, hx]
    rw [this, lintegral_indicator_const hset, indicator_of_mem hx]
  · have : (fun ξ => (cubeBandH H L a b).indicator (fun q : Phase d => g q.1) (x, ξ)) =
        fun _ => 0 := by
      funext ξ; simp [indicator, cubeBandH, hx]
    rw [this, lintegral_zero, indicator_of_notMem hx]

include hEven in
/-- **Santaló's formula, volume form** for a general Hamiltonian: for measurable `f ≥ 0` on
`ℝ^d`, `∫_{∂₊} ∫_0^{τ} f(x(t)) dt = ∫_{Q_L} f(x) |{ξ | H(x, ξ) ∈ [a, b]}| dx`. -/
theorem santaloH_volume (hnd : MomGradNondeg H) {L a b : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8)
    (hNT : IsNonTrappingBandH hH hR hc L a b) {f : Ed d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, (∫⁻ t in Ioo 0 (travelTimeH hH hR hc L q), f (hamFlow hH hR hc t q).1)
        ∂(santaloMeasureH H L a b) =
      ∫⁻ x in openCube d L, f x * volume {ξ : Ed d | H (x, ξ) ∈ Icc a b} := by
  rw [← santaloH hH hR hc hEven hnd hL hRL ha hb hNT (F := fun q => f q.1) (hf.comp measurable_fst),
    lintegral_cubeBandH_fst hH hf]

end Flow

/-! ## The metric layer: fibre volume `vol(B¹) ((2b)^{d/2} - (2a)^{d/2}) / √det G(x)` -/

/-- The metric Hamiltonian has non-degenerate velocity: `{ξ | (G(x) ξ)_i = 0}` is a hyperplane
(the kernel of a nonzero functional, as `(G(x) e_i)_i = ⟨e_i, G(x) e_i⟩ > 0`). -/
theorem momGradNondeg_metricHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MomGradNondeg (metricHam G) := by
  intro x i
  set u : Ed d := EuclideanSpace.single i (1 : ℝ)
  have hu : u ≠ 0 := by
    intro h; have := congrArg (fun v : Ed d => v i) h; simp [u] at this
  set ℓ : Ed d →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (G x)
  have hℓu : ℓ u = ⟪u, G x u⟫ := by
    simp [ℓ, u, EuclideanSpace.inner_single_left]
  have hpos : 0 < ℓ u := hℓu ▸ hG.pos x u hu
  have hset : {ξ : Ed d | momGrad (metricHam G) (x, ξ) i = 0} = {ξ | ℓ ξ = 0} := by
    ext ξ; simp [momGrad_metricHam hG, ℓ]
  rw [hset]
  exact volume_setOf_clm_eq volume ℓ (e := (ℓ u)⁻¹ • u) (by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']) 0

/-- Diagonal scaling `w ↦ (c_k w_k)_k` on `ℝ^d`. -/
noncomputable def diagScale (c : Fin d → ℝ) : Ed d →ₗ[ℝ] Ed d where
  toFun w := WithLp.toLp 2 (fun k => c k * w k)
  map_add' u v := by ext k; simp [mul_add]
  map_smul' r u := by ext k; simp; ring

@[simp] lemma diagScale_apply (c : Fin d → ℝ) (w : Ed d) (k : Fin d) :
    diagScale c w k = c k * w k := rfl

lemma det_diagScale (c : Fin d → ℝ) : (diagScale c).det = ∏ k, c k := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (diagScale c) = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.det_diagonal]

/-- The shell `{η | ½|η|² ∈ [a, b]}` has volume `vol(B¹) ((2b)^{d/2} - (2a)^{d/2})`. -/
lemma volume_halfNormSq_shell {a b : ℝ} (ha : 0 < a) :
    (volume : Measure (Ed d)) {η | 1 / 2 * ‖η‖ ^ 2 ∈ Icc a b} =
      ENNReal.ofReal (Real.sqrt (2 * b) ^ d - Real.sqrt (2 * a) ^ d) *
        volume (ball (0 : Ed d) 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : {η : Ed 0 | 1 / 2 * ‖η‖ ^ 2 ∈ Icc a b} = ∅ := by
      ext η
      have : η = 0 := Subsingleton.elim _ _
      simp only [this, norm_zero, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; norm_num at h; linarith [h.1]
    rw [hempty]; simp
  have : Nontrivial (Ed d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  rcases le_or_gt a b with hab | hab
  · set r₁ := Real.sqrt (2 * a)
    set r₂ := Real.sqrt (2 * b)
    have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
    have hr₁₂ : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by linarith)
    have hshell : {η : Ed d | 1 / 2 * ‖η‖ ^ 2 ∈ Icc a b} = closedBall 0 r₂ \ ball 0 r₁ := by
      ext η
      simp only [mem_ofPred_eq, mem_Icc, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball,
        not_lt]
      have hn := norm_nonneg η
      have k1 : r₁ ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
      have k2 : r₂ ^ 2 = 2 * b := Real.sq_sqrt (by linarith)
      rw [← sq_le_sq₀ hr₁ hn, ← sq_le_sq₀ hn (hr₁.trans hr₁₂), k1, k2]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; constructor <;> linarith
    rw [hshell, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁₂))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall _ _ (hr₁.trans hr₁₂), Measure.addHaar_ball _ _ hr₁,
      finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ => measure_ball_lt_top.ne),
      ← ENNReal.ofReal_sub _ (by positivity)]
  · have hempty : {η : Ed d | 1 / 2 * ‖η‖ ^ 2 ∈ Icc a b} = ∅ := by
      ext η; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h; linarith
    have hneg : Real.sqrt (2 * b) ^ d - Real.sqrt (2 * a) ^ d ≤ 0 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith :
        2 * b ≤ 2 * a)) d
      linarith
    rw [hempty, measure_empty, ENNReal.ofReal_of_nonpos hneg, zero_mul]

/-- **Fibre volume of a general metric** (spectral theorem): for a cometric `G` and `0 < a`,
`|{ξ | ½ ⟨ξ, G(x) ξ⟩ ∈ [a, b]}| = vol(B¹) ((2b)^{d/2} - (2a)^{d/2}) / √det G(x)`. Since
`G = g⁻¹`, `1 / √det G(x) = √det g(x)` is the Riemannian volume density. -/
theorem volume_metricShell {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (x : Ed d)
    {a b : ℝ} (ha : 0 < a) :
    (volume : Measure (Ed d)) {ξ | metricHam G (x, ξ) ∈ Icc a b} =
      ENNReal.ofReal ((Real.sqrt (2 * b) ^ d - Real.sqrt (2 * a) ^ d) *
        (Real.sqrt (G x).det)⁻¹) * volume (ball (0 : Ed d) 1) := by
  set A : Ed d →ₗ[ℝ] Ed d := (G x : Ed d →ₗ[ℝ] Ed d)
  have hA : A.IsSymmetric := fun u w => hG.symm x u w
  have hn : Module.finrank ℝ (Ed d) = d := finrank_euclideanSpace_fin
  set bs := hA.eigenvectorBasis hn
  set lam := hA.eigenvalues hn
  have hAb : ∀ k, A (bs k) = lam k • bs k := fun k => hA.apply_eigenvectorBasis hn k
  have hlam : ∀ k, 0 < lam k := by
    intro k
    have h1 := hG.pos x (bs k) (bs.orthonormal.ne_zero k)
    change 0 < ⟪bs k, A (bs k)⟫ at h1
    rw [hAb, inner_smul_right, real_inner_self_eq_norm_sq, bs.orthonormal.1 k] at h1
    simpa using h1
  have hrepA : ∀ v k, bs.repr (A v) k = lam k * bs.repr v k := fun v k => by
    simpa using hA.eigenvectorBasis_apply_self_apply hn v k
  set c : Fin d → ℝ := fun k => (Real.sqrt (lam k))⁻¹
  set c' : Fin d → ℝ := fun k => Real.sqrt (lam k)
  set T : Ed d →ₗ[ℝ] Ed d := bs.repr.symm.toLinearMap ∘ₗ diagScale c ∘ₗ bs.repr.toLinearMap
  set T' : Ed d →ₗ[ℝ] Ed d := bs.repr.symm.toLinearMap ∘ₗ diagScale c' ∘ₗ bs.repr.toLinearMap
  have hrepT : ∀ η k, bs.repr (T η) k = c k * bs.repr η k := fun η k => by simp [T]
  have hTT' : ∀ ξ, T (T' ξ) = ξ := by
    intro ξ; apply bs.repr.injective; ext k
    rw [hrepT]
    simp [T', c, c', (Real.sqrt_pos.2 (hlam k)).ne']
  have hinner : ∀ u v : Ed d, ⟪u, v⟫ = ∑ k, bs.repr u k * bs.repr v k := fun u v => by
    rw [← bs.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bs.repr_apply_apply, bs.repr_apply_apply, real_inner_comm]
  have hquad : ∀ η, metricHam G (x, T η) = 1 / 2 * ‖η‖ ^ 2 := by
    intro η
    simp only [metricHam]
    congr 1
    change ⟪T η, A (T η)⟫ = ‖η‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, hinner, hinner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrepA, hrepT]
    have hs : Real.sqrt (lam k) ^ 2 = lam k := Real.sq_sqrt (hlam k).le
    have hs0 : Real.sqrt (lam k) ≠ 0 := (Real.sqrt_pos.2 (hlam k)).ne'
    simp only [c]
    field_simp
    rw [hs]; ring
  have hS : {ξ : Ed d | metricHam G (x, ξ) ∈ Icc a b} =
      T '' {η | 1 / 2 * ‖η‖ ^ 2 ∈ Icc a b} := by
    ext ξ
    constructor
    · intro h
      refine ⟨T' ξ, ?_, hTT' ξ⟩
      have := hquad (T' ξ)
      rw [hTT'] at this
      change 1 / 2 * ‖T' ξ‖ ^ 2 ∈ Icc a b
      rw [← this]; exact h
    · rintro ⟨η, hη, rfl⟩
      change metricHam G (x, T η) ∈ Icc a b
      rw [hquad]; exact hη
  have hdetT : T.det = ∏ k, c k := by
    rw [← det_diagScale c, ← LinearMap.det_conj (diagScale c) bs.repr.symm.toLinearEquiv]
    rfl
  have hdetA : (G x).det = ∏ k, lam k := by
    have := hA.det_eq_prod_eigenvalues hn
    simpa using this
  have hprod : ∏ k, c k = (Real.sqrt (G x).det)⁻¹ := by
    rw [hdetA, Real.sqrt_prod _ (fun k _ => (hlam k).le), ← Finset.prod_inv_distrib]
  have hcpos : 0 < ∏ k, c k := Finset.prod_pos fun k _ => inv_pos.2 (Real.sqrt_pos.2 (hlam k))
  rw [hS, Measure.addHaar_image_linearMap, volume_halfNormSq_shell ha, hdetT,
    abs_of_pos hcpos, hprod, ← mul_assoc, ← ENNReal.ofReal_mul (by rw [← hprod]; exact hcpos.le),
    mul_comm ((Real.sqrt (G x).det)⁻¹)]

/-! ## Santaló's formula for a general metric, and the Croke volume corollary -/

section MetricSantalo

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- Band non-trapping for the geodesic flow of `g = G⁻¹`. -/
abbrev IsNonTrappingBandMetric (L a b : ℝ) : Prop :=
  IsNonTrappingBandH (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) L a b

/-- Travel time of the geodesic flow of `g = G⁻¹` from a boundary point. -/
noncomputable abbrev metricTravelTime (L : ℝ) (q : Phase d) : ℝ :=
  travelTimeH (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) L q

/-- **Santaló's formula for a general metric** (boundary-measure form). -/
theorem santalo_metric {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8) (hNT : IsNonTrappingBandMetric hG hR L a b)
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in cubeBandH (metricHam G) L a b, F q =
      ∫⁻ q, (∫⁻ t in Ioo 0 (metricTravelTime hG hR L q), F (metricFlow hG hR t q))
        ∂(santaloMeasureH (metricHam G) L a b) :=
  santaloH _ hR _ (metricHam_velFlip G) (momGradNondeg_metricHam hG) hL hRL ha hb hNT hF

/-- **Santaló's formula for a general metric, volume form**: for measurable `f ≥ 0`,
`∫_{∂₊} ∫_0^{τ} f(x(t)) dt = vol(B¹) ((2b)^{d/2} - (2a)^{d/2}) ∫_{Q_L} f √det g dx`,
with `√det g = 1 / √det G` the Riemannian volume density of `g = G⁻¹`. -/
theorem santalo_volume_metric {L a b : ℝ} (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (ha : 3 / 8 ≤ a) (hb : b ≤ 5 / 8) (hNT : IsNonTrappingBandMetric hG hR L a b)
    {f : Ed d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, (∫⁻ t in Ioo 0 (metricTravelTime hG hR L q), f (metricFlow hG hR t q).1)
        ∂(santaloMeasureH (metricHam G) L a b) =
      (ENNReal.ofReal (Real.sqrt (2 * b) ^ d - Real.sqrt (2 * a) ^ d) *
        volume (ball (0 : Ed d) 1)) *
        ∫⁻ x in openCube d L, f x * ENNReal.ofReal (Real.sqrt (G x).det)⁻¹ := by
  refine (santaloH_volume _ hR _ (metricHam_velFlip G) (momGradNondeg_metricHam hG) hL hRL ha hb
    hNT hf).trans ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_ball_lt_top.ne)]
  refine lintegral_congr fun x => ?_
  rw [volume_metricShell hG x (by linarith), ENNReal.ofReal_mul' (inv_nonneg.2
    (Real.sqrt_nonneg _))]
  ring

end MetricSantalo

lemma measurableSet_faceSlabH {H : Phase d → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (L a b : ℝ)
    (i : Fin d) (s : Bool) :
    MeasurableSet (faceSlabH H L a b i s) := by
  have hfb := continuous_faceBase (d := d) L i s
  have hmi : Continuous fun y : Phase d => momGrad H y i :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_momGrad hH)
  refine ((measurableSet_openFace L i s).preimage (continuous_fst.comp hfb).measurable).inter
    ((measurableSet_lt (measurable_const.mul (hmi.comp hfb).measurable) measurable_const).inter
      ((measurableSet_Icc.preimage (hH.continuous.comp hfb).measurable).inter
        (measurableSet_Ioo.preimage (continuous_faceTime L i s).measurable)))

/-- The Santaló measure of a cometric depends only on its values on the boundary of the cube:
the boundary weight `|(G(y) ξ)_i|` and the energy `½ ⟨ξ, G(y) ξ⟩` are read at face points. -/
theorem santaloMeasureH_metricHam_congr {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) {L : ℝ} (hL : 0 < L) (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (a b : ℝ) : santaloMeasureH (metricHam G₁) L a b = santaloMeasureH (metricHam G₂) L a b := by
  have hface : ∀ i s (p : Phase d), facePoint L i s p.1 ∈ openFace L i s →
      G₁ (faceBase L i s p).1 = G₂ (faceBase L i s p).1 :=
    fun i s p hp => hbd _ (openFace_subset_frontier hL i s hp)
  have hslab : ∀ i s, faceSlabH (metricHam G₁) L a b i s = faceSlabH (metricHam G₂) L a b i s := by
    intro i s; ext p
    simp only [faceSlabH, mem_ofPred_eq, momGrad_metricHam hG₁, momGrad_metricHam hG₂]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, h4⟩
      · rwa [← hface i s p h1]
      · simpa [metricHam, hface i s p h1] using h3
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ?_, ?_, h4⟩
      · rwa [hface i s p h1]
      · simpa [metricHam, hface i s p h1] using h3
  simp only [santaloMeasureH]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hslab i s]
  congr 1
  refine withDensity_congr_ae (ae_restrict_of_forall_mem
    (measurableSet_faceSlabH (contDiff_metricHam hG₂.smooth) L a b i s) fun p hp => ?_)
  simp only [momGrad_metricHam hG₁, momGrad_metricHam hG₂, hface i s p hp.1]

/-- **Croke's volume corollary** (G5a, no simplicity needed). Two smooth metrics `g₁ = G₁⁻¹`,
`g₂ = G₂⁻¹` on `ℝ^d` that agree on the boundary of the cube `Q_L`, are non-trapping in an
energy band `[a, b] ⊆ [3/8, 5/8]` with `a < b`, and have the same travel times for almost every
inward boundary datum, have the same Riemannian volume of `Q_L`:
`∫_{Q_L} √det g₁ = ∫_{Q_L} √det g₂` (written `1 / √det Gₖ`). -/
theorem volume_eq_of_travelTime_eq (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R) {L a b : ℝ} (hL : 0 < L)
    (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 8 ≤ a) (hab : a < b) (hb : b ≤ 5 / 8)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L a b) (hNT₂ : IsNonTrappingBandMetric hG₂ hR L a b)
    (hbd : ∀ y ∈ frontier (openCube d L), G₁ y = G₂ y)
    (hτ : ∀ᵐ q ∂(santaloMeasureH (metricHam G₁) L a b),
      metricTravelTime hG₁ hR L q = metricTravelTime hG₂ hR L q) :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  have h₁ := santalo_volume_metric hG₁ hR hL hRL ha hb hNT₁ (f := fun _ => 1) measurable_const
  have h₂ := santalo_volume_metric hG₂ hR hL hRL ha hb hNT₂ (f := fun _ => 1) measurable_const
  rw [← santaloMeasureH_metricHam_congr hG₁ hG₂ hL hbd a b] at h₂
  have hlhs : ∫⁻ q, (∫⁻ t in Ioo 0 (metricTravelTime hG₁ hR L q), (1 : ℝ≥0∞))
        ∂(santaloMeasureH (metricHam G₁) L a b) =
      ∫⁻ q, (∫⁻ t in Ioo 0 (metricTravelTime hG₂ hR L q), (1 : ℝ≥0∞))
        ∂(santaloMeasureH (metricHam G₁) L a b) :=
    lintegral_congr_ae (hτ.mono fun q hq => by simp only [hq])
  simp only [one_mul] at h₁ h₂
  rw [h₁, h₂] at hlhs
  obtain ⟨hne, htop⟩ := santaloConst_ne_zero (d := d) (by linarith : (0 : ℝ) ≤ 2 * a)
    (by linarith : 2 * a < 2 * b) hd
  exact (ENNReal.mul_right_inj hne htop).1 hlhs

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
