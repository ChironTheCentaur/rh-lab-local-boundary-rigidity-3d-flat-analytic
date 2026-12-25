/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalPolarExp3D
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Simple Conformal Metrics Have Calibrated Chords (AH66K, rung C4)

A conformal metric `g = e^{2μ} I` is **simple on an open set `U`** (`IsSimpleOn`) if, for every
`p ∈ U`, the exponential map `exp_p` is a diffeomorphism from `exp_p⁻¹(U) \ {0}` onto `U \ {p}`:
written with the polar exponential map of rung C3, `expPolar p` is a bijection from
`polarDomain p U = {v ≠ 0 | exp_p(s v) ∈ U for all s ∈ (0, 1]}` onto `U \ {p}` whose derivative is
onto at every point. This is the textbook definition of a simple metric (Sharafutdinov 1994,
Pestov–Uhlmann 2005: `exp_x` is a diffeomorphism onto `M` for every `x`), taken on an open set
`U ⊆ closedBall 0 R` containing a slightly larger cube. The implication "no conjugate points and
strictly convex boundary ⇒ exp is a diffeomorphism" is NOT formalized: the hypothesis is the
diffeomorphism property itself.

## Main results
* `isOpen_polarDomain`: the domain of `exp_p` is open.
* `polarCalib_contDiffAt_norm_le`: the geodesic polar radius `u_p = N ∘ exp_p⁻¹` is `C¹` on
  `U \ {p}`, with `‖Du_p‖ ≤ e^{μ}` (inverse function theorem + rung C3).
* `exists_calibration_of_simple`: a cut-off of `u_p` is a calibration of `e^{2μ} I` on the closed
  cube `Q_L` when `p ∉ closure Q_L` (`IsCalibration`, rung R5b).
* `chordsCalibrated_of_isSimpleOn`: if `g` is simple on `U ⊇ closure Q_{L'}`, `L < L'`, and
  non-trapping on `Q_{L'}`, every inflow chord of `Q_L` is calibrated (`ChordsCalibrated`): the
  calibration is the polar radius from the point where the chord, run backwards, leaves `Q_{L'}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open Real Metric Set Filter Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

section Simple

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- The domain of `exp_p` inside `U`, punctured at `0`: velocities whose whole polar geodesic
segment `s ↦ exp_p(s v)`, `s ∈ (0, 1]`, lies in `U`. -/
def polarDomain (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  {v | v ≠ 0 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, expPolar hμ hR p (s • v) ∈ U}

/-- **Simple on `U`** (hypothesis; the textbook definition of a simple metric): for every
`p ∈ U`, `exp_p` is a bijection from its punctured domain onto `U \ {p}` with onto derivative. -/
structure IsSimpleOn (U : Set (Ed d)) : Prop where
  isOpen : IsOpen U
  subset_ball : U ⊆ closedBall 0 R
  bijOn : ∀ p ∈ U, BijOn (expPolar hμ hR p) (polarDomain hμ hR p U) (U \ {p})
  surj : ∀ p ∈ U, ∀ v ∈ polarDomain hμ hR p U,
    Function.Surjective (fderiv ℝ (expPolar hμ hR p) v)

lemma polarRadius_smul {p v : Ed d} {s : ℝ} (hs : 0 < s) :
    polarRadius μ p (s • v) = s * polarRadius μ p v := by
  simp only [polarRadius, norm_smul, Real.norm_eq_abs, abs_of_pos hs]; ring

lemma polarDir_smul {p v : Ed d} {s : ℝ} (hs : 0 < s) :
    polarDir μ p (s • v) = polarDir μ p v := by
  by_cases hv : v = 0
  · simp [hv, polarDir]
  have hN := polarRadius_pos (μ := μ) (p := p) hv
  rw [polarDir, polarDir, polarRadius_smul hs, smul_smul]
  congr 1
  field_simp

lemma expPolar_smul_eq {p v : Ed d} {s : ℝ} (hs : 0 < s) :
    expPolar hμ hR p (s • v) = (φ (s * polarRadius μ p v) (p, polarDir μ p v)).1 := by
  rw [expPolar, polarRadius_smul hs, polarDir_smul hs]

lemma polarDomain_ball {U : Set (Ed d)} (hU : IsSimpleOn hμ hR U) {p : Ed d} (hp : p ∈ U)
    {v : Ed d} (hv : v ∈ polarDomain hμ hR p U) :
    ∀ t ∈ Icc 0 (polarRadius μ p v), ‖(φ t (p, polarDir μ p v)).1‖ ≤ R := by
  intro t ht
  have hN := polarRadius_pos (μ := μ) (p := p) hv.1
  rcases ht.1.lt_or_eq with h | h
  · have hs : t / polarRadius μ p v ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
    have := hv.2 _ hs
    rw [expPolar_smul_eq hμ hR hs.1, div_mul_cancel₀ _ hN.ne'] at this
    simpa using hU.subset_ball this
  · rw [← h, conformalGeodesicFlow_zero]; simpa using hU.subset_ball hp

lemma continuousAt_polarDir {p v : Ed d} (hv : v ≠ 0) : ContinuousAt (polarDir μ p) v :=
  (differentiableAt_polarDir (μ := μ) p hv).continuousAt

/-- The punctured domain of `exp_p` is open (tube lemma over the compact segment `[0, 1]`). -/
lemma isOpen_polarDomain {U : Set (Ed d)} (hU : IsSimpleOn hμ hR U) {p : Ed d} (hp : p ∈ U) :
    IsOpen (polarDomain hμ hR p U) := by
  set X := {v : Ed d // v ≠ 0}
  set G : X × ℝ → Ed d := fun z => (φ (z.2 * polarRadius μ p z.1) (p, polarDir μ p z.1)).1
  have hdir : Continuous fun x : X => polarDir μ p x.1 :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_polarDir x.2).comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => polarRadius μ p x.1 :=
    continuous_const.mul (continuous_norm.comp continuous_subtype_val)
  have hG : Continuous G := by
    have hin : Continuous fun z : X × ℝ =>
        (((p, polarDir μ p z.1.1) : Phase d), z.2 * polarRadius μ p z.1.1) :=
      (continuous_const.prodMk (hdir.comp continuous_fst)).prodMk
        (continuous_snd.mul (hrad.comp continuous_fst))
    exact continuous_fst.comp ((continuous_jointFlow hμ hR).comp hin)
  have hA := isOpen_setOf_forall_Icc hG hU.isOpen 0 1
  have heq : polarDomain hμ hR p U =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, G (x, l) ∈ U} := by
    ext v
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨⟨v, hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [expPolar_smul_eq hμ hR h] at this
      · simp only [G, ← h, zero_mul, conformalGeodesicFlow_zero]; exact hp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun s hs => ?_⟩
      rw [expPolar_smul_eq hμ hR hs.1]
      exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact isOpen_ne.isOpenMap_subtype_val _ hA

lemma contDiffAt_polarRadius {p v : Ed d} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (polarRadius μ p) v :=
  contDiffAt_const.mul (contDiffAt_norm ℝ hv)

lemma contDiffAt_expPolar {p v : Ed d} (hv : v ≠ 0) : ContDiffAt ℝ 1 (expPolar hμ hR p) v := by
  have hN := contDiffAt_polarRadius (μ := μ) (p := p) hv
  have hdir : ContDiffAt ℝ 1 (polarDir μ p) v :=
    (hN.inv (polarRadius_pos hv).ne').smul contDiffAt_id
  have hin : ContDiffAt ℝ 1
      (fun w : Ed d => (((p, polarDir μ p w) : Phase d), polarRadius μ p w)) v :=
    (contDiffAt_const.prodMk hdir).prodMk hN
  exact contDiff_fst.contDiffAt.comp v
    ((conformalGeodesicFlow_contDiff hμ hR 1).contDiffAt.comp v hin)

/-- The geodesic polar radius from `p`: `u_p(y) = N(exp_p⁻¹ y)`. -/
noncomputable def polarCalib (U : Set (Ed d)) (p y : Ed d) : ℝ :=
  polarRadius μ p (invFunOn (expPolar hμ hR p) (polarDomain hμ hR p U) y)

/-- **The polar radius is `C¹` on `U \ {p}`, with `‖Du_p‖ ≤ e^{μ}`.** -/
theorem polarCalib_contDiffAt_norm_le {U : Set (Ed d)} (hU : IsSimpleOn hμ hR U) {p : Ed d}
    (hp : p ∈ U) {x : Ed d} (hx : x ∈ U \ {p}) :
    ContDiffAt ℝ 1 (polarCalib hμ hR U p) x ∧
      ‖fderiv ℝ (polarCalib hμ hR U p) x‖ ≤ Real.exp (μ x) := by
  set D := polarDomain hμ hR p U
  have hbij := hU.bijOn p hp
  obtain ⟨v, hvD, hxv⟩ := hbij.surjOn hx
  subst hxv
  have hv : v ≠ 0 := hvD.1
  have hf := contDiffAt_expPolar hμ hR (p := p) hv
  set f' := fderiv ℝ (expPolar hμ hR p) v
  have hsurj : Function.Surjective f' := hU.surj p hp v hvD
  have hinj : Function.Injective f' :=
    (LinearMap.injective_iff_surjective (f := (f' : Ed d →ₗ[ℝ] Ed d))).2 hsurj
  set e : Ed d ≃L[ℝ] Ed d :=
    (LinearEquiv.ofBijective (f' : Ed d →ₗ[ℝ] Ed d) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : Ed d →L[ℝ] Ed d) = f' := by ext; rfl
  have hf' : HasFDerivAt (expPolar hμ hR p) (e : Ed d →L[ℝ] Ed d) v := by
    rw [he]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hf' one_ne_zero
  set g := invFunOn (expPolar hμ hR p) D
  have hg : ∀ᶠ w in 𝓝 v, g (expPolar hμ hR p w) = w := by
    filter_upwards [(isOpen_polarDomain hμ hR hU hp).mem_nhds hvD] with w hw
    exact hbij.injOn.leftInvOn_invFunOn hw
  have hloc := hs.localInverse_unique hg
  have hLc : ContDiffAt ℝ 1 (hs.localInverse (expPolar hμ hR p) e v)
      (expPolar hμ hR p v) := hf.to_localInverse hf' one_ne_zero
  have hLv : hs.localInverse (expPolar hμ hR p) e v (expPolar hμ hR p v) = v :=
    hs.localInverse_apply_image
  have hNL : ContDiffAt ℝ 1
      (polarRadius μ p ∘ hs.localInverse (expPolar hμ hR p) e v)
      (expPolar hμ hR p v) := by
    refine ContDiffAt.comp _ ?_ hLc
    rw [hLv]; exact contDiffAt_polarRadius hv
  have hcd : ContDiffAt ℝ 1 (polarCalib hμ hR U p) (expPolar hμ hR p v) :=
    hNL.congr_of_eventuallyEq (hloc.mono fun y hy => by simp [polarCalib, g, D, hy])
  refine ⟨hcd, ?_⟩
  refine norm_fderiv_le_of_polar hμ hR hv (polarDomain_ball hμ hR hU hp hvD) hsurj
    (hcd.differentiableAt one_ne_zero) ?_
  exact hg.mono fun w hw => by simp [polarCalib, g, D, comp_apply, hw]

/-- **A calibration from `p`.** If `g` is simple on `U` and a compact `K` lies in `U \ {p}`, a
smooth cut-off of the polar radius `u_p` calibrates `e^{2μ} I` on `K` and equals `u_p` on `K`. -/
theorem exists_calibration_of_simple {U : Set (Ed d)} (hU : IsSimpleOn hμ hR U) {p : Ed d}
    (hp : p ∈ U) {K : Set (Ed d)} (hK : IsCompact K) (hKU : K ⊆ U \ {p}) :
    ∃ u : Ed d → ℝ, IsCalibration μ K u ∧ ∀ x ∈ K, u x = polarCalib hμ hR U p x := by
  have hO : IsOpen (U \ {p}) := hU.isOpen.sdiff isClosed_singleton
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKU
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl
    (isClosed_cthickening (δ := δ / 2) (E := K))
    (disjoint_compl_left_iff_subset.2
      (cthickening_subset_thickening' (δ₁ := δ / 2) hδ (by linarith) K))
  have htsupp : tsupport χ ⊆ U \ {p} := by
    refine (closure_mono fun y hy => ?_).trans
      ((closure_thickening_subset_cthickening δ K).trans hδO)
    by_contra h
    exact hy ((hχ0 y).1 h)
  have hone : ∀ y ∈ thickening (δ / 2) K, χ y = 1 := fun y hy =>
    (hχ1 y).1 (thickening_subset_cthickening _ _ hy)
  set u : Ed d → ℝ := fun y => χ y * polarCalib hμ hR U p y
  have hloc : ∀ x ∈ K, u =ᶠ[𝓝 x] polarCalib hμ hR U p := fun x hx => by
    filter_upwards [(isOpen_thickening (δ := δ / 2) (E := K)).mem_nhds
      (self_subset_thickening (half_pos hδ) K hx)]
      with y hy
    simp [u, hone y hy]
  refine ⟨u, ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · by_cases hy : y ∈ U \ {p}
    · exact hχ.contDiffAt.mul (polarCalib_contDiffAt_norm_le hμ hR hU hp hy).1
    · have h0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (htsupp h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      simp [u, hz]
  · rw [(hloc x hx).fderiv_eq]
    exact (polarCalib_contDiffAt_norm_le hμ hR hU hp (hKU hx)).2
  · exact (hloc x hx).eq_of_nhds

lemma polarRadius_eq_sqrt (p w : Ed d) :
    polarRadius μ p w = Real.sqrt (conformalEnergy μ (p, w)) := by
  rw [conformalEnergy, polarRadius, show Real.exp (2 * μ p) = Real.exp (μ p) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]

lemma closure_openCube_subset_openCube {L L' : ℝ} (h : L < L') :
    closure (openCube d L) ⊆ openCube d L' := fun _ hx i =>
  (closure_openCube_subset L hx i).trans_lt (by linarith)

/-- **Simple metrics have calibrated chords (C4).** If `e^{2μ} I` is simple on an open
`U ⊇ closure Q_{L'}` with `L < L'`, and non-trapping in the band on `Q_{L'}`, every inflow chord
of `Q_L` is calibrated. The calibration is the polar radius from the point `p` where the chord,
run backwards, leaves `Q_{L'}`; `p` is outside the closed cube `Q_L`. -/
theorem chordsCalibrated_of_isSimpleOn {U : Set (Ed d)} (hU : IsSimpleOn hμ hR U) {L L' : ℝ}
    (hLL : L < L') (hKU : closure (openCube d L') ⊆ U)
    (hNT : IsNonTrappingBand hμ hR L' (3 / 4) (5 / 4)) : ChordsCalibrated hμ hR L := by
  intro τ q hq
  have hLsub := closure_openCube_subset_openCube (d := d) hLL
  have hqL' : q.1 ∈ openCube d L' := hLsub (frontier_subset_closure hq.start)
  obtain ⟨σ, hσ, hfr, hin⟩ := exists_backward_entry hμ hR hNT (q := q) ⟨hqL', hq.energy⟩
  set P := φ (-σ) q with hP
  set p := P.1
  set w := P.2
  have hshift : ∀ s, φ s (p, w) = φ (s - σ) q := fun s => by
    rw [show ((p, w) : Phase d) = P from rfl, hP, ← conformalGeodesicFlow_add, sub_eq_add_neg]
  have hE : conformalEnergy μ (p, w) = conformalEnergy μ q :=
    conformalGeodesicFlow_energy hμ hR q (-σ)
  have hEb : conformalEnergy μ (p, w) ∈ Icc (3 / 4 : ℝ) (5 / 4) := hE ▸ hq.energy
  have hpU : p ∈ U := hKU (frontier_subset_closure hfr)
  have hpK : p ∉ closure (openCube d L) := fun h => by
    have hfr' := hfr
    rw [(isOpen_openCube L').frontier_eq] at hfr'
    exact hfr'.2 (hLsub h)
  have hinU : ∀ s ∈ Icc 0 (σ + τ), (φ s (p, w)).1 ∈ U := by
    intro s hs
    rcases le_or_gt s σ with h | h
    · rcases hs.1.lt_or_eq with h0 | h0
      · exact hKU (subset_closure (hin s ⟨h0, h⟩))
      · rw [← h0, conformalGeodesicFlow_zero]; exact hpU
    · rw [hshift]
      exact hKU (subset_closure (hLsub (hq.mem_closure hμ hR
        ⟨by linarith, by linarith [hs.2]⟩)))
  have hball : ∀ s ∈ Icc 0 (σ + τ), ‖(φ s (p, w)).1‖ ≤ R := fun s hs => by
    simpa using hU.subset_ball (hinU s hs)
  have hw0 : w ≠ 0 := by
    rintro h
    have : conformalEnergy μ (p, w) = 0 := by simp [conformalEnergy, h]
    rw [this] at hEb; linarith [hEb.1]
  have hexp : ∀ s ∈ Ioc 0 (σ + τ), expPolar hμ hR p (s • w) = (φ s (p, w)).1 := fun s hs =>
    expPolar_smul hμ hR hEb hs.1 fun u hu => hball u ⟨hu.1, hu.2.trans hs.2⟩
  have hdom : ∀ s ∈ Ioc 0 (σ + τ), s • w ∈ polarDomain hμ hR p U := by
    intro s hs
    refine ⟨smul_ne_zero hs.1.ne' hw0, fun r hr => ?_⟩
    have hrs : r * s ∈ Ioc 0 (σ + τ) :=
      ⟨mul_pos hr.1 hs.1, by nlinarith [hr.2, hs.2, hs.1]⟩
    rw [smul_smul, hexp _ hrs]
    exact hinU _ ⟨hrs.1.le, hrs.2⟩
  have hval : ∀ s ∈ Ioc 0 (σ + τ), polarCalib hμ hR U p (φ s (p, w)).1 =
      s * Real.sqrt (conformalEnergy μ q) := fun s hs => by
    rw [polarCalib, ← hexp s hs, (hU.bijOn p hpU).injOn.leftInvOn_invFunOn (hdom s hs),
      polarRadius_smul hs.1, polarRadius_eq_sqrt, hE]
  have hKc := isCompact_closure_openCube d L
  obtain ⟨u, hu, hueq⟩ := exists_calibration_of_simple hμ hR hU hpU hKc
    fun x hx => ⟨hKU (subset_closure (hLsub hx)), fun h => hpK (h ▸ hx)⟩
  refine ⟨u, hu, ?_⟩
  have hstart : q.1 = (φ σ (p, w)).1 := by rw [hshift, sub_self, conformalGeodesicFlow_zero]
  have hend : (φ τ q).1 = (φ (σ + τ) (p, w)).1 := by rw [hshift, add_sub_cancel_left]
  have hσmem : σ ∈ Ioc 0 (σ + τ) := ⟨hσ, by linarith [hq.nonneg]⟩
  have hστ : σ + τ ∈ Ioc 0 (σ + τ) := ⟨by linarith [hq.nonneg], le_rfl⟩
  have hu1 : u (φ τ q).1 = (σ + τ) * Real.sqrt (conformalEnergy μ q) := by
    rw [hueq _ (hq.mem_closure hμ hR ⟨hq.nonneg, le_rfl⟩), hend, hval _ hστ]
  have hu0 : u q.1 = σ * Real.sqrt (conformalEnergy μ q) := by
    rw [hueq _ (frontier_subset_closure hq.start), hstart, hval _ hσmem]
  have hchord : ∀ t ∈ Icc 0 τ, ‖(φ t q).1‖ ≤ R := fun t ht => by
    simpa using hU.subset_ball (hKU (subset_closure (hLsub (hq.mem_closure hμ hR ht))))
  rw [riemCurveLen_geodesicChord hμ hR μ hq.energy hq.nonneg hchord, hu1, hu0]
  simp only [sub_self, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  nlinarith [Real.sqrt_nonneg (conformalEnergy μ q)]

lemma openCube_mono {L L' : ℝ} (h : L ≤ L') : openCube d L ⊆ openCube d L' := fun _ hx i =>
  (hx i).trans_le (by linarith)

/-- Non-trapping on a larger cube implies non-trapping on a smaller one. -/
lemma isNonTrapping_mono {L L' T : ℝ} (h : L ≤ L') (hNT : IsNonTrapping hμ hR L' T) :
    IsNonTrapping hμ hR L T := fun q hq hE => by
  obtain ⟨t, ht, hout⟩ := hNT q (closure_mono (openCube_mono h) hq) hE
  exact ⟨t, ht, fun hin => hout (openCube_mono h hin)⟩

end Simple

/-! ## C5: Mukhometov's theorem for simple conformal metrics -/

/-- **Mukhometov's conformal boundary rigidity on the 3D cube, for simple metrics.** Two smooth
conformal metrics `e^{2μ₁} I`, `e^{2μ₂} I`, each simple on an open set containing a slightly
larger closed cube `Q_{L'}` and non-trapping on `Q_{L'}`, with equal distances between boundary
points of `Q_L`, coincide on the closed cube `Q_L`. No chord hypothesis remains. -/
theorem mukhometov_conformal_rigidity_3D_simpleOn {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hLR : Real.sqrt 3 * (L' / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L' T₁) (hNT₂ : IsNonTrapping hμ₂ hR L' T₂)
    {U₁ U₂ : Set (Ed 3)} (hU₁ : IsSimpleOn hμ₁ hR U₁) (hU₂ : IsSimpleOn hμ₂ hR U₂)
    (hK₁ : closure (openCube 3 L') ⊆ U₁) (hK₂ : closure (openCube 3 L') ⊆ U₂)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∀ x ∈ closure (openCube 3 L), μ₁ x = μ₂ x := by
  have hLR' : Real.sqrt 3 * (L / 2) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) hLR
  have hb : Real.sqrt ((3 : ℕ) : ℝ) * L' / 2 ≤ R := sqrt_three_half hLR
  exact mukhometov_conformal_rigidity_3D_simple hμ₁ hμ₂ hR hL hLR'
    (isNonTrapping_mono hμ₁ hR hLL.le hNT₁) (isNonTrapping_mono hμ₂ hR hLL.le hNT₂)
    (chordsCalibrated_of_isSimpleOn hμ₁ hR hU₁ hLL hK₁ (hNT₁.band hμ₁ hR hb))
    (chordsCalibrated_of_isSimpleOn hμ₂ hR hU₂ hLL hK₂ (hNT₂.band hμ₂ hR hb)) hdist

/-- **Flat form for simple metrics.** A smooth conformal metric on the 3D cube that is simple on
an open set containing a slightly larger closed cube, non-trapping there, and has Euclidean
distances between boundary points, is Euclidean on the closed cube. -/
theorem mukhometov_conformal_flat_3D_simpleOn {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {R : ℝ} (hR : 0 < R) {L L' : ℝ} (hL : 0 < L) (hLL : L < L')
    (hLR : 3 * Real.sqrt 3 * L / 2 ≤ R) (hLR' : Real.sqrt 3 * (L' / 2) ≤ R) {T : ℝ}
    (hNT : IsNonTrapping hμ hR L' T) {U : Set (Ed 3)} (hU : IsSimpleOn hμ hR U)
    (hK : closure (openCube 3 L') ⊆ U)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric fun _ => 0) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = 0 :=
  mukhometov_conformal_flat_3D_simple hμ hR hL hLR (isNonTrapping_mono hμ hR hLL.le hNT)
    (chordsCalibrated_of_isSimpleOn hμ hR hU hLL hK (hNT.band hμ hR (sqrt_three_half hLR'))) hdist

/-- **Boundary distances determine the volume (conformal class, Croke's corollary).** Under the
hypotheses of `mukhometov_conformal_rigidity_3D_simpleOn`, the two metrics have the same volume
`∫_{Q_L} e^{3μ}`. In the conformal class this follows from rigidity itself; Croke's corollary for
general (non-conformal) simple metrics is not formalized here. -/
theorem volume_eq_of_boundary_distances_simpleOn {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁) (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R)
    {L L' : ℝ} (hL : 0 < L) (hLL : L < L') (hLR : Real.sqrt 3 * (L' / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping hμ₁ hR L' T₁) (hNT₂ : IsNonTrapping hμ₂ hR L' T₂)
    {U₁ U₂ : Set (Ed 3)} (hU₁ : IsSimpleOn hμ₁ hR U₁) (hU₂ : IsSimpleOn hμ₂ hR U₂)
    (hK₁ : closure (openCube 3 L') ⊆ U₁) (hK₂ : closure (openCube 3 L') ⊆ U₂)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∫ x in openCube 3 L, Real.exp (3 * μ₁ x) = ∫ x in openCube 3 L, Real.exp (3 * μ₂ x) := by
  have h := mukhometov_conformal_rigidity_3D_simpleOn hμ₁ hμ₂ hR hL hLL hLR hNT₁ hNT₂ hU₁ hU₂
    hK₁ hK₂ hdist
  refine MeasureTheory.setIntegral_congr_fun (isOpen_openCube L).measurableSet fun x hx => ?_
  simp only [h x (subset_closure hx)]

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
