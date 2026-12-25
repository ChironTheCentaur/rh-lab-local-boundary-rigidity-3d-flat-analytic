/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricCrokeVolume3D
public import MathlibExt.Analysis.Scattering.ConformalSantalo3D
public import MathlibExt.Topology.Maps.ProperLocalHomeomorph
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The Exponential Map of a General Metric Is a Diffeomorphism (G5b, piece P1)

For a smooth cometric `G = g⁻¹` (no conformal structure) the exponential map at `p` is written in
**covector polar form**: with `N(ξ) = √⟨ξ, G(p) ξ⟩` and `θ = ξ / N(ξ)` on the unit shell
`H(p, θ) = 1/2`,

  `metricExp p ξ = x(N(ξ))`,  `x` the unit-speed geodesic of `metricFlow` from `(p, θ)`,

and `metricExp p 0 = p`. We prove:

* `metricExp p` is smooth away from `0` (`contDiffAt_metricExp`) and **smooth at `0`** for
  `|p| < R` (`contDiffAt_metricExp_zero`), with `D metricExp_p(0) = G(p)`
  (`hasStrictFDerivAt_metricExp_zero`).
  The polar form is singular at `0`; smoothness comes from a second Hamiltonian flow, that of
  `H + 1/2`, whose energy band `H + 1/2 ∈ [3/8, 5/8]` covers all small momenta. By momentum
  scaling and uniqueness, `metricExp p ξ` is its time-one position from `(p, ξ)` for small `ξ`
  (`metricExp_eq_lowFlow`).
* **No conjugate points ⇒ diffeomorphism** (`isMetricSimpleOn_of_noConjugatePoints`): on an open,
  simply connected `U ⊆ closedBall 0 R`, if `D metricExp_p` is onto on the domain of `exp_p`,
  `U` is geodesically convex and every unit geodesic leaves `U` by a fixed time, then for every
  `p ∈ U`, `metricExp p` is a bijection from its domain onto `U` with invertible strict derivative
  at every point (`bijOn_metricExp_expDomain`, `exists_hasStrictFDerivAt_metricExp`), hence from
  the punctured domain onto `U \ {p}` (`IsMetricSimpleOn`). The inverse is smooth
  (`contDiffOn_metricExp_symm`).

The topology (a proper local homeomorphism onto a simply connected space is bijective) is
`MathlibExt.Topology.ProperLocalHomeomorph.bijOn_of_hasStrictFDerivAt_of_proper`. No strictly
convex boundary is assumed: `U` is any open set satisfying the convexity hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Topology.ProperLocalHomeomorph

variable {d : ℕ}

/-! ## The polar exponential map -/

/-- The `G(p)`-length of a covector, `N(ξ) = √⟨ξ, G(p) ξ⟩` (so `H(p, ξ) = N(ξ)² / 2`). -/
noncomputable def metricNorm (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : ℝ :=
  Real.sqrt ⟪ξ, G p ξ⟫

/-- The unit-shell direction `ξ / N(ξ)`. -/
noncomputable def metricDir (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : Ed d :=
  (metricNorm G p ξ)⁻¹ • ξ

section Exp

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Polar exponential map** of the metric `g = G⁻¹` at `p`, on covectors:
`exp_p(ξ) = x(N(ξ))`, `x` the unit-speed geodesic from `(p, ξ / N(ξ))`. -/
noncomputable def metricExp (p ξ : Ed d) : Ed d :=
  (metricFlow hG hR (metricNorm G p ξ) (p, metricDir G p ξ)).1

include hG in
lemma inner_cometric_nonneg (p ξ : Ed d) : 0 ≤ ⟪ξ, G p ξ⟫ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · exact (hG.pos p ξ hξ).le

include hG in
lemma metricNorm_pos {p ξ : Ed d} (hξ : ξ ≠ 0) : 0 < metricNorm G p ξ :=
  Real.sqrt_pos.2 (hG.pos p ξ hξ)

@[simp] lemma metricNorm_zero (p : Ed d) : metricNorm G p 0 = 0 := by
  simp [metricNorm]

include hG in
lemma metricNorm_sq (p ξ : Ed d) : metricNorm G p ξ ^ 2 = ⟪ξ, G p ξ⟫ :=
  Real.sq_sqrt (inner_cometric_nonneg hG p ξ)

lemma metricNorm_smul (p ξ : Ed d) {s : ℝ} (hs : 0 ≤ s) :
    metricNorm G p (s • ξ) = s * metricNorm G p ξ := by
  have h : ⟪s • ξ, G p (s • ξ)⟫ = s ^ 2 * ⟪ξ, G p ξ⟫ := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [metricNorm, h, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs, metricNorm]

include hG in
lemma metricDir_smul (p ξ : Ed d) {s : ℝ} (hs : 0 < s) :
    metricDir G p (s • ξ) = metricDir G p ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ, metricDir]
  have hN := metricNorm_pos hG (p := p) hξ
  rw [metricDir, metricDir, metricNorm_smul p ξ hs.le, smul_smul]
  congr 1
  field_simp

include hG in
lemma smul_metricDir (p ξ : Ed d) : metricNorm G p ξ • metricDir G p ξ = ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ, metricDir]
  rw [metricDir, smul_smul, mul_inv_cancel₀ (metricNorm_pos hG hξ).ne', one_smul]

include hG in
/-- The direction lies on the unit shell `H(p, θ) = 1/2`. -/
lemma metricHam_metricDir {p ξ : Ed d} (hξ : ξ ≠ 0) : metricHam G (p, metricDir G p ξ) = 1 / 2 := by
  have hN := metricNorm_pos hG (p := p) hξ
  rw [metricDir, metricHam_smul]
  simp only [metricHam]
  rw [← metricNorm_sq hG p ξ]
  field_simp

lemma metricExp_zero (p : Ed d) : metricExp hG hR p 0 = p := by
  simp [metricExp, metricFlow_zero]

/-- Along a ray, `exp_p(s ξ) = x(s N(ξ))` with the same direction. -/
lemma metricExp_smul (p ξ : Ed d) {s : ℝ} (hs : 0 < s) :
    metricExp hG hR p (s • ξ) =
      (metricFlow hG hR (s * metricNorm G p ξ) (p, metricDir G p ξ)).1 := by
  rw [metricExp, metricNorm_smul p ξ hs.le, metricDir_smul hG p ξ hs]

/-! ### Smoothness away from the origin -/

lemma contDiff_inner_cometric (p : Ed d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Ed d => ⟪ξ, G p ξ⟫) :=
  contDiff_id.inner ℝ (G p).contDiff

lemma continuous_metricNorm (p : Ed d) : Continuous (metricNorm G p) :=
  Real.continuous_sqrt.comp (contDiff_inner_cometric p).continuous

include hG in
lemma contDiffAt_metricNorm (p : Ed d) {ξ : Ed d} (hξ : ξ ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (metricNorm G p) ξ :=
  ((contDiff_inner_cometric p).contDiffAt.of_le (by exact_mod_cast le_top)).sqrt
    (hG.pos p ξ hξ).ne'

include hG in
lemma contDiffAt_metricDir (p : Ed d) {ξ : Ed d} (hξ : ξ ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (metricDir G p) ξ :=
  ((contDiffAt_metricNorm hG p hξ n).inv (metricNorm_pos hG hξ).ne').smul contDiffAt_id

lemma contDiff_metricFlow_fst (n : ℕ) :
    ContDiff ℝ n (fun z : Phase d × ℝ => (metricFlow hG hR z.2 z.1).1) :=
  contDiff_fst.comp (metricFlow_contDiff hG hR n)

/-- `exp_p` is `C^n` away from the origin. -/
lemma contDiffAt_metricExp (p : Ed d) {ξ : Ed d} (hξ : ξ ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (metricExp hG hR p) ξ := by
  have hin : ContDiffAt ℝ n (fun ξ : Ed d => ((p, metricDir G p ξ), metricNorm G p ξ)) ξ :=
    (contDiffAt_const.prodMk (contDiffAt_metricDir hG p hξ n)).prodMk
      (contDiffAt_metricNorm hG p hξ n)
  exact (contDiff_metricFlow_fst hG hR n).contDiffAt.comp ξ hin

/-! ### The low-energy flow and smoothness at the origin -/

/-- The shifted Hamiltonian `H + 1/2`: same field, energy band `H ∈ [-1/8, 1/8]`. -/
noncomputable def lowHam (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ := metricHam G q + 1 / 2

include hG in
lemma contDiff_lowHam : ContDiff ℝ (⊤ : ℕ∞) (lowHam G) :=
  (contDiff_metricHam hG.smooth).add contDiff_const

include hG in
lemma isCoerciveOn_lowHam (R : ℝ) : IsCoerciveOn (lowHam G) R := by
  obtain ⟨C, hC⟩ := isCoerciveOn_metricHam hG R
  exact ⟨C, fun q hx hH => hC q hx (by simp only [lowHam] at hH; linarith)⟩

lemma hamField_lowHam (q : Phase d) : hamField (lowHam G) q = hamField (metricHam G) q := by
  have h : fderiv ℝ (lowHam G) q = fderiv ℝ (metricHam G) q := by
    change fderiv ℝ (fun q => metricHam G q + 1 / 2) q = _
    exact fderiv_add_const _
  simp only [hamField, momGrad, posGrad, h]

/-- The geodesic flow on the low-energy band (the flow of `H + 1/2`). -/
noncomputable def lowFlow (t : ℝ) (q : Phase d) : Phase d :=
  hamFlow (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) t q

include hG in
lemma hamField_metricHam_zero (x : Ed d) : hamField (metricHam G) (x, 0) = 0 := by
  have h := hamField_metricHam_smul hG x 0 0
  simp only [zero_smul] at h
  rw [h]; simp

lemma lowFlow_zero_momentum (x : Ed d) (t : ℝ) : lowFlow hG hR t (x, 0) = (x, 0) := by
  refine (hamFlow_unique (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) (γ := fun _ => (x, 0))
    rfl (fun s => ?_) t).symm
  simp only [hamCutoffField, hamField_lowHam, hamField_metricHam_zero hG, smul_zero]
  exact hasDerivAt_const _ _

/-- **Bounded speed:** the cut-off flow moves at most `M` per unit time. -/
lemma exists_metricFlow_speed_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : Phase d) (t : ℝ), 0 ≤ t → ‖(metricFlow hG hR t q).1 - q.1‖ ≤ M * t := by
  obtain ⟨M, K, hM, -⟩ := hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR
    (isCoerciveOn_metricHam hG R)
  refine ⟨M, M.2, fun q t ht => ?_⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun s => metricFlow hG hR s q)
      (hamCutoffField (metricHam G) hR (metricFlow hG hR s q)) (Icc 0 t) s := fun s _ =>
    (hamFlow_hasDerivAt _ hR _ q s).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun s _ => hM _) t ⟨ht, le_rfl⟩
  rw [sub_zero, metricFlow_zero] at h
  calc ‖(metricFlow hG hR t q).1 - q.1‖ = ‖(metricFlow hG hR t q - q).1‖ := rfl
    _ ≤ ‖metricFlow hG hR t q - q‖ := norm_fst_le _
    _ ≤ M * t := h

/-- **Polar map = low-energy flow at time one**, for `ξ ≠ 0` with `N(ξ) ≤ 1/2` whose unit geodesic
stays in the ball up to time `N(ξ)`. -/
theorem metricExp_eq_lowFlow {p ξ : Ed d} (hξ : ξ ≠ 0) (hN : metricNorm G p ξ ≤ 1 / 2)
    (hball : ∀ s ∈ Icc 0 (metricNorm G p ξ),
      ‖(metricFlow hG hR s (p, metricDir G p ξ)).1‖ ≤ R) :
    metricExp hG hR p ξ = (lowFlow hG hR 1 (p, ξ)).1 := by
  set q : Phase d := (p, metricDir G p ξ)
  set r := metricNorm G p ξ
  have hr : 0 < r := metricNorm_pos hG hξ
  have hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hξ]; norm_num
  set γ : ℝ → Phase d := fun u =>
    ((metricFlow hG hR (r * u) q).1, r • (metricFlow hG hR (r * u) q).2)
  have hγ0 : γ 0 = (p, ξ) := by
    simp only [γ, mul_zero, metricFlow_zero, q]
    rw [smul_metricDir hG]
  have hlow : lowHam G (p, ξ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    have h1 : metricHam G (p, ξ) = 1 / 2 * r ^ 2 := by
      simp only [metricHam, r, metricNorm_sq hG]
    have h2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    simp only [lowHam, h1]
    constructor <;> nlinarith [sq_nonneg r]
  have hru : ∀ u ∈ Icc (0 : ℝ) 1, r * u ∈ Icc 0 r := fun u hu =>
    ⟨mul_nonneg hr.le hu.1, by nlinarith [hu.2]⟩
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(γ s).1‖ ≤ R ∧ HasDerivAt γ (hamField (lowHam G) (γ s)) s := by
    intro u hu
    refine ⟨hball _ (hru u hu), ?_⟩
    rw [hamField_lowHam]
    have hW := hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR
      (isCoerciveOn_metricHam hG R) hq (hball _ (hru u hu))
    have hc : HasDerivAt (fun u => metricFlow hG hR (r * u) q)
        (r • hamField (metricHam G) (metricFlow hG hR (r * u) q)) u := by
      have := hW.scomp u ((hasDerivAt_id u).const_mul r)
      rw [mul_one] at this
      exact this
    set Lr : Phase d →L[ℝ] Phase d :=
      (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod (r • ContinuousLinearMap.snd ℝ (Ed d) (Ed d))
    have hd' := Lr.hasFDerivAt.comp_hasDerivAt u hc
    have hfun : γ = Lr ∘ fun u => metricFlow hG hR (r * u) q := by
      funext u; simp [γ, Lr]
    rw [hfun]
    refine hd'.congr_deriv ?_
    change Lr (r • hamField (metricHam G) (metricFlow hG hR (r * u) q)) =
      hamField (metricHam G) (Lr (metricFlow hG hR (r * u) q))
    have hL : Lr (metricFlow hG hR (r * u) q) =
        ((metricFlow hG hR (r * u) q).1, r • (metricFlow hG hR (r * u) q).2) := rfl
    rw [hL, hamField_metricHam_smul hG]
    simp only [Lr, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', Prod.smul_fst,
      Prod.smul_snd, smul_smul, sq]
  have h1 := hamFlow_eq_of_hamilton (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) hlow hγ0
    hγ 1 ⟨zero_le_one, le_rfl⟩
  have : metricExp hG hR p ξ = (γ 1).1 := by simp [γ, metricExp, q, r]
  rw [this, h1]; rfl

/-- Near the origin, `exp_p` is the time-one position of the low-energy flow. -/
lemma metricExp_eventuallyEq_lowFlow {p : Ed d} (hp : ‖p‖ < R) :
    metricExp hG hR p =ᶠ[𝓝 0] fun ξ => (lowFlow hG hR 1 (p, ξ)).1 := by
  obtain ⟨M, hM0, hM⟩ := exists_metricFlow_speed_bound hG hR
  set δ := min (1 / 2 : ℝ) ((R - ‖p‖) / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hmem : {ξ : Ed d | metricNorm G p ξ < δ} ∈ 𝓝 (0 : Ed d) :=
    (isOpen_lt (continuous_metricNorm p) continuous_const).mem_nhds
      (show metricNorm G p 0 < δ by rw [metricNorm_zero]; exact hδ)
  filter_upwards [hmem] with ξ hξN
  by_cases hξ : ξ = 0
  · subst hξ; rw [metricExp_zero, lowFlow_zero_momentum]
  refine metricExp_eq_lowFlow hG hR hξ (hξN.le.trans (min_le_left _ _)) fun s hs => ?_
  have h := hM (p, metricDir G p ξ) s hs.1
  have hsδ : s ≤ δ := hs.2.trans hξN.le
  have hδ2 : δ * (M + 1) ≤ R - ‖p‖ := by
    have := min_le_right (1 / 2 : ℝ) ((R - ‖p‖) / (M + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  calc ‖(metricFlow hG hR s (p, metricDir G p ξ)).1‖
      = ‖((metricFlow hG hR s (p, metricDir G p ξ)).1 - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖(metricFlow hG hR s (p, metricDir G p ξ)).1 - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ M * s + ‖p‖ := by gcongr
    _ ≤ R := by nlinarith

lemma contDiff_lowFlow_fst (p : Ed d) (n : ℕ) :
    ContDiff ℝ n (fun ξ : Ed d => (lowFlow hG hR 1 (p, ξ)).1) := by
  have h := hamFlow_contDiff (contDiff_lowHam hG) hR (isCoerciveOn_lowHam hG R) n
  exact contDiff_fst.comp (h.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const))

/-- `exp_p` is `C^n` at the origin, for `|p| < R`. -/
lemma contDiffAt_metricExp_zero {p : Ed d} (hp : ‖p‖ < R) (n : ℕ) :
    ContDiffAt ℝ n (metricExp hG hR p) 0 :=
  (contDiff_lowFlow_fst hG hR p n).contDiffAt.congr_of_eventuallyEq
    (metricExp_eventuallyEq_lowFlow hG hR hp)

/-- **`D exp_p(0) = G(p)`**: the radial derivative of `exp_p` at `0` in the direction `b` is the
initial velocity `G(p) b`. -/
theorem fderiv_metricExp_zero {p : Ed d} (hp : ‖p‖ < R) :
    fderiv ℝ (metricExp hG hR p) 0 = G p := by
  have hf : HasFDerivAt (metricExp hG hR p) (fderiv ℝ (metricExp hG hR p) 0) 0 :=
    ((contDiffAt_metricExp_zero hG hR hp 1).differentiableAt (by norm_num)).hasFDerivAt
  ext1 b
  by_cases hb : b = 0
  · simp [hb]
  set N := metricNorm G p b
  set q : Phase d := (p, metricDir G p b)
  have hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hb]; norm_num
  have h1 : HasDerivAt (fun s : ℝ => metricExp hG hR p (s • b))
      (fderiv ℝ (metricExp hG hR p) 0 b) 0 := by
    have hl : HasDerivAt (fun s : ℝ => s • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    exact hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hv := metricFlow_velocity hG hR hq (t := 0) (by rw [metricFlow_zero]; exact hp.le)
  rw [metricFlow_zero] at hv
  have hg : HasDerivAt (fun s : ℝ => s * N) N 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const N
  have h2 : HasDerivAt (fun s : ℝ => (metricFlow hG hR (s * N) q).1)
      (N • G p (metricDir G p b)) 0 :=
    hv.scomp_of_eq 0 hg (by simp)
  have h2' : HasDerivWithinAt (fun s : ℝ => metricExp hG hR p (s • b))
      (N • G p (metricDir G p b)) (Ici 0) 0 := by
    refine h2.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · rcases (mem_Ici.1 hs).eq_or_lt with h | h
      · subst h; simp [metricExp_zero, metricFlow_zero, q]
      · exact metricExp_smul hG hR p b h
    · simp [metricExp_zero, metricFlow_zero, q]
  have := (uniqueDiffOn_Ici (0 : ℝ) 0 (mem_Ici.2 le_rfl)).eq_deriv _ h1.hasDerivWithinAt h2'
  rw [this, ← map_smul, smul_metricDir hG]

include hG in
lemma injective_cometric (p : Ed d) : Injective (G p) := by
  refine (injective_iff_map_eq_zero (G p)).2 fun u hu => ?_
  by_contra h
  have := hG.pos p u h
  rw [hu, inner_zero_right] at this
  exact lt_irrefl _ this

/-- `G(p)` as a linear isomorphism. -/
noncomputable def cometricEquiv (p : Ed d) : Ed d ≃L[ℝ] Ed d :=
  (LinearEquiv.ofBijective ((G p : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d)
    ⟨injective_cometric hG p, LinearMap.injective_iff_surjective.1 (injective_cometric hG p)⟩
    ).toContinuousLinearEquiv

lemma coe_cometricEquiv (p : Ed d) : (cometricEquiv hG p : Ed d →L[ℝ] Ed d) = G p := by
  ext x; rfl

/-- **`exp_p` is strictly differentiable at `0` with derivative `G(p)`** (for `|p| < R`). -/
theorem hasStrictFDerivAt_metricExp_zero {p : Ed d} (hp : ‖p‖ < R) :
    HasStrictFDerivAt (metricExp hG hR p) (G p) 0 := by
  have hd := contDiffAt_metricExp_zero hG hR hp 1
  have h := hd.hasStrictFDerivAt (hd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  rwa [fderiv_metricExp_zero hG hR hp] at h

end Exp

/-! ## No conjugate points ⇒ the exponential map is a diffeomorphism -/

section ExpDiffeo

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The punctured domain of `exp_p` in `U`: nonzero `ξ` whose geodesic segment stays in `U`. -/
def metricPolarDomain (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  {ξ | ξ ≠ 0 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, metricExp hG hR p (s • ξ) ∈ U}

/-- The full domain of `exp_p` in `U`: the origin and the punctured domain. -/
def metricExpDomain (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  insert 0 (metricPolarDomain hG hR p U)

/-- **No conjugate points on `U`** (hypothesis): `D exp_p(ξ)` is onto on the punctured domain. -/
def MetricNoConjugatePointsOn (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ ξ ∈ metricPolarDomain hG hR p U, Surjective (fderiv ℝ (metricExp hG hR p) ξ)

/-- **Geodesic convexity of `U`** (hypothesis): a geodesic segment from `p ∈ U` lying in
`closure U` with endpoint in `U` lies in `U`. -/
def IsMetricPolarConvexOn (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ ξ : Ed d, ξ ≠ 0 → (∀ s ∈ Ioc (0 : ℝ) 1, metricExp hG hR p (s • ξ) ∈ closure U) →
    metricExp hG hR p ξ ∈ U → ∀ s ∈ Ioc (0 : ℝ) 1, metricExp hG hR p (s • ξ) ∈ U

/-- **Non-trapping on `U`** (hypothesis): every unit-speed geodesic (`H = 1/2`) from a point of
`U` leaves `U` by time `T`. -/
def IsMetricNonTrappingOn (U : Set (Ed d)) (T : ℝ) : Prop :=
  ∀ p ∈ U, ∀ θ : Ed d, metricHam G (p, θ) = 1 / 2 →
    ∃ t ∈ Ioc (0 : ℝ) T, (metricFlow hG hR t (p, θ)).1 ∉ U

/-- **Simple on `U`** (the textbook definition, for a general metric): for every `p ∈ U`,
`exp_p` is a bijection from its punctured domain onto `U \ {p}` with onto derivative. -/
structure IsMetricSimpleOn (U : Set (Ed d)) : Prop where
  isOpen : IsOpen U
  subset_ball : U ⊆ closedBall 0 R
  bijOn : ∀ p ∈ U, BijOn (metricExp hG hR p) (metricPolarDomain hG hR p U) (U \ {p})
  surj : ∀ p ∈ U, ∀ ξ ∈ metricPolarDomain hG hR p U,
    Surjective (fderiv ℝ (metricExp hG hR p) ξ)

include hR in
lemma norm_lt_of_mem_open_subset {U : Set (Ed d)} (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R)
    {p : Ed d} (hp : p ∈ U) : ‖p‖ < R := by
  have h := interior_maximal hUb hUo hp
  rw [interior_closedBall _ hR.ne'] at h
  simpa using h

lemma smul_mem_metricPolarDomain {p : Ed d} {U : Set (Ed d)} {ξ : Ed d}
    (hξ : ξ ∈ metricPolarDomain hG hR p U) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    r • ξ ∈ metricPolarDomain hG hR p U := by
  refine ⟨smul_ne_zero hr.1.ne' hξ.1, fun s hs => ?_⟩
  rw [smul_smul]
  exact hξ.2 _ ⟨mul_pos hs.1 hr.1, by nlinarith [hs.1, hs.2, hr.1, hr.2]⟩

lemma starConvex_metricExpDomain (p : Ed d) (U : Set (Ed d)) :
    StarConvex ℝ 0 (metricExpDomain hG hR p U) := by
  intro v hv a b ha hb hab
  rw [smul_zero, zero_add]
  rcases hb.eq_or_lt with rfl | hb'
  · rw [zero_smul]; exact mem_insert _ _
  rcases hv with rfl | hv
  · rw [smul_zero]; exact mem_insert _ _
  exact mem_insert_of_mem _ (smul_mem_metricPolarDomain hG hR hv ⟨hb', by linarith⟩)

include hG in
lemma continuousAt_metricDir (p : Ed d) {ξ : Ed d} (hξ : ξ ≠ 0) :
    ContinuousAt (metricDir G p) ξ :=
  (contDiffAt_metricDir hG p hξ 0).continuousAt

lemma continuous_metricExp {p : Ed d} (hp : ‖p‖ < R) : Continuous (metricExp hG hR p) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv; exact (contDiffAt_metricExp_zero hG hR hp 0).continuousAt
  · exact (contDiffAt_metricExp hG hR p hv 0).continuousAt

lemma isOpen_metricPolarDomain {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U) :
    IsOpen (metricPolarDomain hG hR p U) := by
  set X := {v : Ed d // v ≠ 0}
  set F : X × ℝ → Ed d := fun z =>
    (metricFlow hG hR (z.2 * metricNorm G p z.1) (p, metricDir G p z.1)).1
  have hdir : Continuous fun x : X => metricDir G p x.1 :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_metricDir hG p x.2).comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => metricNorm G p x.1 :=
    (continuous_metricNorm p).comp continuous_subtype_val
  have hF : Continuous F := by
    have hin : Continuous fun z : X × ℝ =>
        (((p, metricDir G p z.1.1) : Phase d), z.2 * metricNorm G p z.1.1) :=
      (continuous_const.prodMk (hdir.comp continuous_fst)).prodMk
        (continuous_snd.mul (hrad.comp continuous_fst))
    exact (contDiff_metricFlow_fst hG hR 0).continuous.comp hin
  have hA := isOpen_setOf_forall_Icc hF hUo 0 1
  have heq : metricPolarDomain hG hR p U =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, F (x, l) ∈ U} := by
    ext v
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨⟨v, hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [metricExp_smul hG hR p v h] at this
      · simp only [F, ← h, zero_mul, metricFlow_zero]; exact hp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun s hs => ?_⟩
      rw [metricExp_smul hG hR p _ hs.1]
      exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact isOpen_ne.isOpenMap_subtype_val _ hA

/-- A small ball around the origin lies in the domain. -/
lemma ball_subset_metricExpDomain {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ < R) : ∃ r > 0, ball (0 : Ed d) r ⊆ metricExpDomain hG hR p U := by
  have hc := (continuous_metricExp hG hR hpR).continuousAt (x := 0)
  have hU : metricExp hG hR p ⁻¹' U ∈ 𝓝 (0 : Ed d) :=
    hc.preimage_mem_nhds (by rw [metricExp_zero]; exact hUo.mem_nhds hp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · rw [hv0]; exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨hv0, fun s hs => hsub ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
    _ < r := by rw [one_mul]; exact hv

lemma isOpen_metricExpDomain {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ < R) : IsOpen (metricExpDomain hG hR p U) := by
  rw [isOpen_iff_mem_nhds]
  rintro v (rfl | hv)
  · obtain ⟨r, hr, hsub⟩ := ball_subset_metricExpDomain hG hR hUo hp hpR
    exact mem_of_superset (ball_mem_nhds _ hr) hsub
  · exact mem_of_superset ((isOpen_metricPolarDomain hG hR hUo hp).mem_nhds hv)
      (subset_insert _ _)

lemma mapsTo_metricExp_expDomain {U : Set (Ed d)} {p : Ed d} (hp : p ∈ U) :
    MapsTo (metricExp hG hR p) (metricExpDomain hG hR p U) U := by
  rintro v (rfl | hv)
  · rw [metricExp_zero]; exact hp
  · simpa using hv.2 1 ⟨one_pos, le_rfl⟩

/-- Non-trapping bounds the domain: `N(ξ) < T` on the punctured domain. -/
lemma metricNorm_lt_of_nonTrapping {U : Set (Ed d)} {T : ℝ}
    (hNT : IsMetricNonTrappingOn hG hR U T) {p : Ed d} (hp : p ∈ U) {v : Ed d}
    (hv : v ∈ metricPolarDomain hG hR p U) : metricNorm G p v < T := by
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, hout⟩ := hNT p hp (metricDir G p v) (metricHam_metricDir hG hv.1)
  have hN := metricNorm_pos hG (p := p) hv.1
  have hs : t / metricNorm G p v ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hN, (div_le_one hN).2 (ht.2.trans hle)⟩
  have := hv.2 _ hs
  rw [metricExp_smul hG hR p v hs.1, div_mul_cancel₀ _ hN.ne'] at this
  exact hout this

lemma isBounded_metricExpDomain {U : Set (Ed d)} {T : ℝ} (hNT : IsMetricNonTrappingOn hG hR U T)
    {p : Ed d} (hp : p ∈ U) (hpR : ‖p‖ < R) :
    Bornology.IsBounded (metricExpDomain hG hR p U) := by
  obtain ⟨C, hC⟩ := isCoerciveOn_metricHam hG R
  refine ((isBounded_closedBall (x := (0 : Ed d)) (r := T * max C 0)).subset ?_).insert 0
  intro v hv
  have h := metricNorm_lt_of_nonTrapping hG hR hNT hp hv
  have hN := metricNorm_pos hG (p := p) hv.1
  have hdir : ‖metricDir G p v‖ ≤ C :=
    hC (p, metricDir G p v) (by simp only; linarith) (by rw [metricHam_metricDir hG hv.1]; norm_num)
  rw [mem_closedBall, dist_zero_right]
  calc ‖v‖ = ‖metricNorm G p v • metricDir G p v‖ := by rw [smul_metricDir hG]
    _ = metricNorm G p v * ‖metricDir G p v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    _ ≤ metricNorm G p v * max C 0 := by gcongr; exact hdir.trans (le_max_left _ _)
    _ ≤ T * max C 0 := by gcongr

/-- **Properness.** Convexity and non-trapping make `D_p ∩ exp_p⁻¹ K` compact for every compact
`K ⊆ U`. -/
lemma isCompact_metricExpDomain_inter_preimage {U : Set (Ed d)} {T : ℝ}
    (hconv : IsMetricPolarConvexOn hG hR U) (hNT : IsMetricNonTrappingOn hG hR U T) {p : Ed d}
    (hp : p ∈ U) (hpR : ‖p‖ < R) {K : Set (Ed d)} (hKU : K ⊆ U) (hK : IsCompact K) :
    IsCompact (metricExpDomain hG hR p U ∩ metricExp hG hR p ⁻¹' K) := by
  have hc := continuous_metricExp hG hR hpR
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isBounded_metricExpDomain hG hR hNT hp hpR).subset inter_subset_left)
  refine isClosed_of_closure_subset fun v hv => ?_
  obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 hv
  have hfv : metricExp hG hR p v ∈ K :=
    hK.isClosed.mem_of_tendsto ((hc.tendsto v).comp hxv) (Eventually.of_forall fun n => (hx n).2)
  refine ⟨?_, hfv⟩
  by_cases hv0 : v = 0
  · rw [hv0]; exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨hv0, hconv p hp v hv0 (fun s hs => ?_) (hKU hfv)⟩
  have hseg : ∀ n, metricExp hG hR p (s • x n) ∈ U := fun n => by
    rcases (hx n).1 with h0 | hn
    · rw [h0, smul_zero, metricExp_zero]; exact hp
    · exact hn.2 s hs
  exact mem_closure_of_tendsto
    (((hc.tendsto (s • v)).comp ((tendsto_const_nhds.smul hxv) : Tendsto (fun n => s • x n)
      atTop (𝓝 (s • v))))) (Eventually.of_forall hseg)

/-- `exp_p` has an invertible strict derivative at every point of the domain: `G(p)` at `0`,
and by no conjugate points elsewhere. -/
theorem exists_hasStrictFDerivAt_metricExp {U : Set (Ed d)}
    (hconj : MetricNoConjugatePointsOn hG hR U) {p : Ed d} (hp : p ∈ U) (hpR : ‖p‖ < R) :
    ∀ v ∈ metricExpDomain hG hR p U, ∃ f' : Ed d ≃L[ℝ] Ed d,
      HasStrictFDerivAt (metricExp hG hR p) (f' : Ed d →L[ℝ] Ed d) v := by
  rintro v (rfl | hv)
  · refine ⟨cometricEquiv hG p, ?_⟩
    rw [coe_cometricEquiv]; exact hasStrictFDerivAt_metricExp_zero hG hR hpR
  · have hsurj := hconj p hp v hv
    set A := fderiv ℝ (metricExp hG hR p) v
    have hinj : Injective A :=
      LinearMap.injective_iff_surjective.2 (by exact hsurj)
    refine ⟨(LinearEquiv.ofBijective (A : Ed d →ₗ[ℝ] Ed d) ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ?_⟩
    have hd := contDiffAt_metricExp hG hR p hv.1 1
    have h := hd.hasStrictFDerivAt (hd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
    have heq : ((LinearEquiv.ofBijective (A : Ed d →ₗ[ℝ] Ed d)
        ⟨hinj, hsurj⟩).toContinuousLinearEquiv : Ed d →L[ℝ] Ed d) = A := by
      ext x; rfl
    rw [heq]; exact h

/-- **`exp_p` is a bijection from its domain onto `U`** under no conjugate points, convexity,
non-trapping and simple connectivity. -/
theorem bijOn_metricExp_expDomain {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) {p : Ed d} (hp : p ∈ U) :
    BijOn (metricExp hG hR p) (metricExpDomain hG hR p U) U := by
  have hpR := norm_lt_of_mem_open_subset hR hUo hUb hp
  exact bijOn_of_hasStrictFDerivAt_of_proper (isOpen_metricExpDomain hG hR hUo hp hpR)
    ((StarConvex.isPathConnected (starConvex_metricExpDomain hG hR p U)
      (mem_insert _ _)).isConnected.isPreconnected) ⟨0, mem_insert _ _⟩ hUo hUs
    (mapsTo_metricExp_expDomain hG hR hp) (exists_hasStrictFDerivAt_metricExp hG hR hconj hp hpR)
    (fun _ hKU hK => isCompact_metricExpDomain_inter_preimage hG hR hconv hNT hp hpR hKU hK)

/-- **No conjugate points ⇒ simple, general metric (G5b P1).** On an open simply connected
`U ⊆ closedBall 0 R`, no conjugate points, geodesic convexity and non-trapping give
`IsMetricSimpleOn`. -/
theorem isMetricSimpleOn_of_noConjugatePoints {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) : IsMetricSimpleOn hG hR U where
  isOpen := hUo
  subset_ball := hUb
  bijOn p hp := by
    have hB := bijOn_metricExp_expDomain hG hR hUo hUb hUs hconj hconv hNT hp
    have hne : ∀ v ∈ metricPolarDomain hG hR p U, metricExp hG hR p v ≠ p := fun v hv h => by
      have := hB.injOn (mem_insert_of_mem _ hv) (mem_insert _ _)
        (by rw [h, metricExp_zero])
      exact hv.1 this
    refine ⟨fun v hv => ⟨hB.mapsTo (mem_insert_of_mem _ hv), hne v hv⟩,
      hB.injOn.mono (subset_insert _ _), fun y hy => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hB.surjOn hy.1
    rcases hv with rfl | hv
    · exact absurd (metricExp_zero hG hR p) hy.2
    · exact ⟨v, hv, rfl⟩
  surj := hconj

/-- Convex form: on an open convex nonempty `U ⊆ closedBall 0 R`. -/
theorem isMetricSimpleOn_of_noConjugatePoints_of_convex {U : Set (Ed d)} {T : ℝ}
    (hUo : IsOpen U) (hUb : U ⊆ closedBall 0 R) (hUc : Convex ℝ U) (hUne : U.Nonempty)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) : IsMetricSimpleOn hG hR U := by
  have : ContractibleSpace U := hUc.contractibleSpace hUne
  exact isMetricSimpleOn_of_noConjugatePoints hG hR hUo hUb
    (show SimplyConnectedSpace U from inferInstance) hconj hconv hNT

/-- **The inverse is smooth.** Under the hypotheses of `bijOn_metricExp_expDomain`, the inverse
`exp_p⁻¹ : U → D_p` is `C^n` on `U`, so `exp_p : D_p → U` is a `C^n` diffeomorphism. -/
theorem contDiffOn_metricExp_symm {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U)
    (hconj : MetricNoConjugatePointsOn hG hR U) (hconv : IsMetricPolarConvexOn hG hR U)
    (hNT : IsMetricNonTrappingOn hG hR U T) {p : Ed d} (hp : p ∈ U) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ n (invFunOn (metricExp hG hR p) (metricExpDomain hG hR p U)) U := by
  have hpR := norm_lt_of_mem_open_subset hR hUo hUb hp
  have hB := bijOn_metricExp_expDomain hG hR hUo hUb hUs hconj hconv hNT hp
  have hD := isOpen_metricExpDomain hG hR hUo hp hpR
  intro y hy
  set v := invFunOn (metricExp hG hR p) (metricExpDomain hG hR p U) y
  have hv : v ∈ metricExpDomain hG hR p U := hB.surjOn.mapsTo_invFunOn hy
  have hfv : metricExp hG hR p v = y := hB.surjOn.rightInvOn_invFunOn hy
  obtain ⟨f', hf'⟩ := exists_hasStrictFDerivAt_metricExp hG hR hconj hp hpR v hv
  have hcd : ContDiffAt ℝ n (metricExp hG hR p) v := by
    rcases hv with h0 | hv'
    · rw [h0]; exact contDiffAt_metricExp_zero hG hR hpR n
    · exact contDiffAt_metricExp hG hR p hv'.1 n
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf'' := hf'.hasFDerivAt
  have hloc := hcd.to_localInverse hf'' hn0
  set e := hcd.toOpenPartialHomeomorph (metricExp hG hR p) hf'' hn0
  have hsrc0 : v ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hf'' hn0
  rw [hfv] at hloc
  refine (hloc.congr_of_eventuallyEq ?_).contDiffWithinAt
  -- near `y`, the global inverse agrees with the local inverse
  have hsrc : e.source ∩ metricExpDomain hG hR p U ∈ 𝓝 v :=
    inter_mem (e.open_source.mem_nhds hsrc0) (hD.mem_nhds hv)
  have hmap : e '' (e.source ∩ metricExpDomain hG hR p U) ∈ 𝓝 y := by
    rw [← hfv]
    exact e.image_mem_nhds hsrc0 hsrc
  filter_upwards [hmap] with z hz
  obtain ⟨w, ⟨hws, hwD⟩, rfl⟩ := hz
  have hwe : e w = metricExp hG hR p w := rfl
  rw [hwe, hB.injOn.leftInvOn_invFunOn hwD]
  change w = e.symm (e w)
  rw [e.left_inv hws]

end ExpDiffeo

/-! ## Flat witness -/

/-- **Flat witness:** for `G = I`, `exp_p(ξ) = p + ξ` as long as the segment stays in the ball. -/
theorem metricExp_flat {R : ℝ} (hR : 0 < R) {p ξ : Ed d}
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, ‖p + s • ξ‖ ≤ R) :
    metricExp (isCometric_flat d) hR p ξ = p + ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; rw [metricExp_zero, add_zero]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hN : metricNorm (flatCometric d) p ξ = ‖ξ‖ := by
    simp [metricNorm, flatCometric, Real.sqrt_sq hn.le]
  have hdir : metricDir (flatCometric d) p ξ = ‖ξ‖⁻¹ • ξ := by rw [metricDir, hN]
  have hu : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := metricFlow_flat hR hu (x := p) (T := ‖ξ‖) (fun s hs => by
    have := hline (s / ‖ξ‖) ⟨div_nonneg hs.1 hn.le, (div_le_one hn).2 hs.2⟩
    rwa [smul_smul, ← div_eq_mul_inv]) ‖ξ‖ ⟨hn.le, le_rfl⟩
  rw [metricExp, hN, hdir, h, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
