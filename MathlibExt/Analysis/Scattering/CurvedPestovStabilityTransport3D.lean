/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D

/-!
# A transport problem with zero boundary values and a source (AH104, rung 1)

When the ray transform of `f` does not vanish, `X u = −f` has no solution that is zero on all of
`∂Ω × ℝ³`. We correct it with a fixed positive datum `P`. With `U_F = ∫₀ᵀ F(φ_t) dt`,
`J = ∫_{-T}^{T} F(φ_t) dt`, `R = ∫_{-T}^{T} P(φ_t) dt` and a smooth `m` equal to `1/R` wherever
`J ≠ 0`, the function

  `𝒲 = U_F − U_P · m(R) · J`

vanishes on both the incoming and the outgoing boundary, and `X 𝒲 = −F + P m(R) J` over `Ω`. The
source is `J` times a **fixed** smooth function, which is what makes the stability constant
uniform.

## Main results
* `exists_transport_with_source`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open Real Metric Set Filter Topology MeasureTheory
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation
  oneSidedAtBoundary_of_convexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (geoX sphereLift)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum
  contDiff_tensorDatum tensorDatum_sphereLift)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The chord integral `∫_{-T}^{T} F(φ_t p) dt`. -/
def chordIntegral (T : ℝ) (F : P3 → ℝ) (p : P3) : ℝ :=
  flowIntegral hμ hR T F p - flowIntegral hμ hR (-T) F p

lemma chordIntegral_eq (T : ℝ) {F : P3 → ℝ} (hF : Continuous F) (p : P3) :
    chordIntegral hμ hR T F p = ∫ t in (-T)..T, F (conformalGeodesicFlow hμ hR t p) := by
  have hg := continuous_flow_comp hμ hR hF p
  rw [chordIntegral, flowIntegral, flowIntegral, intervalIntegral.integral_symm (-T) 0,
    sub_neg_eq_add, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)

lemma contDiff_chordIntegral (n : ℕ) (T : ℝ) {F : P3 → ℝ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (chordIntegral hμ hR T F) :=
  (contDiff_flowIntegral hμ hR n T hF).sub (contDiff_flowIntegral hμ hR n (-T) hF)

/-- The corrected transport function `U_F − U_P · m(R) · J`. -/
def gluedFn (T : ℝ) (F P : P3 → ℝ) (m : ℝ → ℝ) (p : P3) : ℝ :=
  flowIntegral hμ hR T F p -
    flowIntegral hμ hR T P p * m (chordIntegral hμ hR T P p) * chordIntegral hμ hR T F p

lemma contDiff_gluedFn (n : ℕ) (T : ℝ) {F P : P3 → ℝ} (hF : ContDiff ℝ n F)
    (hP : ContDiff ℝ n P) {m : ℝ → ℝ} (hm : ContDiff ℝ n m) :
    ContDiff ℝ n (gluedFn hμ hR T F P m) :=
  (contDiff_flowIntegral hμ hR n T hF).sub
    (((contDiff_flowIntegral hμ hR n T hP).mul
      (hm.comp (contDiff_chordIntegral hμ hR n T hP))).mul (contDiff_chordIntegral hμ hR n T hF))

/-- Along the flow, `𝒲' = −F + P m(R) J` at points whose trajectory has left the supports at
times `±T`. -/
lemma fderiv_gluedFn (T : ℝ) {F P : P3 → ℝ} (hF : ContDiff ℝ 1 F) (hP : ContDiff ℝ 1 P)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {p : P3}
    (hF1 : F (conformalGeodesicFlow hμ hR T p) = 0)
    (hF2 : F (conformalGeodesicFlow hμ hR (-T) p) = 0)
    (hP1 : P (conformalGeodesicFlow hμ hR T p) = 0)
    (hP2 : P (conformalGeodesicFlow hμ hR (-T) p) = 0) :
    fderiv ℝ (gluedFn hμ hR T F P m) p (cutoffField μ hR p) =
      -F p + P p * m (chordIntegral hμ hR T P p) * chordIntegral hμ hR T F p := by
  have d : ∀ (S : ℝ) {A : P3 → ℝ}, ContDiff ℝ 1 A → DifferentiableAt ℝ (flowIntegral hμ hR S A) p :=
    fun S A hA => (contDiff_flowIntegral hμ hR 1 S (by exact_mod_cast hA)).differentiable
      (by norm_num) p
  have dc : ∀ {A : P3 → ℝ}, ContDiff ℝ 1 A → HasFDerivAt (chordIntegral hμ hR T A)
      (fderiv ℝ (flowIntegral hμ hR T A) p - fderiv ℝ (flowIntegral hμ hR (-T) A) p) p :=
    fun hA => (d T hA).hasFDerivAt.sub (d (-T) hA).hasFDerivAt
  have hmd : HasDerivAt m (deriv m (chordIntegral hμ hR T P p)) (chordIntegral hμ hR T P p) :=
    (hm.differentiable one_ne_zero _).hasDerivAt
  have h := (d T hF).hasFDerivAt.sub (((d T hP).hasFDerivAt.mul
    (hmd.comp_hasFDerivAt p (dc hP))).mul (dc hF))
  have h' : HasFDerivAt (gluedFn hμ hR T F P m) _ p := h
  rw [h'.fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, fderiv_flowIntegral_cutoffField hμ hR _ hF,
    fderiv_flowIntegral_cutoffField hμ hR _ hP, hF1, hF2, hP1, hP2, Function.comp]
  ring

/-- `𝒲 = 0` over `∂Ω`, on both sides: forward the integrals `∫₀ᵀ` are empty, backward
`U_F = J` and `U_P = R`. -/
lemma gluedFn_eq_zero_of_frontier {Ω : Set E3} {T : ℝ} (hT : 0 ≤ T)
    (hOS : OneSidedAtBoundary hμ hR Ω T) {F P : P3 → ℝ} (hF : ∀ p, F p ≠ 0 → p.1 ∈ Ω)
    (hP : ∀ p, P p ≠ 0 → p.1 ∈ Ω) {m : ℝ → ℝ} {p : P3} (hp : p.1 ∈ frontier Ω)
    (hE : conformalEnergy μ p ∈ band)
    (hm : chordIntegral hμ hR T F p ≠ 0 →
      chordIntegral hμ hR T P p * m (chordIntegral hμ hR T P p) = 1) :
    gluedFn hμ hR T F P m p = 0 := by
  have hz : ∀ {A : P3 → ℝ}, (∀ p, A p ≠ 0 → p.1 ∈ Ω) → ∀ t,
      (conformalGeodesicFlow hμ hR t p).1 ∉ Ω → A (conformalGeodesicFlow hμ hR t p) = 0 :=
    fun hA t ht => by by_contra h; exact ht (hA _ h)
  rcases hOS p hp hE with h | h
  · have e : ∀ {A : P3 → ℝ}, (∀ p, A p ≠ 0 → p.1 ∈ Ω) → flowIntegral hμ hR T A p = 0 := by
      intro A hA
      rw [flowIntegral, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le hT] at ht; exact hz hA t (h t ht)]
      simp
    rw [gluedFn, e hF, e hP]; ring
  · have e : ∀ {A : P3 → ℝ}, (∀ p, A p ≠ 0 → p.1 ∈ Ω) →
        chordIntegral hμ hR T A p = flowIntegral hμ hR T A p := by
      intro A hA
      have : flowIntegral hμ hR (-T) A p = 0 := by
        rw [flowIntegral, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_ge (by linarith)] at ht; exact hz hA t (h t ht)]
        simp
      rw [chordIntegral, this, sub_zero]
    by_cases hJ : chordIntegral hμ hR T F p = 0
    · rw [gluedFn, hJ, ← e hF, hJ]; ring
    · rw [gluedFn, ← e hF, ← e hP, hm hJ]; ring

/-- `m_c(r) = 1/r` for `r ≥ c`, smooth on `ℝ`. -/
def cutInv (c r : ℝ) : ℝ := Real.smoothTransition (2 * r / c - 1) / r

lemma mul_cutInv {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : c ≤ r) : r * cutInv c r = 1 := by
  have h : 1 ≤ 2 * r / c - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith
  rw [cutInv, Real.smoothTransition.one_of_one_le h, mul_one_div_cancel (hc.trans_le hr).ne']

lemma contDiff_cutInv {c : ℝ} (hc : 0 < c) {n : ℕ∞} : ContDiff ℝ n (cutInv c) := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  by_cases hr : r = 0
  · subst hr
    have : cutInv c =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < c / 2 by positivity)] with r hr
      have : 2 * r / c - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hc]; have : r < c / 2 := hr; linarith
      rw [cutInv, Real.smoothTransition.zero_of_nonpos this, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp r
      (((contDiffAt_const.mul contDiffAt_id).div_const c).sub contDiffAt_const)).div
        contDiffAt_id hr

/-- Unit-energy trajectories over `closure Ω` that meet `K` within `[-T, T]` have a uniformly
positive chord integral of any `P ≥ 0` that is positive on the unit shell over `K`. -/
lemma exists_chordIntegral_lower_bound {S K : Set E3} (hS : IsCompact S) (hK : IsCompact K)
    {T : ℝ} (hT : 0 < T) {P : P3 → ℝ} (hP : ContDiff ℝ 1 P) (hP0 : ∀ p, 0 ≤ P p)
    (hPK : ∀ p : P3, p.1 ∈ K → conformalEnergy μ p = 1 → 0 < P p) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : P3, p.1 ∈ S → conformalEnergy μ p = 1 →
      (∃ t ∈ Icc (-T) T, (conformalGeodesicFlow hμ hR t p).1 ∈ K) →
        c ≤ chordIntegral hμ hR T P p := by
  have hμc : Continuous μ := hμ.continuous
  have hflow : Continuous fun z : P3 × ℝ => conformalGeodesicFlow hμ hR z.2 z.1 :=
    (conformalGeodesicFlow_contDiff hμ hR 0).continuous
  set Z : Set (P3 × ℝ) := {z | (z.1 ∈ bandOver μ S ∧ z.2 ∈ Icc (-T) T) ∧
    (conformalEnergy μ z.1 = 1 ∧ (conformalGeodesicFlow hμ hR z.2 z.1).1 ∈ K)} with hZ
  have hZc : IsCompact Z :=
    ((isCompact_bandOver hμc hS).prod isCompact_Icc).inter_right
      ((isClosed_eq ((continuous_conformalEnergy' hμc).comp continuous_fst) continuous_const).inter
        (hK.isClosed.preimage (continuous_fst.comp hflow)))
  have hcont : Continuous (chordIntegral hμ hR T P) :=
    (contDiff_chordIntegral hμ hR 1 T (by exact_mod_cast hP)).continuous
  have hpos : ∀ z ∈ Z, 0 < chordIntegral hμ hR T P z.1 := by
    rintro ⟨p, t⟩ ⟨⟨-, ht⟩, hE, htK⟩
    rw [chordIntegral_eq hμ hR T hP.continuous]
    refine intervalIntegral.integral_pos (by linarith)
      (continuous_flow_comp hμ hR hP.continuous p).continuousOn (fun s _ => hP0 _)
      ⟨t, ht, hPK _ htK ?_⟩
    rw [conformalGeodesicFlow_energy]; exact hE
  have hmem : ∀ p : P3, p.1 ∈ S → conformalEnergy μ p = 1 → ∀ t ∈ Icc (-T) T,
      (conformalGeodesicFlow hμ hR t p).1 ∈ K → (p, t) ∈ Z := fun p hp hE t ht htK =>
    ⟨⟨⟨hp, by rw [hE]; norm_num [band]⟩, ht⟩, hE, htK⟩
  rcases Z.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun p hp hE ⟨t, ht, htK⟩ => ?_⟩
    have := hmem p hp hE t ht htK
    rw [h0] at this; exact this.elim
  · obtain ⟨z0, hz0, hmin⟩ := hZc.exists_isMinOn hne (hcont.comp continuous_fst).continuousOn
    exact ⟨_, hpos z0 hz0, fun p hp hE ⟨t, ht, htK⟩ => hmin (hmem p hp hE t ht htK)⟩

/-- The geodesic ray transform of a symmetric 2-tensor along the unit-speed geodesic through `x`
in the direction of `ξ` (homogeneous of degree `0` in `ξ`):
`(I f)(x, ξ) = ∫_ℝ f_{γ(t)}(γ̇(t), γ̇(t)) dt`, `γ(0) = x`, `γ̇(0) = e^{-μ(x)} ξ/|ξ|`. -/
def rayTensor (f : Fin 3 → Fin 3 → E3 → ℝ) (x ξ : E3) : ℝ :=
  ∫ t, ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t (sphereLift μ (x, ‖ξ‖⁻¹ • ξ))).1 *
    (conformalGeodesicFlow hμ hR t (sphereLift μ (x, ‖ξ‖⁻¹ • ξ))).2 i *
    (conformalGeodesicFlow hμ hR t (sphereLift μ (x, ‖ξ‖⁻¹ • ξ))).2 j

/-- **Transport problem with a source, uniformly in the tensor.** There are a fixed `C³` function
`k`, zero off `Ω`, and for each `C³` tensor `f` supported in `K` two `C³` functions `g`, `j` with
`g = 0` over `∂Ω`, `j = I f` over `Ω`, and `X g = −e^{-2μ} f(ξ, ξ) + k j` on the unit sphere
bundle over `Ω`. -/
theorem exists_transport_with_source {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω))
    {K : Set E3} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ k : P3 → ℝ, ContDiff ℝ 3 k ∧ (∀ q : P3, q.1 ∉ Ω → k q = 0) ∧
      ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
        (∀ i j x, f i j x ≠ 0 → x ∈ K) →
        ∃ g j : P3 → ℝ, ContDiff ℝ 3 g ∧ ContDiff ℝ 3 j ∧
          (∀ q : P3, R + 1 < ‖q.1‖ → g q = 0) ∧
          (∀ x ∈ frontier Ω, ∀ s : E3, ‖s‖ = 1 → g (x, s) = 0) ∧
          (∀ x ∈ Ω, ∀ ξ : E3, ξ ≠ 0 → j (x, ‖ξ‖⁻¹ • ξ) = rayTensor hμ hR f x ξ) ∧
          ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → geoX μ g (x, s) =
            -(Real.exp (-μ x) ^ 2 * ∑ i, ∑ l, f i l x * s i * s l) + k (x, s) * j (x, s) := by
  have hμ3 : ContDiff ℝ (3 : ℕ) μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by simp)
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  have hclR : closure Ω ⊆ closedBall 0 R := closure_minimal hΩR isClosed_closedBall
  obtain ⟨T, hT0, hU⟩ := exists_uniformExit_of_strictlyConvexOver hμ hR hh hΩ hΩb hsc
  have hTpos : 0 < T + 1 := by linarith
  have hOS := oneSidedAtBoundary_of_convexFoliation hμ hR hh hfol hΩ (T + 1)
  -- energy cut-off
  let φb : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set φ : ℝ → ℝ := fun t => φb t with hφ
  have hφC : ContDiff ℝ (3 : ℕ) φ := φb.contDiff
  have hφ1 : φ 1 = 1 := φb.one_of_mem_closedBall (by simp [φb])
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => φb.nonneg
  have hφE : ∀ t, φ t ≠ 0 → t ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    intro t ht
    have : t ∈ Function.support φb := ht
    rw [φb.support_eq, Real.ball_eq_Ioo] at this
    simp only [φb, mem_Ioo] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- the positive datum
  obtain ⟨ρ, hρs, hρC, hρr⟩ := hΩo.exists_contDiff_support_eq (n := 3)
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => (hρr (mem_range_self x)).1
  set fP : Fin 3 → Fin 3 → E3 → ℝ := fun i j x => if i = j then ρ x else 0 with hfP
  set P := tensorDatum μ φ fP with hPdef
  have hPC : ContDiff ℝ (3 : ℕ) P := contDiff_tensorDatum hμ hφC fun i j => by
    simp only [hfP]; split_ifs
    · exact_mod_cast hρC
    · exact contDiff_const
  have hPval : ∀ p : P3, P p = φ (conformalEnergy μ p) * (ρ p.1 * ‖p.2‖ ^ 2) := fun p => by
    simp only [hPdef, tensorDatum, hfP, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    simp; ring_nf; simp
  have hPs : ∀ p, P p ≠ 0 → conformalEnergy μ p ∈ band ∧ p.1 ∈ Ω := fun p hp =>
    tensorDatum_support le_rfl le_rfl hφE (fun i j x hx => by
      have : ρ x ≠ 0 := by
        simp only [hfP] at hx; split_ifs at hx
        · exact hx
        · exact absurd rfl hx
      rw [← hρs]; exact this) p hp
  have hP0 : ∀ p, 0 ≤ P p := fun p => by
    rw [hPval]; exact mul_nonneg (hφ0 _) (mul_nonneg (hρ0 _) (sq_nonneg _))
  have hPK : ∀ p : P3, p.1 ∈ K → conformalEnergy μ p = 1 → 0 < P p := by
    intro p hp hE
    have h1 : 0 < ρ p.1 := lt_of_le_of_ne (hρ0 _) (Ne.symm (by
      have := hKΩ hp; rw [← hρs] at this; exact this))
    have h2 : ‖p.2‖ ^ 2 ≠ 0 := by
      intro h0; simp only [conformalEnergy, h0, mul_zero] at hE; exact zero_ne_one hE
    rw [hPval, hE, hφ1]
    have : 0 < ‖p.2‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h2)
    positivity
  obtain ⟨c, hc, hlow⟩ := exists_chordIntegral_lower_bound hμ hR (S := closure Ω)
    (hΩb.isCompact_closure) hK hTpos (hPC.of_le (by norm_num)) hP0 hPK
  have hLC : ContDiff ℝ (3 : ℕ) (sphereLift μ) := by
    have := contDiff_sphereLift (n := 3) (by exact_mod_cast hμ3)
    exact_mod_cast this
  have hmC : ContDiff ℝ (3 : ℕ) (cutInv c) := by
    have := contDiff_cutInv hc (n := 3)
    exact_mod_cast this
  have hexit : ∀ {A : P3 → ℝ}, (∀ p, A p ≠ 0 → conformalEnergy μ p ∈ band ∧ p.1 ∈ Ω) →
      ∀ p : P3, p.1 ∈ closure Ω → ∀ t, T ≤ |t| → A (conformalGeodesicFlow hμ hR t p) = 0 :=
    fun hA p hp t ht => eq_zero_of_le_abs hμ hR hh hfol hΩ hU (fun q hq => (hA q hq).1)
      (fun q hq => (hA q hq).2) hp ht
  have hT1 : T ≤ |T + 1| := by rw [abs_of_pos hTpos]; linarith
  have hT2 : T ≤ |-(T + 1)| := by rw [abs_neg]; exact hT1
  have hunit : ∀ (x s : E3), ‖s‖ = 1 →
      conformalEnergy μ (sphereLift μ (x, s)) = 1 := fun x s hs => by
    rw [conformalEnergy_sphereLift]; simp [hs]
  refine ⟨fun q => P (sphereLift μ q) * cutInv c (chordIntegral hμ hR (T + 1) P (sphereLift μ q)),
    ?_, ?_, ?_⟩
  · have := (hPC.comp hLC).mul
      (hmC.comp ((contDiff_chordIntegral hμ hR 3 (T + 1) hPC).comp hLC))
    exact_mod_cast this
  · intro q hq
    have : P (sphereLift μ q) = 0 := by by_contra h0; exact hq (hPs _ h0).2
    simp [this]
  intro f hf hfK
  set F := tensorDatum μ φ f with hFdef
  have hFC : ContDiff ℝ (3 : ℕ) F := contDiff_tensorDatum hμ hφC fun i j => by
    exact_mod_cast hf i j
  have hFs : ∀ p, F p ≠ 0 → conformalEnergy μ p ∈ band ∧ p.1 ∈ Ω := fun p hp =>
    tensorDatum_support le_rfl le_rfl hφE (fun i j x hx => hKΩ (hfK i j x hx)) p hp
  have hFK : ∀ p, F p ≠ 0 → p.1 ∈ K := fun p hp =>
    (tensorDatum_support le_rfl le_rfl hφE hfK p hp).2
  set W := gluedFn hμ hR (T + 1) F P (cutInv c) with hWdef
  have hWC : ContDiff ℝ (3 : ℕ) W := contDiff_gluedFn hμ hR 3 (T + 1) hFC hPC hmC
  refine ⟨fun q => spaceBump hR q.1 * W (sphereLift μ q),
    fun q => chordIntegral hμ hR (T + 1) F (sphereLift μ q), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (((spaceBump (d := 3) hR).contDiff (n := (3 : ℕ))).comp contDiff_fst).mul
      (hWC.comp hLC)
    exact_mod_cast this
  · have := (contDiff_chordIntegral hμ hR 3 (T + 1) hFC).comp hLC
    exact_mod_cast this
  · intro q hq
    have : spaceBump hR q.1 = 0 := (spaceBump hR).zero_of_le_dist (by
      simpa [spaceBump] using hq.le)
    simp [this]
  · intro x hx s hs
    have hE := hunit x s hs
    have : W (sphereLift μ (x, s)) = 0 := by
      refine gluedFn_eq_zero_of_frontier hμ hR hTpos.le hOS (fun p hp => (hFs p hp).2)
        (fun p hp => (hPs p hp).2) (p := sphereLift μ (x, s)) hx (by rw [hE]; norm_num [band])
        fun hJ => ?_
      refine mul_cutInv hc (hlow _ (frontier_subset_closure hx) hE ?_)
      by_contra hno
      push Not at hno
      refine hJ ?_
      rw [chordIntegral_eq hμ hR _ hFC.continuous,
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
          rw [uIcc_of_le (by linarith)] at ht
          by_contra h0; exact hno t ht (hFK _ h0)]
      simp
    simp [this]
  · intro x hx ξ hξ
    have hs : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
    have hE := hunit x _ hs
    simp only [rayTensor]
    set p := sphereLift μ (x, ‖ξ‖⁻¹ • ξ) with hp
    have e1 : ∀ t, F (conformalGeodesicFlow hμ hR t p) =
        ∑ i, ∑ j, f i j (conformalGeodesicFlow hμ hR t p).1 *
          (conformalGeodesicFlow hμ hR t p).2 i * (conformalGeodesicFlow hμ hR t p).2 j := by
      intro t
      rw [hFdef, tensorDatum, conformalGeodesicFlow_energy, hE, hφ1, one_mul]
    simp only [← e1]
    rw [chordIntegral_eq hμ hR _ hFC.continuous, intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    refine hexit hFs p (subset_closure hx) t ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  · intro x hx s hs
    have hE := hunit x s hs
    have hloc : (fun q : P3 => spaceBump hR q.1 * W (sphereLift μ q)) =ᶠ[𝓝 (x, s)]
        fun q => W (sphereLift μ q) := by
      filter_upwards [(hΩo.preimage continuous_fst).mem_nhds (show (x, s).1 ∈ Ω from hx)]
        with q' hq'
      have : spaceBump hR q'.1 = 1 :=
        (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using hΩR hq')
      simp [this]
    have hcl : (sphereLift μ (x, s)).1 ∈ closure Ω := subset_closure hx
    rw [geoX_congr hloc, geoX_comp_sphereLift_eq_cutoffField hR hμ1
      (hWC.differentiable (by norm_num)) (by simpa using hΩR hx)
      (by simp only [hs]; norm_num [band]),
      fderiv_gluedFn hμ hR (T + 1) (hFC.of_le (by norm_num)) (hPC.of_le (by norm_num))
        (hmC.of_le (by norm_num)) (hexit hFs _ hcl _ hT1) (hexit hFs _ hcl _ hT2)
        (hexit hPs _ hcl _ hT1) (hexit hPs _ hcl _ hT2)]
    congr 2
    rw [hFdef, tensorDatum_sphereLift]
    simp only [hs, one_pow, hφ1, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
