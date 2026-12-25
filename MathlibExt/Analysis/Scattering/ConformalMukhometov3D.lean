/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalExitTime3D
public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-!
# Mukhometov–Croke Conformal Boundary Rigidity on the 3D Cube (AH66M, rung R5)

Two conformal metrics `g₁ = e^{2μ₁} I` and `g₂ = e^{2μ₂} I` on the cube `Q_L = (-L/2, L/2)³`
with the same boundary distance function, both simple, are equal: `μ₁ = μ₂` on the closed cube.
This is Mukhometov's theorem (1977/1981) in the conformal class, by Croke's argument.

## The argument
For an inflow point `q` of `g₁` (on the boundary, pointing in, unit speed up to the energy band)
with chord length `τ(q)`, the `g₁`-geodesic chord is minimizing (simplicity), so
`√E τ = d₁(x(0), x(τ)) = d₂(x(0), x(τ)) ≤ len_{g₂}(chord) = √E ∫₀^τ e^{μ₂ - μ₁}(x(t)) dt`.
Integrating over the inflow boundary and applying Santaló's formula to the test functions `1`
and `e^{μ₂ - μ₁}` gives `∫ a³ ≤ ∫ b a²` with `a = e^{μ₁}`, `b = e^{μ₂}`; symmetrically
`∫ b³ ≤ ∫ a b²`. Adding, `∫ (a + b)(a - b)² ≤ 0`, so `a = b`. No Hölder equality case is needed.

## Main results
* `santalo_le_of_pointwise` (abstract Croke step): a Santaló identity for `1` and `f` and the
  pointwise chord inequality `τ ≤ ∫₀^τ f` give `Vol ≤ ∫ f dVol`.
* `eqOn_closure_of_cross_ineqs` (equality step): `∫ a³ ≤ ∫ b a²` and `∫ b³ ≤ ∫ a b²` on a
  bounded open set force `a = b` on its closure, for continuous positive `a`, `b`.
* `riemSpeed_expConformalMetric`, `riemCurveLen_geodesicChord`: the `g₂`-length of a
  `g₁`-geodesic chord is `√E ∫₀^τ e^{μ₂ - μ₁}`, computed from the flow of AH66G.
* `chord_le_of_equal_distances` (geometric step): the pointwise chord inequality, from minimizing
  chords and equal boundary distances.
* `mukhometov_conformal_rigidity_3D`: the capstone, and `mukhometov_conformal_flat_3D`, the flat
  form (`e^{2μ} I` with Euclidean boundary distances is Euclidean on the closed cube).

## Named hypotheses (what is NOT proved here)
* `SantaloFormula`: Santaló's formula for the geodesic flow, integrated against continuous
  nonnegative spatial test functions. This is rung R4c (AH66S), in progress; its exact statement
  is agreed with that rung, and it will be discharged when that proof lands.
* `IsInflowChord`, required `m`-a.e.: the support facts of the inflow measure (start on the
  boundary, energy in the band where the cut-off flow is the geodesic flow, inside the open cube
  strictly between, exit on the boundary at `τ`).
* `ChordsMinimize`: every inflow chord is length minimizing among `C¹` curves in the closed cube.
  For a simple metric (strictly convex boundary, no conjugate points) this is a theorem of
  Riemannian geometry that is not formalized here.

## Scope
Conformal class only. Michel's conjecture for general simple metrics in dimension 3 is open.
Known mathematics (Mukhometov; Croke 1991); the formalization and the polynomial equality step
are new here.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-! ## Section 1: the abstract Croke step -/

section Abstract

variable {ι X : Type*} [MeasurableSpace ι]

/-- **Abstract Croke step.** If a Santaló-type identity holds for the test functions `1` and `f`
(with the same nonzero finite constant `c`), and every chord satisfies `τ ≤ ∫₀^τ f`, then the
volume `A` is at most the `f`-weighted volume `B`. -/
theorem santalo_le_of_pointwise {m : Measure ι} {τ : ι → ℝ} {γ : ι → ℝ → X} {c A B : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {f : X → ℝ}
    (hone : ∫⁻ b, (∫⁻ _t in Ioo 0 (τ b), ENNReal.ofReal 1) ∂m = c * A)
    (hf : ∫⁻ b, (∫⁻ t in Ioo 0 (τ b), ENNReal.ofReal (f (γ b t))) ∂m = c * B)
    (hpt : ∀ᵐ b ∂m, ENNReal.ofReal (τ b) ≤ ∫⁻ t in Ioo 0 (τ b), ENNReal.ofReal (f (γ b t))) :
    A ≤ B := by
  have key : c * A ≤ c * B := by
    rw [← hone, ← hf]
    refine lintegral_mono_ae (hpt.mono fun b hb => ?_)
    simpa [Real.volume_Ioo] using hb
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 key

end Abstract

/-! ## Section 2: the equality step -/

section Equality

variable {d : ℕ}

lemma integrableOn_of_continuous {K : Set (Ed d)} (hKc : IsCompact (closure K)) {g : Ed d → ℝ}
    (hg : Continuous g) : IntegrableOn g K :=
  (hg.continuousOn.integrableOn_compact hKc).mono_set subset_closure

lemma real_le_of_lintegral_le {K : Set (Ed d)} (hKc : IsCompact (closure K)) {g h : Ed d → ℝ}
    (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hle : ∫⁻ x in K, ENNReal.ofReal (g x) ≤ ∫⁻ x in K, ENNReal.ofReal (h x)) :
    ∫ x in K, g x ≤ ∫ x in K, h x := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous hKc hg)
      (Eventually.of_forall hg0),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous hKc hh)
      (Eventually.of_forall hh0)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae (Eventually.of_forall
    fun x => hh0 x))).1 hle

/-- The pointwise identity behind the equality step. -/
lemma cross_identity (a b : ℝ) :
    (a + b) * (a - b) ^ 2 = a ^ 3 - b * a ^ 2 + (b ^ 3 - a * b ^ 2) := by ring

/-- **Equality step.** For continuous positive `a`, `b` on a bounded open set `K`,
`∫_K a³ ≤ ∫_K b a²` and `∫_K b³ ≤ ∫_K a b²` force `a = b` on `closure K`. -/
theorem eqOn_closure_of_cross_ineqs {K : Set (Ed d)} (hK : IsOpen K)
    (hKc : IsCompact (closure K)) {a b : Ed d → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ x, 0 < a x) (hb0 : ∀ x, 0 < b x)
    (h1 : ∫⁻ x in K, ENNReal.ofReal (a x ^ 3) ≤ ∫⁻ x in K, ENNReal.ofReal (b x * a x ^ 2))
    (h2 : ∫⁻ x in K, ENNReal.ofReal (b x ^ 3) ≤ ∫⁻ x in K, ENNReal.ofReal (a x * b x ^ 2)) :
    EqOn a b (closure K) := by
  have hI : ∀ {g : Ed d → ℝ}, Continuous g → IntegrableOn g K := fun hg =>
    integrableOn_of_continuous hKc hg
  have c1 : Continuous fun x => a x ^ 3 := by fun_prop
  have c2 : Continuous fun x => b x * a x ^ 2 := by fun_prop
  have c3 : Continuous fun x => b x ^ 3 := by fun_prop
  have c4 : Continuous fun x => a x * b x ^ 2 := by fun_prop
  have r1 := real_le_of_lintegral_le hKc c1 c2
    (fun x => (pow_pos (ha0 x) 3).le) (fun x => (mul_pos (hb0 x) (pow_pos (ha0 x) 2)).le) h1
  have r2 := real_le_of_lintegral_le hKc c3 c4
    (fun x => (pow_pos (hb0 x) 3).le) (fun x => (mul_pos (ha0 x) (pow_pos (hb0 x) 2)).le) h2
  set F : Ed d → ℝ := fun x => (a x + b x) * (a x - b x) ^ 2 with hF
  have hFc : Continuous F := (ha.add hb).mul ((ha.sub hb).pow 2)
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    mul_nonneg (add_pos (ha0 x) (hb0 x)).le (sq_nonneg _)
  have hsplit : ∫ x in K, F x = (∫ x in K, a x ^ 3) - (∫ x in K, b x * a x ^ 2) +
      ((∫ x in K, b x ^ 3) - ∫ x in K, a x * b x ^ 2) := by
    have i5 : IntegrableOn (fun x => a x ^ 3 - b x * a x ^ 2) K := hI (by fun_prop)
    have i6 : IntegrableOn (fun x => b x ^ 3 - a x * b x ^ 2) K := hI (by fun_prop)
    rw [← integral_sub (hI c1) (hI c2), ← integral_sub (hI c3) (hI c4), ← integral_add i5 i6]
    exact integral_congr_ae (Eventually.of_forall fun x => cross_identity (a x) (b x))
  have hint0 : ∫ x in K, F x = 0 :=
    le_antisymm (by rw [hsplit]; linarith) (setIntegral_nonneg_of_ae
      (Eventually.of_forall hF0))
  have hae : F =ᵐ[volume.restrict K] 0 :=
    (integral_eq_zero_iff_of_nonneg hF0 (hI hFc)).1 hint0
  have heq : EqOn F 0 K :=
    Measure.eqOn_open_of_ae_eq hae hK hFc.continuousOn continuous_const.continuousOn
  have heq' : EqOn F 0 (closure K) := heq.closure hFc continuous_const
  intro x hx
  have h0 : (a x + b x) * (a x - b x) ^ 2 = 0 := heq' hx
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (add_pos (ha0 x) (hb0 x)).ne'
  · exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)

end Equality

/-! ## Section 3: lengths of geodesic chords -/

section Lengths

variable {d : ℕ}

/-- The conformal metric `g = e^{2μ} I` as a matrix field. -/
noncomputable def expConformalMetric (μ : Ed d → ℝ) : AnisoMatR d :=
  fun x => Real.exp (2 * μ x) • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma dotProduct_self_ofLp (v : Ed d) : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- The `g`-speed of `v` at `x` is `e^{μ(x)} ‖v‖`. -/
theorem riemSpeed_expConformalMetric (μ : Ed d → ℝ) (x v : Ed d) :
    riemSpeed (expConformalMetric μ) x v = Real.exp (μ x) * ‖v‖ := by
  unfold riemSpeed expConformalMetric
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_ofLp,
    smul_eq_mul, show Real.exp (2 * μ x) = Real.exp (μ x) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]

lemma riemCurveLen_nonneg (g : AnisoMatR d) (γ : ℝ → Ed d) :
    0 ≤ riemCurveLen g γ 0 1 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- The Riemannian distance is at most the length of any admissible curve. -/
theorem riemDist_le_riemCurveLen {Ω : Set (Ed d)} {g : AnisoMatR d} {p q : Ed d}
    {γ : ℝ → Ed d} (hγ : AdmissibleCurve Ω p q γ) :
    riemDist Ω g p q ≤ riemCurveLen g γ 0 1 :=
  csInf_le ⟨0, by rintro _ ⟨γ', -, rfl⟩; exact riemCurveLen_nonneg g γ'⟩ ⟨γ, hγ, rfl⟩

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- The chord `s ↦ x(τ s)`, `s ∈ [0, 1]`, of the trajectory of `q` up to time `τ`. -/
noncomputable def geodesicChord (τ : ℝ) (q : Phase d) : ℝ → Ed d :=
  fun s => (conformalGeodesicFlow hμ hR (τ * s) q).1

lemma contDiff_geodesicChord (τ : ℝ) (q : Phase d) :
    ContDiff ℝ 1 (geodesicChord hμ hR τ q) := by
  have h := (conformalGeodesicFlow_contDiff hμ hR 1).comp
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id) :
      ContDiff ℝ 1 fun s : ℝ => (q, τ * s))
  exact contDiff_fst.comp h

/-- In the energy band and inside `closedBall 0 R`, the position moves with the velocity. -/
lemma hasDerivAt_flow_fst_of_band {q : Phase d}
    (hE : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4)) {t : ℝ}
    (ht : ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => (conformalGeodesicFlow hμ hR s q).1)
      (conformalGeodesicFlow hμ hR t q).2 t := by
  have hd := conformalGeodesicFlow_hasDerivAt hμ hR q t
  have hχ : spaceBump hR (conformalGeodesicFlow hμ hR t q).1 = 1 :=
    (spaceBump hR).one_of_mem_closedBall (by simpa [spaceBump] using ht)
  have hψ : energyBump (conformalEnergy μ (conformalGeodesicFlow hμ hR t q)) = 1 := by
    rw [conformalGeodesicFlow_energy]
    refine energyBump.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    simp only [energyBump]
    constructor <;> linarith [hE.1, hE.2]
  rw [cutoffField, hχ, hψ, one_mul, one_smul] at hd
  exact (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t hd

/-- Speed on the energy shell: `‖v(t)‖ = √E e^{-μ(x(t))}`. -/
lemma norm_flow_snd (q : Phase d) (t : ℝ) :
    ‖(conformalGeodesicFlow hμ hR t q).2‖ =
      Real.sqrt (conformalEnergy μ q) * Real.exp (-μ (conformalGeodesicFlow hμ hR t q).1) := by
  have hE := conformalGeodesicFlow_energy hμ hR q t
  set y := conformalGeodesicFlow hμ hR t q
  rw [← hE, conformalEnergy, show Real.exp (2 * μ y.1) = Real.exp (μ y.1) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), mul_right_comm,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Length of a geodesic chord.** If the trajectory of `q` (energy in the band) stays in
`closedBall 0 R` on `[0, τ]`, the `e^{2ν} I`-length of its chord is
`√E ∫₀^τ e^{ν - μ}(x(t)) dt`. -/
theorem riemCurveLen_geodesicChord (ν : Ed d → ℝ) {q : Phase d}
    (hE : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hball : ∀ t ∈ Icc 0 τ, ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R) :
    riemCurveLen (expConformalMetric ν) (geodesicChord hμ hR τ q) 0 1 =
      ∫ t in 0..τ, Real.sqrt (conformalEnergy μ q) *
        Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
          μ (conformalGeodesicFlow hμ hR t q).1) := by
  set h : ℝ → ℝ := fun t => Real.sqrt (conformalEnergy μ q) *
    Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
      μ (conformalGeodesicFlow hμ hR t q).1) with hh
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1,
      riemSpeed (expConformalMetric ν) (geodesicChord hμ hR τ q s)
        (deriv (geodesicChord hμ hR τ q) s) = τ * h (τ * s) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hts : τ * s ∈ Icc 0 τ :=
      ⟨mul_nonneg hτ hs.1, by nlinarith [hs.2]⟩
    have hlin : HasDerivAt (fun s : ℝ => τ * s) τ s := by
      simpa using (hasDerivAt_id' s).const_mul τ
    have hd := (hasDerivAt_flow_fst_of_band hμ hR hE (hball _ hts)).scomp s hlin
    rw [show geodesicChord hμ hR τ q = (fun u => (conformalGeodesicFlow hμ hR u q).1) ∘
      (fun s => τ * s) from rfl, hd.deriv, riemSpeed_expConformalMetric, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hτ, norm_flow_snd]
    simp only [hh, Function.comp_apply, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
    ring
  rw [riemCurveLen, intervalIntegral.integral_congr hpt]
  rcases hτ.lt_or_eq with hτ' | rfl
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left h hτ'.ne',
      mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτ'.ne', one_mul]
  · simp

end Lengths

/-! ## Section 4: inflow chords and the named hypotheses -/

section Hypotheses

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Inflow chord** (support condition of the inflow measure): `q` starts on the boundary of the
cube, its energy lies in the band where the cut-off flow is the geodesic flow, the trajectory is
inside the open cube for `0 < t < τ`, and it is back on the boundary at `t = τ`. -/
structure IsInflowChord (L τ : ℝ) (q : Phase d) : Prop where
  start : q.1 ∈ frontier (openCube d L)
  energy : conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4)
  nonneg : 0 ≤ τ
  inside : ∀ t ∈ Ioo 0 τ, (conformalGeodesicFlow hμ hR t q).1 ∈ openCube d L
  exit : (conformalGeodesicFlow hμ hR τ q).1 ∈ frontier (openCube d L)

/-- **Santaló's formula** (named hypothesis; rung R4c, AH66S), integrated against continuous
nonnegative spatial test functions, for an inflow measure `m` with chord lengths `τ` and constant
`c`. The volume density of `e^{2μ} I` is `e^{dμ}`. -/
def SantaloFormula (L : ℝ) (τ : Phase d → ℝ) (m : Measure (Phase d)) (c : ℝ≥0∞) : Prop :=
  ∀ f : Ed d → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    ∫⁻ q, (∫⁻ t in Ioo 0 (τ q), ENNReal.ofReal (f (conformalGeodesicFlow hμ hR t q).1)) ∂m =
      c * ∫⁻ x in openCube d L, ENNReal.ofReal (f x * Real.exp (d * μ x))

/-- **Minimizing chords** (named hypothesis; simplicity): every inflow chord is no longer, for
`e^{2μ} I`, than the distance in the closed cube between its endpoints. -/
def ChordsMinimize (L : ℝ) : Prop :=
  ∀ τ : ℝ, ∀ q : Phase d, IsInflowChord hμ hR L τ q →
    riemCurveLen (expConformalMetric μ) (geodesicChord hμ hR τ q) 0 1 ≤
      riemDist (closure (openCube d L)) (expConformalMetric μ) q.1
        (conformalGeodesicFlow hμ hR τ q).1

variable {L τ : ℝ} {q : Phase d}

lemma IsInflowChord.mem_closure (hq : IsInflowChord hμ hR L τ q) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (conformalGeodesicFlow hμ hR t q).1 ∈ closure (openCube d L) := by
  rcases ht.1.lt_or_eq with h0 | rfl
  · rcases ht.2.lt_or_eq with h1 | rfl
    · exact subset_closure (hq.inside t ⟨h0, h1⟩)
    · exact frontier_subset_closure hq.exit
  · rw [conformalGeodesicFlow_zero]
    exact frontier_subset_closure hq.start

lemma IsInflowChord.admissible (hq : IsInflowChord hμ hR L τ q) :
    AdmissibleCurve (closure (openCube d L)) q.1 (conformalGeodesicFlow hμ hR τ q).1
      (geodesicChord hμ hR τ q) := by
  refine ⟨by simp [geodesicChord, conformalGeodesicFlow_zero], by simp [geodesicChord],
    fun s hs => hq.mem_closure hμ hR ⟨mul_nonneg hq.nonneg hs.1, ?_⟩,
    contDiff_geodesicChord hμ hR τ q⟩
  nlinarith [hs.2, hq.nonneg]

end Hypotheses

/-! ## Section 5: the geometric step -/

section Geometric

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Pointwise chord inequality.** For a minimizing inflow chord of `g₁ = e^{2μ} I` and a second
conformal metric `g₂ = e^{2ν} I` with the same boundary distances, `τ ≤ ∫₀^τ e^{ν - μ}(x(t)) dt`. -/
theorem chord_le_of_equal_distances (hd : 0 < d) {L : ℝ} (hLR : Real.sqrt d * (L / 2) ≤ R)
    (hmin : ChordsMinimize hμ hR L) (ν : Ed d → ℝ) (hν : Continuous ν)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) (expConformalMetric μ) p p' ≤
        riemDist (closure (openCube d L)) (expConformalMetric ν) p p')
    {τ : ℝ} {q : Phase d} (hq : IsInflowChord hμ hR L τ q) :
    ENNReal.ofReal τ ≤ ∫⁻ t in Ioo 0 τ,
      ENNReal.ofReal (Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
        μ (conformalGeodesicFlow hμ hR t q).1)) := by
  have hball : ∀ t ∈ Icc 0 τ, ‖(conformalGeodesicFlow hμ hR t q).1‖ ≤ R := fun t ht =>
    (norm_le_of_mem_closure_openCube hd (hq.mem_closure hμ hR ht)).trans hLR
  set E := conformalEnergy μ q
  have hE0 : 0 < Real.sqrt E := Real.sqrt_pos.2 (by linarith [hq.energy.1])
  have hcont : Continuous fun t => Real.exp (ν (conformalGeodesicFlow hμ hR t q).1 -
      μ (conformalGeodesicFlow hμ hR t q).1) :=
    Real.continuous_exp.comp ((hν.comp (continuous_flow_fst hμ hR q)).sub
      ((hμ.continuous).comp (continuous_flow_fst hμ hR q)))
  have h1 := riemCurveLen_geodesicChord hμ hR μ hq.energy hq.nonneg hball
  simp only [sub_self, Real.exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at h1
  have h2 := riemCurveLen_geodesicChord hμ hR ν hq.energy hq.nonneg hball
  rw [intervalIntegral.integral_const_mul] at h2
  have hchain : Real.sqrt E * τ ≤ Real.sqrt E * ∫ t in 0..τ, Real.exp
      (ν (conformalGeodesicFlow hμ hR t q).1 - μ (conformalGeodesicFlow hμ hR t q).1) := by
    calc Real.sqrt E * τ = τ * Real.sqrt E := mul_comm _ _
      _ = _ := h1.symm
      _ ≤ _ := hmin τ q hq
      _ ≤ _ := hdist _ hq.start _ hq.exit
      _ ≤ _ := riemDist_le_riemCurveLen (hq.admissible hμ hR)
      _ = _ := h2
  have hle := le_of_mul_le_mul_left hchain hE0
  rw [intervalIntegral.integral_of_le hq.nonneg] at hle
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc.symm, ← ofReal_integral_eq_lintegral_ofReal
    (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hle

end Geometric

/-! ## Section 6: Mukhometov's theorem in 3D -/

section Capstone

lemma isCompact_closure_openCube (d : ℕ) (L : ℝ) : IsCompact (closure (openCube d L)) := by
  refine (isCompact_closedBall (0 : Ed d) (Real.sqrt d * (L / 2) + 1)).of_isClosed_subset
    isClosed_closure fun x hx => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Metric.mem_closedBall, Subsingleton.elim x 0]
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_le_of_mem_closure_openCube hd hx]

/-- One direction of Croke's argument: `∫ a³ ≤ ∫ b a²` with `a = e^{μ}`, `b = e^{ν}`. -/
theorem volume_le_cross {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hLR : Real.sqrt 3 * (L / 2) ≤ R) {τ : Phase 3 → ℝ} {m : Measure (Phase 3)}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hS : SantaloFormula hμ hR L τ m c)
    (hsupp : ∀ᵐ q ∂m, IsInflowChord hμ hR L (τ q) q) (hmin : ChordsMinimize hμ hR L)
    (ν : Ed 3 → ℝ) (hν : Continuous ν)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' ≤
        riemDist (closure (openCube 3 L)) (expConformalMetric ν) p p') :
    ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (μ x) ^ 3) ≤
      ∫⁻ x in openCube 3 L, ENNReal.ofReal (Real.exp (ν x) * Real.exp (μ x) ^ 2) := by
  have hone := hS (fun _ => 1) continuous_const fun _ => zero_le_one
  have hf := hS (fun x => Real.exp (ν x - μ x))
    (Real.continuous_exp.comp (hν.sub hμ.continuous)) fun _ => (Real.exp_pos _).le
  have hw1 : ∀ x, (1 : ℝ) * Real.exp (((3 : ℕ) : ℝ) * μ x) = Real.exp (μ x) ^ 3 := fun x => by
    rw [one_mul, Real.exp_nat_mul]
  have hw2 : ∀ x, Real.exp (ν x - μ x) * Real.exp (((3 : ℕ) : ℝ) * μ x) =
      Real.exp (ν x) * Real.exp (μ x) ^ 2 := fun x => by
    rw [Real.exp_nat_mul, Real.exp_sub]
    field_simp
  simp_rw [hw1] at hone
  simp_rw [hw2] at hf
  exact santalo_le_of_pointwise hc0 hctop hone hf (hsupp.mono fun q hq =>
    chord_le_of_equal_distances hμ hR (by norm_num) hLR hmin ν hν hdist hq)

/-- **Mukhometov's conformal boundary rigidity on the 3D cube.** Let `g₁ = e^{2μ₁} I` and
`g₂ = e^{2μ₂} I` (`μᵢ` smooth) have the same distance function between boundary points of the
cube `Q_L`, and let both be simple in the sense of the named hypotheses (Santaló's formula for an
inflow measure, supported on inflow chords, which are minimizing). Then `μ₁ = μ₂` on the closed
cube, i.e. `g₁ = g₂` there. -/
theorem mukhometov_conformal_rigidity_3D {μ₁ μ₂ : Ed 3 → ℝ} (hμ₁ : ContDiff ℝ (⊤ : ℕ∞) μ₁)
    (hμ₂ : ContDiff ℝ (⊤ : ℕ∞) μ₂) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hLR : Real.sqrt 3 * (L / 2) ≤ R)
    {τ₁ τ₂ : Phase 3 → ℝ} {m₁ m₂ : Measure (Phase 3)} {c₁ c₂ : ℝ≥0∞}
    (hc₁ : c₁ ≠ 0) (hc₁' : c₁ ≠ ⊤) (hc₂ : c₂ ≠ 0) (hc₂' : c₂ ≠ ⊤)
    (hS₁ : SantaloFormula hμ₁ hR L τ₁ m₁ c₁) (hS₂ : SantaloFormula hμ₂ hR L τ₂ m₂ c₂)
    (hsupp₁ : ∀ᵐ q ∂m₁, IsInflowChord hμ₁ hR L (τ₁ q) q)
    (hsupp₂ : ∀ᵐ q ∂m₂, IsInflowChord hμ₂ hR L (τ₂ q) q)
    (hmin₁ : ChordsMinimize hμ₁ hR L) (hmin₂ : ChordsMinimize hμ₂ hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p') :
    ∀ x ∈ closure (openCube 3 L), μ₁ x = μ₂ x := by
  have h1 := volume_le_cross hμ₁ hR hLR hc₁ hc₁' hS₁ hsupp₁ hmin₁ μ₂ hμ₂.continuous
    fun p hp p' hp' => (hdist p hp p' hp').le
  have h2 := volume_le_cross hμ₂ hR hLR hc₂ hc₂' hS₂ hsupp₂ hmin₂ μ₁ hμ₁.continuous
    fun p hp p' hp' => (hdist p hp p' hp').ge
  have heq := eqOn_closure_of_cross_ineqs (isOpen_openCube L) (isCompact_closure_openCube 3 L)
    (Real.continuous_exp.comp hμ₁.continuous) (Real.continuous_exp.comp hμ₂.continuous)
    (fun x => Real.exp_pos _) (fun x => Real.exp_pos _) h1 h2
  exact fun x hx => Real.exp_injective (heq hx)

/-- The flat potential `μ = 0` on `ℝ³` is smooth. -/
lemma contDiff_flat3 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Ed 3 => (0 : ℝ)) := contDiff_const

/-- **Flat form.** If `g = e^{2μ} I` has Euclidean distances between boundary points of `Q_L`
and both `g` and the Euclidean metric satisfy the named simplicity hypotheses, then `μ = 0` on
the closed cube, i.e. `g` is Euclidean there. -/
theorem mukhometov_conformal_flat_3D {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) {L : ℝ} (hLR : Real.sqrt 3 * (L / 2) ≤ R)
    {τ₁ τ₀ : Phase 3 → ℝ} {m₁ m₀ : Measure (Phase 3)} {c₁ c₀ : ℝ≥0∞}
    (hc₁ : c₁ ≠ 0) (hc₁' : c₁ ≠ ⊤) (hc₀ : c₀ ≠ 0) (hc₀' : c₀ ≠ ⊤)
    (hS₁ : SantaloFormula hμ hR L τ₁ m₁ c₁)
    (hS₀ : SantaloFormula contDiff_flat3 hR L τ₀ m₀ c₀)
    (hsupp₁ : ∀ᵐ q ∂m₁, IsInflowChord hμ hR L (τ₁ q) q)
    (hsupp₀ : ∀ᵐ q ∂m₀, IsInflowChord contDiff_flat3 hR L (τ₀ q) q)
    (hmin₁ : ChordsMinimize hμ hR L)
    (hmin₀ : ChordsMinimize contDiff_flat3 hR L)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (expConformalMetric μ) p p' =
        riemDist (closure (openCube 3 L)) (expConformalMetric fun _ => 0) p p') :
    ∀ x ∈ closure (openCube 3 L), μ x = 0 :=
  mukhometov_conformal_rigidity_3D hμ contDiff_flat3 hR hLR hc₁ hc₁' hc₀ hc₀' hS₁ hS₀
    hsupp₁ hsupp₀ hmin₁ hmin₀ hdist

end Capstone

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
