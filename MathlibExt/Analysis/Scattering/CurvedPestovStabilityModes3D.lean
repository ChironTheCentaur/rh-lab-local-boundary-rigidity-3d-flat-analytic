/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovModeInputs3D

/-!
# Mode estimate with a source term (AH104, rung 1, first half)

`CurvedTensorTomographyModes3D` shows: if `u = 0` on `∂Ω × ℝ³` and `X u` has fibre degree `≤ 2`,
then `u` has fibre degree `≤ 1` (`g = e^{2μ}δ`, `K ≤ 0`, `Ω ⊆ ℝ³` convex). This file proves the
quantitative version: if `X w = G − F` on `Ω`, where `F` is a quadratic form in `ξ` on every fibre
sphere and `G` is any compactly supported source over `Ω`, then

  `‖F + X w₁‖² ≤ 2 ‖G‖² + 2 ‖∇ᵥ G‖²`,

with `w₁` the degree-1 fibre mode of `w` and `‖·‖` the Liouville-weighted norms over `Ω × ℝ³`.

The proof is the telescoping argument of Paternain–Salo–Uhlmann (Math. Ann. 2015,
arXiv:1404.7009) with a right-hand side: `a_j ≤ g_{j+1} + D₃(j+2) a_{j+2}` for `a_j = ‖X₊ w_j‖`,
`g_j = ‖G_j‖`, so `a₃ ≤ √(6/5) Σ_i g_{4+2i}`, and `Σ_i g_{4+2i}` is bounded by
`(Σ 1/(k(k+1)))^{1/2} (Σ k(k+1) g_k²)^{1/2} ≤ ½ ‖∇ᵥ G‖` (vertical Bessel inequality).

## Main result
* `wNormSq_quad_add_mode_one_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-! ### The weighted `L²` norm -/

lemma continuous_wWeight {μ : E3 → ℝ} (hμ : Continuous μ) :
    Continuous fun p : P3 => Real.exp (3 * μ p.1) * nsq p.2 :=
  (Real.continuous_exp.comp (continuous_const.mul (hμ.comp continuous_fst))).mul
    continuous_nsq_snd

lemma wWeight_nonneg (μ : E3 → ℝ) (p : P3) : 0 ≤ Real.exp (3 * μ p.1) * nsq p.2 :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => sq_nonneg (p.2 i))

lemma integrableOn_wmul {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3) {f g : P3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f) :
    IntegrableOn (fun p => Real.exp (3 * μ p.1) * nsq p.2 * (f p * g p)) (Ω ×ˢ univ) := by
  refine (((continuous_wWeight hμ).mul (hf.mul hg)).integrable_of_hasCompactSupport ?_).integrableOn
  exact hfc.mono fun p hp h0 => hp (by simp [h0])

/-- Minkowski's inequality for `√wNormSq`, on continuous compactly supported functions. -/
lemma sqrt_wNormSq_add_le {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3) {f g : P3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) :
    √(wNormSq μ Ω fun p => f p + g p) ≤ √(wNormSq μ Ω f) + √(wNormSq μ Ω g) := by
  set B := ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * nsq p.2 * (f p * g p) with hB
  have hA0 := wNormSq_nonneg μ Ω f
  have hC0 := wNormSq_nonneg μ Ω g
  have hexp : ∀ t : ℝ, wNormSq μ Ω (fun p => t * f p + g p) =
      wNormSq μ Ω f * (t * t) + 2 * B * t + wNormSq μ Ω g := by
    intro t
    have i1 := (integrableOn_wmul hμ Ω hf hf hfc).integrable.const_mul (t * t)
    have i2 := (integrableOn_wmul hμ Ω hf hg hfc).integrable.const_mul (2 * t)
    have i3 := (integrableOn_wmul hμ Ω hg hg hgc).integrable
    have e : wNormSq μ Ω (fun p => t * f p + g p) = ∫ p in Ω ×ˢ univ,
        ((t * t * (Real.exp (3 * μ p.1) * nsq p.2 * (f p * f p)) +
          2 * t * (Real.exp (3 * μ p.1) * nsq p.2 * (f p * g p))) +
          Real.exp (3 * μ p.1) * nsq p.2 * (g p * g p)) := by
      unfold wNormSq; congr 1; funext p; ring
    have e2 := integral_add (i1.add i2) i3
    have e3 := integral_add i1 i2
    simp only [Pi.add_apply] at e2 e3
    rw [e, e2, e3, integral_const_mul, integral_const_mul]
    simp only [wNormSq, sq, ← hB]; ring
  have hdisc := discrim_le_zero (a := wNormSq μ Ω f) (b := 2 * B) (c := wNormSq μ Ω g)
    fun t => by rw [← hexp t]; exact wNormSq_nonneg _ _ _
  have hBle : B ≤ √(wNormSq μ Ω f) * √(wNormSq μ Ω g) := by
    rw [← Real.sqrt_mul hA0]
    refine Real.le_sqrt_of_sq_le ?_
    rw [discrim] at hdisc; nlinarith
  have h1 := hexp 1
  simp only [one_mul, mul_one] at h1
  rw [h1]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hC0]

lemma wNormSq_neg (μ : E3 → ℝ) (Ω : Set E3) (f : P3 → ℝ) :
    wNormSq μ Ω (fun p => -f p) = wNormSq μ Ω f := by simp [wNormSq]

lemma wNormSq_congr_on {μ : E3 → ℝ} {Ω : Set E3} (hΩ : MeasurableSet Ω) {f g : P3 → ℝ}
    (h : ∀ p ∈ Ω ×ˢ (univ : Set E3), f p = g p) : wNormSq μ Ω f = wNormSq μ Ω g :=
  setIntegral_congr_fun (hΩ.prod MeasurableSet.univ) fun p hp => by simp only [h p hp]

/-- `(√a + √b)² ≤ 2a + 2b`, in the form used for `wNormSq (f + g)`. -/
lemma wNormSq_add_le {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3) {f g : P3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) :
    wNormSq μ Ω (fun p => f p + g p) ≤ 2 * wNormSq μ Ω f + 2 * wNormSq μ Ω g := by
  have h := sqrt_wNormSq_add_le hμ Ω hf hg hfc hgc
  have h0 := Real.sqrt_nonneg (wNormSq μ Ω fun p => f p + g p)
  have e1 := Real.sq_sqrt (wNormSq_nonneg μ Ω fun p => f p + g p)
  have e2 := Real.sq_sqrt (wNormSq_nonneg μ Ω f)
  have e3 := Real.sq_sqrt (wNormSq_nonneg μ Ω g)
  have h2 := mul_self_le_mul_self h0 h
  nlinarith [sq_nonneg (√(wNormSq μ Ω f) - √(wNormSq μ Ω g))]

/-! ### The vertical Bessel inequality for the source -/

/-- `Σ_{k ∈ s} k(k+1) ‖G_k‖² ≤ ‖∇ᵥG‖²`. -/
lemma sum_mul_wNormSq_fibreProj_le {μ : E3 → ℝ} (hμ : ContDiff ℝ 1 μ) (Ω : Set E3)
    {G : P3 → ℝ} (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0) (s : Finset ℕ) :
    ∑ k ∈ s, ((k : ℝ) * (k + 1)) * wNormSq μ Ω (fibreProj k G) ≤
      vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
  have hw : ContDiff ℝ 1 fun x => Real.exp (3 * μ x) := (contDiff_const.mul hμ).exp
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (sum_vEnergy_fibreProj_le hw (fun x => (Real.exp_pos _).le) 0 s hG hGc ha hz)
  have hk := contDiff_fibreProj hG ha hz k
  have hkc := hasCompactSupport_fibreProj hGc k
  rw [vEnergy_fibreProj hw 0 hG ha hz (hk.of_le (by norm_num)) hkc k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∀ q : P3, Real.exp (3 * μ q.1) * (fun r : ℝ => (r ^ 2) ^ (0 + 1)) ‖q.2‖ *
      fibreProj k G q * fibreProj k G q =
      Real.exp (3 * μ q.1) * nsq q.2 * (fibreProj k G q * fibreProj k G q) := fun q => by
    simp only [nsq_eq_norm_sq]; ring
  rw [integral_congr_ae (Eventually.of_forall e)]
  simp only [wNormSq, sq]
  refine setIntegral_le_integral ?_ (Eventually.of_forall fun p =>
    mul_nonneg (wWeight_nonneg μ p) (mul_self_nonneg _))
  have := integrableOn_wmul hμ.continuous univ hk.continuous hk.continuous hkc
  rwa [univ_prod_univ, integrableOn_univ] at this

lemma sum_inv_even_le (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / (((4 + 2 * i : ℕ) : ℝ) * ((4 + 2 * i : ℕ) + 1)) ≤
      1 / 4 - 1 / (4 + 2 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    have h1 : (0 : ℝ) < 4 + 2 * N := by positivity
    have h2 : (0 : ℝ) < 4 + 2 * N + 1 := by positivity
    have h3 : (0 : ℝ) < 4 + 2 * (N + 1) := by positivity
    have : 1 / ((4 + 2 * (N : ℝ)) * (4 + 2 * N + 1)) ≤
        1 / (4 + 2 * N) - 1 / (4 + 2 * (N + 1)) := by
      rw [div_sub_div _ _ h1.ne' h3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos h1 h2, mul_pos h1 h3]
    push_cast
    linarith

/-- `Σ_i ‖G_{4+2i}‖ ≤ ½ ‖∇ᵥG‖`. -/
lemma sum_sqrt_wNormSq_even_le {μ : E3 → ℝ} (hμ : ContDiff ℝ 1 μ) (Ω : Set E3)
    {G : P3 → ℝ} (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0) (N : ℕ) :
    ∑ i ∈ Finset.range N, √(wNormSq μ Ω (fibreProj (4 + 2 * i) G)) ≤
      √(vEnergy (fun x => Real.exp (3 * μ x)) 0 G G / 4) := by
  refine Real.le_sqrt_of_sq_le ?_
  set l : ℕ → ℝ := fun i => ((4 + 2 * i : ℕ) : ℝ) * ((4 + 2 * i : ℕ) + 1) with hl
  have hl0 : ∀ i, 0 < l i := fun i => by simp only [hl]; positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun i => √(1 / l i))
    (fun i => √(l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G)))
  have e1 : ∀ i, √(1 / l i) * √(l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G)) =
      √(wNormSq μ Ω (fibreProj (4 + 2 * i) G)) := fun i => by
    rw [← Real.sqrt_mul (by have := hl0 i; positivity), ← mul_assoc,
      one_div_mul_cancel (hl0 i).ne', one_mul]
  have e2 : ∀ i, √(1 / l i) ^ 2 = 1 / l i := fun i =>
    Real.sq_sqrt (by have := hl0 i; positivity)
  have e3 : ∀ i, √(l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G)) ^ 2 =
      l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G) := fun i =>
    Real.sq_sqrt (mul_nonneg (hl0 i).le (wNormSq_nonneg _ _ _))
  simp only [e1, e2, e3] at hCS
  have hB : ∑ i ∈ Finset.range N, l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G) ≤
      vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
    have := sum_mul_wNormSq_fibreProj_le hμ Ω hG hGc ha hz
      ((Finset.range N).image fun i => 4 + 2 * i)
    rwa [Finset.sum_image fun i _ j _ h => by omega] at this
  have hS : ∑ i ∈ Finset.range N, 1 / l i ≤ 1 / 4 := (sum_inv_even_le N).trans (by
    have : (0 : ℝ) ≤ 1 / (4 + 2 * N) := by positivity
    linarith)
  have hB0 : 0 ≤ ∑ i ∈ Finset.range N, l i * wNormSq μ Ω (fibreProj (4 + 2 * i) G) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hl0 i).le (wNormSq_nonneg _ _ _)
  calc _ ≤ _ := hCS
    _ ≤ 1 / 4 * vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := mul_le_mul hS hB hB0 (by norm_num)
    _ = _ := by ring

/-- Each fibre mode is bounded by the function in the weighted norm over `Ω`. -/
lemma wNormSq_fibreProj_le {μ : E3 → ℝ} (hμ : Continuous μ) (Ω : Set E3)
    {G : P3 → ℝ} (hG : Continuous G) (hGc : HasCompactSupport G) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0) (k : ℕ) :
    wNormSq μ Ω (fibreProj k G) ≤ wNormSq μ Ω G := by
  have hc := continuous_fibreProj hG ha hz k
  have hcs := hasCompactSupport_fibreProj hGc k
  have hsl : ∀ {f : P3 → ℝ}, Continuous f → HasCompactSupport f →
      Continuous (fun p : P3 => Real.exp (3 * μ p.1) * nsq p.2 * f p ^ 2) ∧
      HasCompactSupport (fun p : P3 => Real.exp (3 * μ p.1) * nsq p.2 * f p ^ 2) :=
    fun hf hfc => ⟨(continuous_wWeight hμ).mul (hf.pow 2), hasCompactSupport_mul_sq hfc⟩
  obtain ⟨c1, s1⟩ := hsl hc hcs
  obtain ⟨c2, s2⟩ := hsl hG hGc
  have i1 := (c1.integrable_of_hasCompactSupport (μ := volume) s1).integrableOn (s := Ω ×ˢ univ)
  have i2 := (c2.integrable_of_hasCompactSupport (μ := volume) s2).integrableOn (s := Ω ×ˢ univ)
  unfold wNormSq
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  rw [IntegrableOn, ← Measure.prod_restrict] at i1 i2
  refine integral_mono i1.integral_prod_left i2.integral_prod_left fun x => ?_
  simp only [Measure.restrict_univ]
  refine integral_le_of_sphere (integrable_slice c1 s1 x) (integrable_slice c2 s2 x)
    fun r hr => ?_
  have hn : ∀ t : sphere (0 : E3) 1, nsq (r • (t : E3)) = r ^ 2 := fun t => by
    rw [nsq_eq_norm_sq, norm_smul_sphere hr t]
  simp only [hn, fibreProj_smul_sphere k G x hr]
  rw [integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using sum_integral_sphProj_sq_le {k} (memLp_sphere_slice hG x r)

/-! ### Quadratic forms on fibre spheres -/

/-- On every fibre sphere over `Ω`, `F` agrees with a quadratic form in `ξ`. -/
def IsFibreQuad (F : P3 → ℝ) (Ω : Set E3) : Prop :=
  ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → ∃ B : Fin 3 → Fin 3 → ℝ, ∀ ξ : E3, ‖ξ‖ = r →
    F (x, ξ) = ∑ i, ∑ j, B i j * ξ i * ξ j

lemma IsFibreQuad.add {F F' : P3 → ℝ} {Ω : Set E3} (h : IsFibreQuad F Ω)
    (h' : IsFibreQuad F' Ω) : IsFibreQuad (fun p => F p + F' p) Ω := by
  intro x hx r hr
  obtain ⟨B, hB⟩ := h x hx r hr
  obtain ⟨B', hB'⟩ := h' x hx r hr
  refine ⟨fun i j => B i j + B' i j, fun ξ hξ => ?_⟩
  simp only [hB ξ hξ, hB' ξ hξ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic polynomial `Σ B_ij X_i X_j`. -/
def quadPoly (B : Fin 3 → Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (B i j) * MvPolynomial.X i * MvPolynomial.X j

lemma evalE_quadPoly (B : Fin 3 → Fin 3 → ℝ) (ξ : E3) :
    evalE (quadPoly B) ξ = ∑ i, ∑ j, B i j * ξ i * ξ j := by
  simp [evalE, quadPoly]

/-- The trace-free part of `quadPoly B` is a degree-2 harmonic. -/
lemma traceFree_mem_harmonicPoly (B : Fin 3 → Fin 3 → ℝ) :
    quadPoly B - MvPolynomial.C ((∑ i, B i i) / 3) * nsqPoly ∈ harmonicPoly 2 := by
  have hq : (quadPoly B).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _
      fun j _ => by
        simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) (B i j)).mul
          ((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j))
  have hn : (MvPolynomial.C ((∑ i, B i i) / 3) * nsqPoly).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul nsqPoly_isHomogeneous
  refine mem_harmonicPoly.2 ⟨hq.sub hn, ?_⟩
  have h1 : ∀ i j : Fin 3, MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) =
      if j = i then 1 else 0 := fun i j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
  have hC : (MvPolynomial.C ((∑ i, B i i) / 3) : MvPolynomial (Fin 3) ℝ) * 3 =
      MvPolynomial.C (B 0 0) + MvPolynomial.C (B 1 1) + MvPolynomial.C (B 2 2) := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 3) (R := ℝ)) 3, ← map_mul, ← map_add, ← map_add,
      Fin.sum_univ_three]
    congr 1; ring
  simp only [quadPoly, nsqPoly, Fin.sum_univ_three, map_sub, map_add, Derivation.leibniz,
    smul_eq_mul, MvPolynomial.pderiv_C, sq, h1] at hC ⊢
  simp
  linear_combination (-2 : MvPolynomial (Fin 3) ℝ) * hC

section Sphere
open MvPolynomial (C)

/-- On the unit sphere a quadratic form has only modes `0` and `2`, and is their sum. -/
lemma sphProj_of_quad {h : E3 → ℝ} {B : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ s ∈ sphere (0 : E3) 1, h s = evalE (quadPoly B) s) :
    (∀ k, 2 < k → sphProjPoly k h = 0) ∧ sphProjPoly 1 h = 0 ∧
      ∀ s ∈ sphere (0 : E3) 1, h s = sphProj 0 h s + sphProj 2 h s := by
  set c := (∑ i, B i i) / 3 with hc
  set T := quadPoly B - C c * nsqPoly with hT
  have hT2 : T ∈ harmonicPoly 2 := traceFree_mem_harmonicPoly B
  have hC0 : (C c : MvPolynomial (Fin 3) ℝ) ∈ harmonicPoly 0 :=
    mem_harmonicPoly.2 ⟨MvPolynomial.isHomogeneous_C _ _, by simp⟩
  have hs : ∀ s ∈ sphere (0 : E3) 1, h s = (evalE T + evalE (C c)) s := fun s hs => by
    have h1 : ‖s‖ = 1 := by simpa using hs
    rw [hB s hs, Pi.add_apply, hT]
    have : evalE (quadPoly B - C c * nsqPoly) s =
        evalE (quadPoly B) s - evalE (C c) s * evalE nsqPoly s := by simp [evalE]
    rw [this, evalE_nsqPoly, h1]; ring
  have hm : ∀ P : MvPolynomial (Fin 3) ℝ,
      MemLp (fun s : sphere (0 : E3) 1 => evalE P s) 2 sphMeas := fun P =>
    memLp_of_continuousOn (continuous_evalE P).continuousOn
  have hk : ∀ k, sphProjPoly k h = sphProjPoly k (evalE T) + sphProjPoly k (evalE (C c)) :=
    fun k => by rw [sphProjPoly_congr k hs, sphProjPoly_add k (hm _) (hm _)]
  refine ⟨fun k hk2 => ?_, ?_, fun s hs' => ?_⟩
  · rw [hk, sphProjPoly_evalE_of_ne (by omega) hT2, sphProjPoly_evalE_of_ne (by omega) hC0,
      add_zero]
  · rw [hk, sphProjPoly_evalE_of_ne (by omega) hT2, sphProjPoly_evalE_of_ne (by omega) hC0,
      add_zero]
  · rw [sphProj, sphProj, hk 0, hk 2, sphProjPoly_evalE_of_ne (j := 0) (by omega) hT2,
      sphProjPoly_evalE_of_ne (j := 2) (by omega) hC0, sphProjPoly_of_mem hT2,
      sphProjPoly_of_mem hC0, hs s hs']
    simp only [zero_add, add_zero, Pi.add_apply]; ring

end Sphere

/-- Modes of a function that is quadratic on fibre spheres over `Ω`. -/
lemma IsFibreQuad.modes {F : P3 → ℝ} {Ω : Set E3} (hF : IsFibreQuad F Ω) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → F (x, ξ) = 0) {p : P3} (hp : p.1 ∈ Ω) :
    (∀ k, 2 < k → fibreProj k F p = 0) ∧ F p = fibreProj 0 F p + fibreProj 2 F p := by
  obtain ⟨x, ξ⟩ := p
  by_cases h0 : ξ = 0
  · subst h0
    have : F (x, 0) = 0 := hz x 0 (by simpa using ha)
    exact ⟨fun k hk => by simp [fibreProj, this], by simp [fibreProj, this]⟩
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  obtain ⟨B, hB⟩ := hF x hp ‖ξ‖ hr
  have hq : ∀ s ∈ sphere (0 : E3) 1, (fun η => F (x, ‖ξ‖ • η)) s =
      evalE (quadPoly fun i j => ‖ξ‖ ^ 2 * B i j) s := fun s hs => by
    have h1 : ‖s‖ = 1 := by simpa using hs
    simp only
    rw [hB _ (by rw [norm_smul, h1, norm_norm, mul_one]), evalE_quadPoly]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨h1, -, h3⟩ := sphProj_of_quad hq
  have hu : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E3) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hr.ne']
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [fibreProj_of_ne (by exact h0), sphProj, h1 k hk]; simp [evalE]
  · rw [fibreProj_of_ne (by exact h0), fibreProj_of_ne (by exact h0)]
    have := h3 _ hu
    simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using this

lemma fibreProj_sub {f g : P3 → ℝ} (k : ℕ) (hf : Continuous f) (hg : Continuous g) (p : P3) :
    fibreProj k (fun q => f q - g q) p = fibreProj k f p - fibreProj k g p := by
  have e : (fun q => f q - g q) = f + (-1 : ℝ) • g := by funext q; simp [sub_eq_add_neg]
  rw [e, fibreProj_add k hf (hg.const_smul (-1 : ℝ)), fibreProj_smul]; ring

/-! ### The telescoped mode chain -/

/-- The weights `1 + 1/(k+2)` telescope the square roots of the PSU constants. -/
lemma sqrt_psuConst_le (k : ℕ) (hk : 2 ≤ k) :
    √(psuConst (k + 2)) * √(1 + 1 / (((k + 2 : ℕ) : ℝ) + 2)) ≤ √(1 + 1 / ((k : ℝ) + 2)) := by
  have h := psuConst_le (k + 2) (by omega)
  have h2 : (0 : ℝ) < 1 + 1 / (((k + 2 : ℕ) : ℝ) + 2) := by positivity
  rw [le_div_iff₀ h2] at h
  rw [mul_comm, ← Real.sqrt_mul h2.le, mul_comm]
  refine Real.sqrt_le_sqrt ?_
  push_cast at h ⊢; exact h

/-- If `a_k ≤ g_{k+1} + √D(k+2) a_{k+2}` for `k ≥ 2` and `a → 0`, then
`a_3 ≤ √(6/5) · S` for any bound `S` of the partial sums of `g_{4+2i}`. -/
lemma chain_le {a g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, 2 ≤ k → a k ≤ g (k + 1) + √(psuConst (k + 2)) * a (k + 2))
    (hlim : Tendsto a atTop (𝓝 0)) {S : ℝ}
    (hS : ∀ N, ∑ i ∈ Finset.range N, g (4 + 2 * i) ≤ S) : a 3 ≤ √(6 / 5) * S := by
  set v : ℕ → ℝ := fun k => √(1 + 1 / ((k : ℝ) + 2)) with hv
  have hv1 : ∀ k, 1 ≤ v k := fun k => by
    refine Real.one_le_sqrt.2 ?_
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hv0 : ∀ k, 0 < v k := fun k => one_pos.trans_le (hv1 k)
  have key : ∀ k, 2 ≤ k → a k / v k ≤ g (k + 1) + a (k + 2) / v (k + 2) := by
    intro k hk
    have h1 := sqrt_psuConst_le k hk
    rw [div_le_iff₀ (hv0 k)]
    refine (hstep k hk).trans ?_
    have h2 : √(psuConst (k + 2)) ≤ v k / v (k + 2) := (le_div_iff₀ (hv0 _)).2 h1
    calc g (k + 1) + √(psuConst (k + 2)) * a (k + 2)
        ≤ g (k + 1) * v k + v k / v (k + 2) * a (k + 2) :=
          add_le_add (le_mul_of_one_le_right (hg _) (hv1 k)) (mul_le_mul_of_nonneg_right h2 (ha _))
      _ = _ := by ring
  have iter : ∀ N, a 3 / v 3 ≤
      ∑ i ∈ Finset.range N, g (4 + 2 * i) + a (3 + 2 * N) / v (3 + 2 * N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have := key (3 + 2 * N) (by omega)
      rw [Finset.sum_range_succ, show 3 + 2 * (N + 1) = 3 + 2 * N + 2 by ring]
      rw [show 3 + 2 * N + 1 = 4 + 2 * N by ring] at this
      linarith
  have hsub : Tendsto (fun N : ℕ => 3 + 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simp only [id]; omega) tendsto_id
  have hle : a 3 / v 3 ≤ S + 0 :=
    ge_of_tendsto (tendsto_const_nhds.add (hlim.comp hsub)) (Eventually.of_forall fun N =>
      (iter N).trans (add_le_add (hS N) (div_le_self (ha _) (hv1 _))))
  rw [add_zero, div_le_iff₀ (hv0 3)] at hle
  have : v 3 = √(6 / 5) := by simp only [hv]; norm_num
  rw [this] at hle; linarith

/-! ### Main estimate -/

/-- **Mode estimate with a source term.** `g = e^{2μ}δ` with `K ≤ 0`, `Ω` open convex,
`w = 0` on `∂Ω × ℝ³`, and `G − X w` a quadratic form on every fibre sphere over `Ω`. Then
`F + X w₁`, `F = G − X w`, is bounded by the source: no assumption on `F` or `w` in the bound. -/
theorem wNormSq_quad_add_mode_one_le {μ : E3 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {Ω : Set E3} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {w G : P3 → ℝ}
    (hw : PestovAdmissible Ω w) (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G)
    {a : ℝ} (ha : 0 < a) (hGz : ∀ x ξ, ‖ξ‖ < a → G (x, ξ) = 0)
    (hF : IsFibreQuad (fun p => G p - geoX μ w p) Ω) :
    wNormSq μ Ω (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) ≤
      2 * wNormSq μ Ω G + 2 * vEnergy (fun x => Real.exp (3 * μ x)) 0 G G := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by norm_num)
  have hA := hw
  obtain ⟨hw3, hwc, -, b, hb, hwz⟩ := hw
  have hw2 : ContDiff ℝ 2 w := hw3.of_le (by norm_num)
  set E := vEnergy (fun x => Real.exp (3 * μ x)) 0 G G with hE
  have hXc : Continuous (geoX μ w) := (contDiff_geoX hμ2 hw2).continuous
  have hXz := geoX_eq_zero_of_annulus μ hwz
  set F : P3 → ℝ := fun p => G p - geoX μ w p with hFdef
  have hFz : ∀ x ξ, ‖ξ‖ < min a b → F (x, ξ) = 0 := fun x ξ h => by
    simp only [hFdef]
    rw [hGz x ξ (h.trans_le (min_le_left _ _)), hXz x ξ (h.trans_le (min_le_right _ _)), sub_zero]
  have hFm : ∀ p : P3, p.1 ∈ Ω → _ := fun p hp => hF.modes (lt_min ha hb) hFz hp
  have hFk : ∀ k p, fibreProj k F p = fibreProj k G p - fibreProj k (geoX μ w) p :=
    fun k p => fibreProj_sub k hG.continuous hXc p
  have hGk : ∀ k, Continuous (fibreProj k G) := fun k => continuous_fibreProj hG.continuous ha hGz k
  have hGkc : ∀ k, HasCompactSupport (fibreProj k G) := fun k => hasCompactSupport_fibreProj hGc k
  -- regularity of `X₋ w_k`, `k ≥ 1`
  have hXm : ∀ k, 1 ≤ k → Continuous (modeXminus μ fibreProj k w) ∧
      HasCompactSupport (modeXminus μ fibreProj k w) := fun k hk => by
    obtain ⟨-, -, -, -, -, h6, -, h8, -⟩ := mode_inputs_fibreProj hμ hA hk
    exact ⟨h6.continuous, h8⟩
  have hsplit := modeSplitX_fibreProj hμ2 Ω w hA
  -- the pointwise identity `F + X w₁ = G₀ + (G₂ − X₋ w₃)`
  have hpt : ∀ p ∈ Ω ×ˢ (univ : Set E3), F p + geoX μ (fibreProj 1 w) p =
      fibreProj 0 G p + (fibreProj 2 G p + -modeXminus μ fibreProj 3 w p) := by
    intro p hp
    have e1 := (hFm p hp.1).2
    have e2 := geoX_fibreProj_eq_add hμ2 hw2 hb hwz (k := 1) le_rfl p
    have e3 : fibreProj 2 (geoX μ w) p =
        fibreProj 2 (geoX μ (fibreProj 1 w)) p + modeXminus μ fibreProj 3 w p := hsplit 1 p hp
    have e4 : fibreProj 0 (geoX μ w) p = fibreProj 0 (geoX μ (fibreProj 1 w)) p := by
      have hw1 := contDiff_fibreProj hw2 hb hwz 1
      have hz1 := fibreProj_annulus hwz 1
      have h0 := fibreProj_zero_geoX_eq_zero hμ2 (r := fun q => w q - fibreProj 1 w q)
        (hw2.sub hw1) hb (fun x ξ h => by rw [hwz x ξ h, hz1 x ξ h, sub_zero]) (fun q => by
          rw [fibreProj_sub 1 hw2.continuous hw1.continuous]
          by_cases hq : q.2 = 0
          · simp [fibreProj, hq]
          · have hr : 0 < ‖q.2‖ := norm_pos_iff.2 hq
            rw [fibreProj_of_ne hq, fibreProj_of_ne hq, sphProj, sphProj,
              sphProjPoly_fibreProj 1 1 w q.1 hr]
            simp) p
      have e : geoX μ (fun q => w q - fibreProj 1 w q) =
          fun q => geoX μ w q - geoX μ (fibreProj 1 w) q := by
        funext q
        have h1 := geoX_add (μ := μ) (q := q)
          ((hw2.sub hw1).differentiable two_ne_zero q) (hw1.differentiable two_ne_zero q)
        simp only [sub_add_cancel] at h1
        exact eq_sub_of_add_eq h1.symm
      rw [e, fibreProj_sub 0 hXc (contDiff_geoX hμ2 hw1).continuous] at h0
      linarith
    rw [e1, e2, hFk, hFk, e3, e4]; simp only [Nat.reduceAdd, Nat.reduceSub]; ring
  -- the chain
  set A : ℕ → ℝ := fun k => √(wNormSq μ Ω (modeXplus μ fibreProj k w)) with hAdef
  have hstep : ∀ k, 2 ≤ k → A k ≤ √(wNormSq μ Ω (fibreProj (k + 1) G)) +
      √(psuConst (k + 2)) * A (k + 2) := by
    intro k hk
    have he : wNormSq μ Ω (modeXplus μ fibreProj k w) =
        wNormSq μ Ω fun p => fibreProj (k + 1) G p + -modeXminus μ fibreProj (k + 2) w p := by
      refine wNormSq_congr_on hΩo.measurableSet fun p hp => ?_
      have h1 := hsplit k p hp
      have h2 := (hFm p hp.1).1 (k + 1) (by omega)
      rw [hFk] at h2; linarith
    obtain ⟨c1, c2⟩ := hXm (k + 2) (by omega)
    have h3 := sqrt_wNormSq_add_le hμ.continuous Ω (hGk (k + 1)) c1.neg (hGkc (k + 1)) c2.neg
    have h4 := modeEstimate_fibreProj hμ hΩo hΩc hK w hA (k + 2) (by omega)
    simp only [hAdef]
    rw [he]
    refine h3.trans (add_le_add le_rfl ?_)
    have h5 : wNormSq μ Ω (-modeXminus μ fibreProj (k + 2) w) =
      wNormSq μ Ω (modeXminus μ fibreProj (k + 2) w) := wNormSq_neg μ Ω _
    rw [h5, ← Real.sqrt_mul' _ (wNormSq_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt h4
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (modeDecay_fibreProj hμ2 Ω w hA)
    rwa [Real.sqrt_zero] at this
  have h3 := chain_le (a := A) (g := fun k => √(wNormSq μ Ω (fibreProj k G)))
    (fun k => Real.sqrt_nonneg _) (fun k => Real.sqrt_nonneg _) hstep hlim
    (fun N => sum_sqrt_wNormSq_even_le hμ1 Ω hG hGc ha hGz N)
  have hE0 : 0 ≤ E := by
    have := sum_mul_wNormSq_fibreProj_le hμ1 Ω hG hGc ha hGz ∅
    simpa using this
  have hA3 : wNormSq μ Ω (modeXplus μ fibreProj 3 w) ≤ 3 / 10 * E := by
    rw [← Real.sqrt_mul (by norm_num)] at h3
    have := (Real.sqrt_le_sqrt_iff (by positivity)).1 h3
    linarith
  have hM3 : wNormSq μ Ω (modeXminus μ fibreProj 3 w) ≤ 81 / 80 * (3 / 10 * E) := by
    refine (modeEstimate_fibreProj hμ hΩo hΩc hK w hA 3 (by norm_num)).trans ?_
    have : psuConst 3 = 81 / 80 := by norm_num [psuConst]
    rw [this]; exact mul_le_mul_of_nonneg_left hA3 (by norm_num)
  have hG2 : wNormSq μ Ω (fibreProj 2 G) ≤ E / 6 := by
    have := sum_mul_wNormSq_fibreProj_le hμ1 Ω hG hGc ha hGz {2}
    simp only [Finset.sum_singleton, Nat.cast_ofNat] at this
    linarith
  have hG0 : wNormSq μ Ω (fibreProj 0 G) ≤ wNormSq μ Ω G :=
    wNormSq_fibreProj_le hμ.continuous Ω hG.continuous hGc ha hGz 0
  obtain ⟨c1, c2⟩ := hXm 3 (by norm_num)
  have h5 : wNormSq μ Ω (-modeXminus μ fibreProj 3 w) =
      wNormSq μ Ω (modeXminus μ fibreProj 3 w) := wNormSq_neg μ Ω _
  calc _ = wNormSq μ Ω fun p =>
        fibreProj 0 G p + (fibreProj 2 G + -modeXminus μ fibreProj 3 w) p :=
        wNormSq_congr_on hΩo.measurableSet hpt
    _ ≤ 2 * wNormSq μ Ω (fibreProj 0 G) +
        2 * wNormSq μ Ω (fibreProj 2 G + -modeXminus μ fibreProj 3 w) :=
        wNormSq_add_le hμ.continuous Ω (hGk 0) ((hGk 2).add c1.neg) (hGkc 0) ((hGkc 2).add c2.neg)
    _ ≤ 2 * wNormSq μ Ω (fibreProj 0 G) + 2 * (2 * wNormSq μ Ω (fibreProj 2 G) +
        2 * wNormSq μ Ω (-modeXminus μ fibreProj 3 w)) := by
        gcongr
        exact wNormSq_add_le hμ.continuous Ω (hGk 2) c1.neg (hGkc 2) c2.neg
    _ ≤ _ := by rw [h5]; linarith

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
