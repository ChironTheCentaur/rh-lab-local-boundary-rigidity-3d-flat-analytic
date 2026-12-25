/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityModes3D

/-!
# Homogeneous extension in the velocity (AH104, rung 1)

The Pestov identity lives on `Ω × ℝ³`, the ray transform on the unit sphere bundle. For a radial
profile `ψ` supported in `[a, b] ⊂ (0, ∞)` and `g : ℝ³ × ℝ³ → ℝ` put

  `homExt ψ g (x, ξ) = ψ(|ξ|) g(x, ξ/|ξ|)`.

It is as smooth as `g`, compactly supported when `g` is in `x`, and both `X` and `∇ᵥ` act on the
sphere factor only: `X (homExt ψ g)(x, ξ) = ψ(r) r (X g)(x, ξ/r)`, the same for `∇ᵥ`. Hence all
cone norms of `homExt ψ g` reduce to integrals over `Ω × S²`.

## Main results
* `geoX_homExt`, `vgrad_homExt`.
* `exists_source_bound`: `2‖G‖² + 2‖∇ᵥG‖² ≤ C ∫_Ω ∫_{S²} (j² + |∇ᵥ j|²)` for
  `G = homExt ψ (k · j)`, with `C` independent of `j`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-- `(x, ξ) ↦ (x, ξ/|ξ|)`. -/
def dirMap (q : P3) : P3 := (q.1, ‖q.2‖⁻¹ • q.2)

/-- `homExt ψ g (x, ξ) = ψ(|ξ|) g(x, ξ/|ξ|)`. -/
def homExt (ψ : ℝ → ℝ) (g : P3 → ℝ) (q : P3) : ℝ := ψ ‖q.2‖ * g (dirMap q)

lemma dirMap_smul_sphere (x : E3) {r : ℝ} (hr : 0 < r) (s : sphere (0 : E3) 1) :
    dirMap (x, r • (s : E3)) = (x, (s : E3)) := by
  simp [dirMap, norm_smul, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne']

lemma continuousAt_dirMap {q : P3} (hq : q.2 ≠ 0) : ContinuousAt dirMap q :=
  continuousAt_fst.prodMk
    ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_snd)

lemma contDiffAt_dirMap {n : WithTop ℕ∞} {q : P3} (hq : q.2 ≠ 0) : ContDiffAt ℝ n dirMap q :=
  contDiffAt_fst.prodMk
    (((contDiffAt_snd.norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_snd)

lemma homExt_eventually_zero {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hψ : ∀ r < a, ψ r = 0)
    (g : P3 → ℝ) {q : P3} (hq : q.2 = 0) : homExt ψ g =ᶠ[𝓝 q] fun _ => 0 := by
  have : ∀ᶠ p : P3 in 𝓝 q, ‖p.2‖ < a :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by simpa [hq] using ha)
  filter_upwards [this] with p hp
  simp [homExt, hψ _ hp]

lemma contDiff_homExt {n : ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) {a : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) {g : P3 → ℝ} (hg : ContDiff ℝ n g) : ContDiff ℝ n (homExt ψ g) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (homExt_eventually_zero ha hψ0 g hq)
  · exact (hψ.contDiffAt.comp q (contDiffAt_snd.norm ℝ hq)).mul
      (hg.contDiffAt.comp q (contDiffAt_dirMap hq))

lemma continuous_homExt {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) {g : P3 → ℝ} (hg : Continuous g) : Continuous (homExt ψ g) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · exact continuousAt_const.congr (homExt_eventually_zero ha hψ0 g hq).symm
  · exact (hψ.comp (continuous_norm.comp continuous_snd)).continuousAt.mul
      (hg.continuousAt.comp (continuousAt_dirMap hq))

lemma homExt_eq_zero_of_norm_lt {ψ : ℝ → ℝ} {a : ℝ} (hψ0 : ∀ r < a, ψ r = 0) (g : P3 → ℝ)
    (x ξ : E3) (hξ : ‖ξ‖ < a) : homExt ψ g (x, ξ) = 0 := by simp [homExt, hψ0 _ hξ]

lemma hasCompactSupport_homExt {ψ : ℝ → ℝ} {b : ℝ} (hψb : ∀ r, b < r → ψ r = 0) {g : P3 → ℝ}
    {M : ℝ} (hg : ∀ q : P3, M < ‖q.1‖ → g q = 0) : HasCompactSupport (homExt ψ g) := by
  refine HasCompactSupport.intro
    ((isCompact_closedBall (0 : E3) M).prod (isCompact_closedBall (0 : E3) b)) fun q hq => ?_
  rw [mem_prod, not_and_or] at hq
  rcases hq with h | h
  · have : g (dirMap q) = 0 := hg _ (by simpa [dirMap] using h)
    simp [homExt, this]
  · simp [homExt, hψb _ (by simpa using h)]

/-- Derivative of `ξ ↦ ξ/|ξ|` along a line. -/
lemma hasDerivAt_dir {ξ : E3} (hξ : ξ ≠ 0) (V : E3) :
    HasDerivAt (fun t : ℝ => ‖ξ + t • V‖⁻¹ • (ξ + t • V))
      (‖ξ‖⁻¹ • V - (‖ξ‖⁻¹ ^ 3 * inner ℝ ξ V) • ξ) 0 ∧
    HasDerivAt (fun t : ℝ => ‖ξ + t • V‖) (‖ξ‖⁻¹ * inner ℝ ξ V) 0 := by
  have hr : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hl : HasDerivAt (fun t : ℝ => ξ + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add ξ
  have h2 : HasDerivAt (fun t : ℝ => ‖ξ + t • V‖ ^ 2) (2 * inner ℝ ξ V) 0 := by
    simpa using hl.norm_sq
  have hn : HasDerivAt (fun t : ℝ => ‖ξ + t • V‖) (‖ξ‖⁻¹ * inner ℝ ξ V) 0 := by
    have h3 := h2.sqrt (by simpa using hr)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h3
    convert h3 using 1
    simp; field_simp
  refine ⟨?_, hn⟩
  have h4 := (hn.inv (by simpa using hr)).smul hl
  have e : ‖ξ‖⁻¹ • V - (‖ξ‖⁻¹ ^ 3 * inner ℝ ξ V) • ξ = ‖ξ + (0 : ℝ) • V‖⁻¹ • V +
      (-(‖ξ‖⁻¹ * inner ℝ ξ V) / ‖ξ + (0 : ℝ) • V‖ ^ 2) • (ξ + (0 : ℝ) • V) := by
    simp only [zero_smul, add_zero, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  rw [e]; exact h4

/-- Directional derivative of `homExt ψ g` in a direction tangent to the fibre sphere. -/
lemma fderiv_homExt {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {g : P3 → ℝ}
    (hg : Differentiable ℝ g) {q : P3} (hq : q.2 ≠ 0) (U : E3) {V : E3}
    (hV : inner ℝ q.2 V = 0) :
    fderiv ℝ (homExt ψ g) q (U, V) =
      ψ ‖q.2‖ * fderiv ℝ g (dirMap q) (U, ‖q.2‖⁻¹ • V) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_dir hq V
  rw [hV] at h1 h2
  simp only [mul_zero, zero_smul, sub_zero] at h1 h2
  have hx : HasDerivAt (fun t : ℝ => q.1 + t • U) U 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U).const_add q.1
  have hd : DifferentiableAt ℝ (homExt ψ g) q :=
    ((hψ _).comp q (differentiableAt_snd.norm ℝ hq)).mul
      ((hg _).comp q ((contDiffAt_dirMap (n := 1) hq).differentiableAt one_ne_zero))
  have hline : HasDerivAt (fun t : ℝ => q + t • (U, V)) (U, V) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (U, V)).const_add q
  have e1 : HasDerivAt (fun t : ℝ => homExt ψ g (q + t • (U, V)))
      (fderiv ℝ (homExt ψ g) q (U, V)) 0 := by
    have : HasFDerivAt (homExt ψ g) (fderiv ℝ (homExt ψ g) q) (q + (0 : ℝ) • (U, V)) := by
      simpa using hd.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have e2 : HasDerivAt (fun t : ℝ => homExt ψ g (q + t • (U, V)))
      (ψ ‖q.2‖ * fderiv ℝ g (dirMap q) (U, ‖q.2‖⁻¹ • V)) 0 := by
    have a1 : HasDerivAt (fun t : ℝ => ψ ‖q.2 + t • V‖) 0 0 := by
      have : HasDerivAt ψ (deriv ψ ‖q.2 + (0 : ℝ) • V‖) ‖q.2 + (0 : ℝ) • V‖ :=
        (hψ _).hasDerivAt
      have h3 := this.comp (0 : ℝ) h2
      rw [mul_zero] at h3; exact h3
    have a2 : HasDerivAt (fun t : ℝ => g (q.1 + t • U, ‖q.2 + t • V‖⁻¹ • (q.2 + t • V)))
        (fderiv ℝ g (dirMap q) (U, ‖q.2‖⁻¹ • V)) 0 := by
      have : HasFDerivAt g (fderiv ℝ g (dirMap q))
          (q.1 + (0 : ℝ) • U, ‖q.2 + (0 : ℝ) • V‖⁻¹ • (q.2 + (0 : ℝ) • V)) := by
        simpa [dirMap] using (hg (dirMap q)).hasFDerivAt
      exact this.comp_hasDerivAt (0 : ℝ) (hx.prodMk h1)
    have a3 := a1.mul a2
    simp only [zero_mul, zero_add, zero_smul, add_zero] at a3
    exact a3
  exact e1.unique e2

lemma dd_sum_eq_fderiv (u : P3 → ℝ) (q : P3) (c d : Fin 3 → ℝ) :
    ∑ i, c i * dd (ex i) u q + ∑ i, d i * dd (eξ i) u q =
      fderiv ℝ u q (WithLp.toLp 2 c, WithLp.toLp 2 d) := by
  have : ((WithLp.toLp 2 c, WithLp.toLp 2 d) : P3) = ∑ i, c i • ex i + ∑ i, d i • eξ i := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [Fin.sum_univ_three, ex, eξ]
  rw [this, map_add, map_sum, map_sum]
  simp [dd]

/-- `X (homExt ψ g)(x, ξ) = ψ(r) r (X g)(x, ξ/r)`. -/
lemma geoX_homExt (μ : E3 → ℝ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {g : P3 → ℝ}
    (hg : Differentiable ℝ g) {q : P3} (hq : q.2 ≠ 0) :
    geoX μ (homExt ψ g) q = ψ ‖q.2‖ * ‖q.2‖ * geoX μ g (dirMap q) := by
  have hr : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hn : ∑ i, q.2 i ^ 2 = ‖q.2‖ ^ 2 := nsq_eq_norm_sq q.2
  have hn1 : nsq (dirMap q).2 = 1 := by
    rw [nsq_eq_norm_sq, dirMap, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr, one_pow]
  simp only [geoX, sprayZ]
  rw [dd_sum_eq_fderiv _ _ (fun i => q.2 i), dd_sum_eq_fderiv _ _ (fun i => (dirMap q).2 i),
    fderiv_homExt hψ hg hq]
  · have : ((WithLp.toLp 2 (fun i => q.2 i), ‖q.2‖⁻¹ • WithLp.toLp 2 (fun j =>
        nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j)) : P3) =
        ‖q.2‖ • ((WithLp.toLp 2 (fun i => (dirMap q).2 i), WithLp.toLp 2 (fun j =>
        nsq (dirMap q).2 * dμ μ j (dirMap q).1 -
          dotμ μ (dirMap q).1 (dirMap q).2 * (dirMap q).2 j)) : P3) := by
      rw [hn1, nsq_eq_norm_sq]
      refine Prod.ext ?_ ?_ <;> ext i
      · simp [dirMap, hr]
      · simp only [dirMap, dotμ, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, Prod.smul_snd]
        field_simp
    rw [this, map_smul, show (dirMap q).1 = q.1 from rfl, smul_eq_mul]; ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotμ, nsq, Fin.sum_univ_three]
    ring

/-- `∇ᵥ (homExt ψ g)(x, ξ) = ψ(r) r (∇ᵥ g)(x, ξ/r)`. -/
lemma vgrad_homExt {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {g : P3 → ℝ}
    (hg : Differentiable ℝ g) {q : P3} (hq : q.2 ≠ 0) (i : Fin 3) :
    vgrad (homExt ψ g) q i = ψ ‖q.2‖ * ‖q.2‖ * vgrad g (dirMap q) i := by
  have hr : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have hn1 : nsq (dirMap q).2 = 1 := by
    rw [nsq_eq_norm_sq, dirMap, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr, one_pow]
  have key : ∀ (u : P3 → ℝ) (p : P3), vgrad u p i =
      fderiv ℝ u p (0, WithLp.toLp 2 fun j => (if j = i then nsq p.2 else 0) - p.2 j * p.2 i) := by
    intro u p
    have h0 : (0 : E3) = WithLp.toLp 2 fun _ => 0 := by ext; simp
    rw [h0, ← dd_sum_eq_fderiv]
    simp only [vgrad, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  rw [key, key, fderiv_homExt hψ hg hq]
  · have : ((0, ‖q.2‖⁻¹ • WithLp.toLp 2 (fun j =>
        (if j = i then nsq q.2 else 0) - q.2 j * q.2 i)) : P3) =
        ‖q.2‖ • ((0, WithLp.toLp 2 (fun j =>
        (if j = i then nsq (dirMap q).2 else 0) - (dirMap q).2 j * (dirMap q).2 i)) : P3) := by
      rw [hn1, nsq_eq_norm_sq]
      refine Prod.ext (by simp) ?_
      ext j
      by_cases h : j = i <;> simp only [dirMap, PiLp.smul_apply, smul_eq_mul, h, ite_true,
        ite_false, Prod.smul_snd] <;> field_simp
      ring
    rw [this, map_smul, smul_eq_mul]; ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nsq, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring

lemma inner_single_one (v : E3) (i : Fin 3) :
    inner ℝ v (EuclideanSpace.single i (1 : ℝ) : E3) = v i := by
  rw [EuclideanSpace.inner_single_right]; simp

/-- At a unit vector the full `ξ`-gradient of `ξ ↦ g(x, ξ/|ξ|)` is `∇ᵥ g`. -/
lemma norm_fderiv_dir_sq {g : P3 → ℝ} (hg : Differentiable ℝ g) (x : E3) {s : E3}
    (hs : ‖s‖ = 1) :
    ‖fderiv ℝ (fun ξ : E3 => g (x, ‖ξ‖⁻¹ • ξ)) s‖ ^ 2 = ∑ i, vgrad g (x, s) i ^ 2 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  set A := fderiv ℝ (fun ξ : E3 => g (x, ‖ξ‖⁻¹ • ξ)) s with hA
  have hd : DifferentiableAt ℝ (fun ξ : E3 => g (x, ‖ξ‖⁻¹ • ξ)) s :=
    (hg _).comp s ((differentiableAt_const x).prodMk
      (((differentiableAt_id.norm ℝ hs0).inv (norm_ne_zero_iff.2 hs0)).smul differentiableAt_id))
  have hAi : ∀ i, A (EuclideanSpace.single i 1) = vgrad g (x, s) i := by
    intro i
    obtain ⟨h1, -⟩ := hasDerivAt_dir hs0 (EuclideanSpace.single i (1 : ℝ))
    have hline : HasDerivAt (fun t : ℝ => s + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add s
    have e1 : HasDerivAt (fun t : ℝ => g (x, ‖s + t • EuclideanSpace.single i (1 : ℝ)‖⁻¹ •
        (s + t • EuclideanSpace.single i (1 : ℝ)))) (A (EuclideanSpace.single i 1)) 0 := by
      have : HasFDerivAt (fun ξ : E3 => g (x, ‖ξ‖⁻¹ • ξ)) A
          (s + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hd.hasFDerivAt
      exact this.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ => ((x, ‖s + t • EuclideanSpace.single i (1 : ℝ)‖⁻¹ •
        (s + t • EuclideanSpace.single i (1 : ℝ))) : P3)) (0, _) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk h1
    have h3 : HasFDerivAt g (fderiv ℝ g (x, s))
      (x, ‖s + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖⁻¹ •
        (s + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
      simpa [hs] using (hg (x, s)).hasFDerivAt
    rw [e1.unique (h3.comp_hasDerivAt (0 : ℝ) h2)]
    have h0 : (0 : E3) = WithLp.toLp 2 fun _ => 0 := by ext; simp
    have hv : ((0, ‖s‖⁻¹ • EuclideanSpace.single i (1 : ℝ) -
        (‖s‖⁻¹ ^ 3 * inner ℝ s (EuclideanSpace.single i (1 : ℝ))) • s) : P3) =
        (WithLp.toLp 2 fun _ => 0,
          WithLp.toLp 2 fun j => (if j = i then 1 else 0) - s i * s j) := by
      refine Prod.ext h0 ?_
      ext j
      rw [inner_single_one]
      simp [hs, PiLp.single_apply]
    rw [hv, ← dd_sum_eq_fderiv]
    have hn : nsq s = 1 := by rw [nsq_eq_norm_sq, hs, one_pow]
    simp only [vgrad, hn, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add,
      Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hnorm : ‖A‖ = ‖(InnerProductSpace.toDual ℝ E3).symm A‖ := by simp
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hAi, Real.norm_eq_abs, sq_abs]
  congr 1
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i (1 : ℝ))
    (y := A)
  rw [← this]; exact (inner_single_one _ i).symm

/-! ### Cone integrals of homogeneous extensions -/

/-- `j² + |∇ᵥ j|²`. -/
def dirEnergy (g : P3 → ℝ) (q : P3) : ℝ := g q ^ 2 + ∑ i, vgrad g q i ^ 2

lemma dirEnergy_nonneg (g : P3 → ℝ) (q : P3) : 0 ≤ dirEnergy g q :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma continuous_dirEnergy {g : P3 → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (dirEnergy g) :=
  (hg.continuous.pow 2).add (continuous_finsetSum _ fun i _ => (continuous_vgrad hg i).pow 2)

lemma integrableOn_homExt {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) (hψb : ∀ r, b < r → ψ r = 0) {g : P3 → ℝ} (hg : Continuous g)
    {Ω : Set E3} (hΩ : MeasurableSet Ω) {R : ℝ} (hΩR : Ω ⊆ closedBall 0 R) :
    IntegrableOn (homExt ψ g) (Ω ×ˢ univ) := by
  have h1 : IntegrableOn (homExt ψ g) (closedBall (0 : E3) R ×ˢ closedBall (0 : E3) b) :=
    (continuous_homExt hψ ha hψ0 hg).continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine (h1.mono_set (prod_mono hΩR subset_rfl)).of_forall_sdiff_eq_zero
    (hΩ.prod MeasurableSet.univ) fun q hq => ?_
  have : b < ‖q.2‖ := by
    by_contra h
    exact hq.2 ⟨hq.1.1, by simpa using h⟩
  simp [homExt, hψb _ this]

/-- Polar integration of a homogeneous extension over `Ω × ℝ³`. -/
lemma setIntegral_homExt {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) (hψb : ∀ r, b < r → ψ r = 0) {g : P3 → ℝ} (hg : Continuous g)
    {Ω : Set E3} (hΩ : MeasurableSet Ω) {R : ℝ} (hΩR : Ω ⊆ closedBall 0 R) :
    ∫ q in Ω ×ˢ univ, homExt ψ g q =
      (∫ r in Ioi (0 : ℝ), r ^ 2 * ψ r) * ∫ x in Ω, ∫ s, g (x, (s : E3)) ∂sphMeas := by
  have h := integrableOn_homExt hψ ha hψ0 hψb hg hΩ hΩR
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod _ h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Measure.restrict_univ, homExt, dirMap]
  rw [integral_radial_mul_angular ψ (fun ξ => g (x, ξ)), mul_comm]

/-- **Source bound.** For `G = homExt ψ (k · j)` with `k` fixed and vanishing off `Ω`, the source
terms of `wNormSq_quad_add_mode_one_le` are controlled by the sphere-bundle `H¹`-in-`ξ` norm of
`j`, with a constant that does not depend on `j`. -/
theorem exists_source_bound {μ : E3 → ℝ} (hμ : Continuous μ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {a b : ℝ} (ha : 0 < a) (hψ0 : ∀ r < a, ψ r = 0) (hψb : ∀ r, b < r → ψ r = 0)
    {Ω : Set E3} (hΩ : IsOpen Ω) {R : ℝ} (hΩR : Ω ⊆ closedBall 0 R) {k : P3 → ℝ}
    (hk : ContDiff ℝ 1 k) (hk0 : ∀ q : P3, q.1 ∉ Ω → k q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : P3 → ℝ, ContDiff ℝ 1 j →
      2 * wNormSq μ Ω (homExt ψ fun q => k q * j q) +
        2 * vEnergy (fun x => Real.exp (3 * μ x)) 0 (homExt ψ fun q => k q * j q)
          (homExt ψ fun q => k q * j q) ≤
        C * ∫ x in Ω, ∫ s, dirEnergy j (x, (s : E3)) ∂sphMeas := by
  -- bounds on the compact set `closedBall 0 R × sphere`
  have hcpt : IsCompact (closedBall (0 : E3) R ×ˢ sphere (0 : E3) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨M1, hM1⟩ := hcpt.exists_bound_of_continuousOn (continuous_dirEnergy hk).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul hμ : Continuous fun x => 3 * μ x)).continuousOn
  set M := max M1 0 with hM
  set N := max M2 0 with hN
  set c := ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ 2 * ψ r ^ 2) with hc
  have hc0 : 0 ≤ c := by
    refine setIntegral_nonneg measurableSet_Ioi fun r _ => by positivity
  refine ⟨N * (4 * M) * c, by positivity, fun j hj => ?_⟩
  set G := homExt ψ fun q => k q * j q with hG
  have hkj : ContDiff ℝ 1 fun q => k q * j q := hk.mul hj
  have hGd : ContDiff ℝ 1 G := by
    have := contDiff_homExt (n := 1) (by exact_mod_cast hψ) ha hψ0 (by exact_mod_cast hkj)
    exact_mod_cast this
  have hGz : ∀ q : P3, q.1 ∉ Ω → G q = 0 := fun q hq => by
    simp [hG, homExt, dirMap, hk0 _ (show (q.1, ‖q.2‖⁻¹ • q.2).1 ∉ Ω from hq)]
  have hGc : HasCompactSupport G := hasCompactSupport_homExt hψb (M := R) fun q hq => by
    rw [hk0 q fun h => ?_, zero_mul]
    have := hΩR h
    simp at this; linarith
  have hGt : ∀ q : P3, q.1 ∉ Ω → ∀ i, vgrad G q i = 0 := by
    intro q hq i
    by_cases hq2 : q.2 = 0
    · simp [vgrad, hq2, nsq]
    rw [hG, vgrad_homExt (hψ.differentiable one_ne_zero) (hkj.differentiable one_ne_zero) hq2]
    -- the fibre derivative of a function vanishing on the whole fibre is zero
    have hz : ∀ e : Fin 3, dd (eξ e) (fun q => k q * j q) (dirMap q) = 0 := by
      intro e
      have hd := (hkj.differentiable one_ne_zero (dirMap q)).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => dirMap q + t • eξ e) (eξ e) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eξ e)).const_add (dirMap q)
      have h1 := (show HasFDerivAt (fun q => k q * j q)
        (fderiv ℝ (fun q => k q * j q) (dirMap q)) (dirMap q + (0 : ℝ) • eξ e) by
          simpa using hd).comp_hasDerivAt (0 : ℝ) hl
      have h2 : ((fun q => k q * j q) ∘ fun t : ℝ => dirMap q + t • eξ e) = fun _ => 0 := by
        funext t
        have : (dirMap q + t • eξ e).1 = q.1 := by simp [dirMap, eξ]
        simp [hk0 _ (this ▸ hq)]
      rw [h2] at h1
      exact h1.unique (hasDerivAt_const _ _)
    simp [vgrad, hz]
  -- pointwise bound over `Ω`
  have hpt : ∀ q ∈ Ω ×ˢ (univ : Set E3),
      2 * (Real.exp (3 * μ q.1) * nsq q.2 * G q ^ 2) +
        2 * (Real.exp (3 * μ q.1) * nsq q.2 ^ 0 * ∑ i, vgrad G q i * vgrad G q i) ≤
      N * (4 * M) * homExt (fun r => r ^ 2 * ψ r ^ 2) (dirEnergy j) q := by
    intro q hq
    by_cases hq2 : q.2 = 0
    · have : G q = 0 := by simp [hG, homExt, hq2, hψ0 0 ha]
      simp [this, vgrad, hq2, nsq, homExt]
    have hu : ‖(dirMap q).2‖ = 1 := by
      simp [dirMap, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq2)]
    have hR : (dirMap q).1 ∈ closedBall (0 : E3) R := hΩR hq.1
    have b1 : dirEnergy k (dirMap q) ≤ M := (le_abs_self _).trans
      ((hM1 _ ⟨hR, by simpa using hu⟩).trans (le_max_left _ _))
    have b2 : Real.exp (3 * μ q.1) ≤ N := (le_abs_self _).trans
      ((hM2 _ hR).trans (le_max_left _ _))
    have hv : ∀ i, vgrad (fun q => k q * j q) (dirMap q) i =
        k (dirMap q) * vgrad j (dirMap q) i + j (dirMap q) * vgrad k (dirMap q) i := by
      intro i
      have hd : ∀ e, dd (eξ e) (fun q => k q * j q) (dirMap q) =
          k (dirMap q) * dd (eξ e) j (dirMap q) + j (dirMap q) * dd (eξ e) k (dirMap q) := by
        intro e
        have := fderiv_fun_mul (hk.differentiable one_ne_zero (dirMap q))
          (hj.differentiable one_ne_zero (dirMap q))
        simp [dd, this]
      simp only [vgrad, hd, Fin.sum_univ_three]; ring
    have e1 : 2 * (Real.exp (3 * μ q.1) * nsq q.2 * G q ^ 2) +
        2 * (Real.exp (3 * μ q.1) * nsq q.2 ^ 0 * ∑ i, vgrad G q i * vgrad G q i) =
        Real.exp (3 * μ q.1) * (2 * ((‖q.2‖ ^ 2 * ψ ‖q.2‖ ^ 2) *
          ((k (dirMap q) * j (dirMap q)) ^ 2 + ∑ i, (k (dirMap q) * vgrad j (dirMap q) i +
            j (dirMap q) * vgrad k (dirMap q) i) ^ 2))) := by
      have e2 : ∀ i, vgrad G q i = ψ ‖q.2‖ * ‖q.2‖ * (k (dirMap q) * vgrad j (dirMap q) i +
          j (dirMap q) * vgrad k (dirMap q) i) := fun i => by
        rw [hG, vgrad_homExt (hψ.differentiable one_ne_zero) (hkj.differentiable one_ne_zero) hq2,
          hv]
      have hGe : G q = ψ ‖q.2‖ * (k (dirMap q) * j (dirMap q)) := rfl
      simp only [e2, hGe, nsq_eq_norm_sq, Fin.sum_univ_three]; ring
    rw [e1]
    have hw0 : 0 ≤ ‖q.2‖ ^ 2 * ψ ‖q.2‖ ^ 2 := by positivity
    have b3 : (k (dirMap q) * j (dirMap q)) ^ 2 + ∑ i, (k (dirMap q) * vgrad j (dirMap q) i +
        j (dirMap q) * vgrad k (dirMap q) i) ^ 2 ≤
        2 * (dirEnergy k (dirMap q) * dirEnergy j (dirMap q)) := by
      simp only [dirEnergy, Fin.sum_univ_three]
      set K := k (dirMap q); set J := j (dirMap q)
      have t : ∀ x y : ℝ, (K * x + J * y) ^ 2 ≤ 2 * (K ^ 2 * x ^ 2) + 2 * (J ^ 2 * y ^ 2) :=
        fun x y => by nlinarith [sq_nonneg (K * x - J * y)]
      have t0 := t (vgrad j (dirMap q) 0) (vgrad k (dirMap q) 0)
      have t1 := t (vgrad j (dirMap q) 1) (vgrad k (dirMap q) 1)
      have t2 := t (vgrad j (dirMap q) 2) (vgrad k (dirMap q) 2)
      have p : 0 ≤ (vgrad k (dirMap q) 0 ^ 2 + vgrad k (dirMap q) 1 ^ 2 +
        vgrad k (dirMap q) 2 ^ 2) * (vgrad j (dirMap q) 0 ^ 2 + vgrad j (dirMap q) 1 ^ 2 +
        vgrad j (dirMap q) 2 ^ 2) := by positivity
      nlinarith [sq_nonneg (K * J)]
    have hj0 := dirEnergy_nonneg j (dirMap q)
    have b4 : dirEnergy k (dirMap q) * dirEnergy j (dirMap q) ≤ M * dirEnergy j (dirMap q) :=
      mul_le_mul_of_nonneg_right b1 hj0
    have hM0 : 0 ≤ M := le_max_right _ _
    calc _ ≤ Real.exp (3 * μ q.1) * (2 * ((‖q.2‖ ^ 2 * ψ ‖q.2‖ ^ 2) *
            (2 * (M * dirEnergy j (dirMap q))))) := by gcongr; linarith
      _ ≤ N * (2 * ((‖q.2‖ ^ 2 * ψ ‖q.2‖ ^ 2) * (2 * (M * dirEnergy j (dirMap q))))) := by
          gcongr
      _ = _ := by simp only [homExt]; ring
  -- integrate
  have i1 : Integrable fun q : P3 => Real.exp (3 * μ q.1) * nsq q.2 * G q ^ 2 :=
    ((continuous_wWeight hμ).mul (hGd.continuous.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_sq hGc)
  have i2 : Integrable fun q : P3 =>
      Real.exp (3 * μ q.1) * nsq q.2 ^ 0 * ∑ i, vgrad G q i * vgrad G q i :=
    integrable_vEnergy (w := fun x => Real.exp (3 * μ x)) (by fun_prop) 0 hGd hGc hGd
  have e2 : vEnergy (fun x => Real.exp (3 * μ x)) 0 G G = ∫ q in Ω ×ˢ univ,
      Real.exp (3 * μ q.1) * nsq q.2 ^ 0 * ∑ i, vgrad G q i * vgrad G q i := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    have : q.1 ∉ Ω := fun h => hq ⟨h, mem_univ _⟩
    simp [hGt q this]
  have hψ2 : Continuous fun r : ℝ => r ^ 2 * ψ r ^ 2 :=
    (continuous_pow 2).mul (hψ.continuous.pow 2)
  have z0 : ∀ r < a, r ^ 2 * ψ r ^ 2 = 0 := fun r hr => by simp [hψ0 r hr]
  have zb : ∀ r, b < r → r ^ 2 * ψ r ^ 2 = 0 := fun r hr => by simp [hψb r hr]
  rw [e2, wNormSq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.integrableOn.const_mul 2) (i2.integrableOn.const_mul 2), mul_assoc,
    ← setIntegral_homExt hψ2 ha z0 zb (continuous_dirEnergy hj) hΩ.measurableSet hΩR,
    ← integral_const_mul]
  exact setIntegral_mono_on ((i1.integrableOn.const_mul 2).add (i2.integrableOn.const_mul 2))
    ((integrableOn_homExt hψ2 ha z0 zb (continuous_dirEnergy hj) hΩ.measurableSet hΩR).const_mul _)
    (hΩ.measurableSet.prod MeasurableSet.univ) hpt

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
