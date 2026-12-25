/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovCovector3D
public import MathlibExt.Analysis.Scattering.CurvedPestovHomogeneous3D
public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityModes3D
public import MathlibExt.Analysis.Scattering.CurvedPestovStabilityTransport3D

/-!
# Quantitative stability of the curved 3D tensor ray transform (AH104, rung 1)

For a conformal metric `g₀ = e^{2μ}δ` on `ℝ³` with non-positive sectional curvature and a bounded
convex domain `Ω = {h < 0}` foliated by strictly convex level sets, the geodesic ray transform
`I` controls a symmetric 2-tensor `f` up to a potential part `dˢW` with `W = 0` on `∂Ω`:

  `∫_Ω e^{-μ} |f − dˢW|² ≤ C ∫_Ω ∫_{S²} (|I f(x, s)|² + |∇_s I f(x, s)|²) ds dx`,

with one constant `C` for all `C³` tensors supported in a fixed compact subset of `Ω`.

The right side is an `H¹`-in-direction norm of `I f` over the *interior* sphere bundle. The
statement does not cover tensors that are non-zero at the boundary, nor domains (such as a cube
in the flat metric) whose boundary is not strictly convex.

## Main results
* `exists_tensor_stability`: the estimate.
* `exists_solenoidal_stability`: the same bound for the solenoidal part of `f`.
* `exists_eq_symDeriv_of_rayTensor_eq_zero`: `I f = 0` gives `f = dˢW` on `Ω`.
* `exists_tensor_stability_flat`, `exists_tensor_stability_tilt`: balls in the flat metric and in
  `e^{2ε x₀}δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovStability3D

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (geoX_congr)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation tilt contDiff_tilt
  ballDefining contDiff_ballDefining ball_eq_ballDefining convexFoliation_flat
  convexFoliation_tilt curvForm_tilt_nonpos)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (StrictlyConvexOver
  strictlyConvexOver_flat strictlyConvexOver_tilt)
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D (symDeriv conformalChristoffel)

noncomputable section

local notation "P3" => CurvedPestovTensorTomography3D.Phase 3
local notation "E3" => CurvedPestovTensorTomography3D.Ed 3

/-- `X` of a homogeneous extension, including at `ξ = 0`. -/
lemma geoX_homExt_eq (μ : E3 → ℝ) {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {a : ℝ} (ha : 0 < a)
    (hψ0 : ∀ r < a, ψ r = 0) {g : P3 → ℝ} (hg : Differentiable ℝ g) (q : P3) :
    geoX μ (homExt ψ g) q = homExt (fun r => ψ r * r) (geoX μ g) q := by
  by_cases hq : q.2 = 0
  · have h0 : homExt (fun r => ψ r * r) (geoX μ g) q = 0 := by simp [homExt, hq]
    rw [h0, geoX_congr (homExt_eventually_zero ha hψ0 g hq)]
    simp [geoX, sprayZ, dd]
  · rw [geoX_homExt μ hψ hg hq]; rfl

lemma symDeriv_symm (μ : E3 → ℝ) (W : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) :
    symDeriv μ W i j x = symDeriv μ W j i x := by
  simp only [symDeriv]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conformalChristoffel, eq_comm (a := i) (b := j)]
    ring

lemma continuous_symDeriv {μ : E3 → ℝ} (hμ : ContDiff ℝ 1 μ) {W : Fin 3 → E3 → ℝ}
    (hW : ∀ k, ContDiff ℝ 1 (W k)) (i j : Fin 3) : Continuous (symDeriv μ W i j) := by
  have hd : ∀ l, Continuous (dμ μ l) := fun l => by
    unfold dμ
    exact (hμ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : ∀ k, Continuous (conformalChristoffel μ k i j) := fun k => by
    unfold conformalChristoffel
    refine Continuous.sub (Continuous.add ?_ ?_) ?_ <;> split_ifs <;>
      first | exact hd _ | exact continuous_const
  unfold symDeriv
  refine Continuous.sub (Continuous.div_const (Continuous.add ?_ ?_) _)
    (continuous_finsetSum _ fun k _ => (hc k).mul (hW k).continuous)
  · exact ((hW j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  · exact ((hW i).continuous_fderiv one_ne_zero).clm_apply continuous_const

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

/-- **Quantitative stability of the geodesic ray transform on symmetric 2-tensors, `K ≤ 0`.**
`Ω = {h < 0}` is open, convex and contained in `closedBall 0 R`, with `h` a convex foliation that is
strictly convex along geodesics over `closure Ω`. For each compact `K ⊆ Ω` there is one constant
`C` such that every symmetric `C³` tensor `f` supported in `K` is, up to `dˢW` with `W ∈ C³` and
`W = 0` on `∂Ω`, bounded in `L²(Ω)` by the ray transform and its derivative in the direction. -/
theorem exists_tensor_stability
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
        ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 ≤
          C * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas := by
  have hμ3 : ContDiff ℝ 3 μ := by
    exact_mod_cast hμ.of_le (m := ((3 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  have hμd : Differentiable ℝ μ := hμ3.differentiable (by norm_num)
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  obtain ⟨k, hk, hk0, hT⟩ := exists_transport_with_source hμ hR hh hfol hΩ hΩR hsc hKc hKΩ
  -- radial profile
  let ψb : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ : ℝ → ℝ := fun t => ψb t with hψdef
  have hψ : ContDiff ℝ 3 ψ := ψb.contDiff
  have hψ1 : ψ 1 = 1 := ψb.one_of_mem_closedBall (by simp [ψb])
  have hψ0 : ∀ r < (1 / 2 : ℝ), ψ r = 0 := fun r hr => ψb.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; simp only [ψb]; linarith)
  have hψb : ∀ r, (3 / 2 : ℝ) < r → ψ r = 0 := fun r hr => ψb.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; simp only [ψb]; linarith)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set χ : ℝ → ℝ := fun r => ψ r * r with hχdef
  have hχ : ContDiff ℝ 3 χ := hψ.mul contDiff_id
  have hχ0 : ∀ r < (1 / 2 : ℝ), χ r = 0 := fun r hr => by simp [hχdef, hψ0 r hr]
  have hχb : ∀ r, (3 / 2 : ℝ) < r → χ r = 0 := fun r hr => by simp [hχdef, hψb r hr]
  obtain ⟨C, hC0, hC⟩ := exists_source_bound hμ.continuous (hχ.of_le (by norm_num)) ha hχ0 hχb
    hΩo hΩR (hk.of_le (by norm_num)) hk0
  obtain ⟨c, hc, hlow⟩ := exists_wNormSq_lower_bound hψ.continuous ha hψ0 hψb hψ1
  refine ⟨C / c, by positivity, fun f hf hfs hfK => ?_⟩
  obtain ⟨g, j, hg, hj, hgR, hg0, hjI, hXg⟩ := hT f hf hfK
  set w : P3 → ℝ := homExt ψ g with hw
  set G : P3 → ℝ := homExt χ fun q => k q * j q with hG
  have hwC : ContDiff ℝ 3 w := by
    have := contDiff_homExt (n := 3) (by exact_mod_cast hψ) ha hψ0 (g := g) (by exact_mod_cast hg)
    exact_mod_cast this
  have hGC : ContDiff ℝ 3 G := by
    have := contDiff_homExt (n := 3) (by exact_mod_cast hχ) ha hχ0 (g := fun q => k q * j q)
      (by exact_mod_cast hk.mul hj)
    exact_mod_cast this
  have hA : PestovAdmissible Ω w := by
    refine ⟨hwC, hasCompactSupport_homExt hψb hgR, ?_, 1 / 2, ha,
      fun x ξ hξ => homExt_eq_zero_of_norm_lt hψ0 g x ξ hξ⟩
    intro x hx ξ
    by_cases hξ : ξ = 0
    · exact homExt_eq_zero_of_norm_lt hψ0 g x ξ (by simp [hξ])
    · have : g (x, ‖ξ‖⁻¹ • ξ) = 0 := hg0 x hx _ (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)])
      simp [hw, homExt, dirMap, this]
  have hGc : HasCompactSupport G := hasCompactSupport_homExt hχb (M := R) fun q hq => by
    rw [hk0 q fun h => by have := hΩR h; simp at this; linarith, zero_mul]
  have hA1 := pestovAdmissible_fibreProj hA 1
  set W := modeCovector μ w with hWdef
  have hWC : ∀ l, ContDiff ℝ 3 (W l) := fun l => by
    have := contDiff_modeCovector (n := 3) (by exact_mod_cast hμ3) (w := w)
      (by exact_mod_cast hA1.1) l
    exact_mod_cast this
  have hWd : ∀ l, Differentiable ℝ (W l) := fun l => (hWC l).differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  -- the quadratic right-hand side
  have hsph : ∀ q : P3, q.2 ≠ 0 → ‖(dirMap q).2‖ = 1 := fun q hq => by
    simp [dirMap, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  have hGX : ∀ q : P3, q.1 ∈ Ω → G q - geoX μ w q =
      homExt χ (fun p => Real.exp (-μ p.1) ^ 2 * quadForm (fun i j => f i j p.1) p.2) q := by
    intro q hq
    rw [hw, geoX_homExt_eq μ hψd ha hψ0 hgd q]
    by_cases hξ : q.2 = 0
    · simp [hG, homExt, hξ, hχ0 0 ha]
    · have := hXg q.1 hq _ (hsph q hξ)
      simp only [hG, homExt]
      rw [show geoX μ g (dirMap q) = geoX μ g (q.1, (dirMap q).2) from rfl, this]
      simp only [quadForm, dirMap, hχdef]
      ring
  have hX1 : ∀ q : P3, geoX μ (fibreProj 1 w) q = -homExt χ
      (fun p => Real.exp (-μ p.1) ^ 2 * quadForm (fun i j => symDeriv μ W i j p.1) p.2) q := by
    intro q
    have hcd : Differentiable ℝ (covecFn μ W) := by
      have := contDiff_covecFn (n := 3) (by exact_mod_cast hμ3) (W := W)
        (fun l => by exact_mod_cast hWC l)
      exact this.differentiable (by norm_num)
    rw [hw, fibreProj_one_homExt μ hψ1 (hψ0 0 ha) g, ← hw, ← hWdef,
      geoX_homExt_eq μ hψd ha hψ0 hcd q]
    simp only [homExt, geoX_covecFn hμd hWd, hχdef]
    ring
  have hFQ : IsFibreQuad (fun p => G p - geoX μ w p) Ω := by
    intro x hx r hr
    refine ⟨fun i j => χ r * (Real.exp (-μ x) ^ 2 * (r⁻¹ ^ 2 * f i j x)), fun ξ hξ => ?_⟩
    simp only [hGX (x, ξ) hx, homExt, dirMap, quadForm, hξ, Finset.mul_sum, PiLp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hmain := wNormSq_quad_add_mode_one_le hμ3 hK hΩo hΩc hA (hGC.of_le (by norm_num)) hGc ha
    (fun x ξ hξ => homExt_eq_zero_of_norm_lt hχ0 _ x ξ hξ) hFQ
  have hl := hlow μ hμ.continuous Ω hΩo R hΩR (fun i j x => f i j x - symDeriv μ W i j x)
    (fun i j => (hf i j).continuous.sub (continuous_symDeriv (hμ3.of_le (by norm_num))
      (fun l => (hWC l).of_le (by norm_num)) i j))
    (fun i j x => by simp only [hfs i j x, symDeriv_symm μ W i j x])
    (fun p => G p - geoX μ w p + geoX μ (fibreProj 1 w) p) (fun q hq => by
      simp only [hGX q hq.1, hX1 q, homExt, quadForm, sub_mul, Finset.sum_sub_distrib]
      ring)
  refine ⟨W, hWC, fun l x hx => ?_, ?_⟩
  · simp [hWdef, modeCovector, hA1.2.2.1 x hx]
  have hdir : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → dirEnergy j (x, s) =
      rayTensor hμ hR f x s ^ 2 + ‖fderiv ℝ (rayTensor hμ hR f x) s‖ ^ 2 := by
    intro x hx s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hev : (fun ξ : E3 => j (x, ‖ξ‖⁻¹ • ξ)) =ᶠ[𝓝 s] rayTensor hμ hR f x := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with ξ hξ using hjI x hx ξ hξ
    rw [← hev.fderiv_eq, norm_fderiv_dir_sq (hj.differentiable (by norm_num)) x hs,
      ← hjI x hx s hs0, hs]
    simp [dirEnergy]
  have hint : ∫ x in Ω, ∫ s, dirEnergy j (x, (s : E3)) ∂sphMeas =
      ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
        ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
    setIntegral_congr_fun hΩo.measurableSet fun x hx =>
      integral_congr_ae (Eventually.of_forall fun s => hdir x hx s (by simp))
  rw [← hint, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  exact hl.trans (hmain.trans (hC j (hj.of_le (by norm_num))))

lemma symDeriv_sub {μ : E3 → ℝ} {V W : Fin 3 → E3 → ℝ} (hV : ∀ k, Differentiable ℝ (V k))
    (hW : ∀ k, Differentiable ℝ (W k)) (i j : Fin 3) (x : E3) :
    symDeriv μ (fun k y => V k y - W k y) i j x = symDeriv μ V i j x - symDeriv μ W i j x := by
  have h : ∀ k, fderiv ℝ (fun y => V k y - W k y) x = fderiv ℝ (V k) x - fderiv ℝ (W k) x :=
    fun k => fderiv_fun_sub (hV k x) (hW k x)
  simp only [symDeriv, h, sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma setIntegral_expand {Ω : Set E3} {A B D F : E3 → ℝ} (hA : IntegrableOn A Ω)
    (hB : IntegrableOn B Ω) (hD : IntegrableOn D Ω) (hF : ∀ x, F x = A x + 2 * B x + D x) :
    ∫ x in Ω, F x = (∫ x in Ω, A x) + 2 * (∫ x in Ω, B x) + ∫ x in Ω, D x := by
  have hB2 : IntegrableOn (fun x => 2 * B x) Ω := hB.const_mul 2
  have hAB : IntegrableOn (fun x => A x + 2 * B x) Ω := hA.add hB2
  simp only [hF]
  rw [integral_add hAB hD, integral_add hA hB2, integral_const_mul]

/-- **Stability for the solenoidal part.** In the setting of `exists_tensor_stability`, write
`f = p + dˢV` on `Ω` with `V ∈ C³`, `V = 0` on `∂Ω`, and `p = f − dˢV` orthogonal, in the `L²`
product `∫ e^{-μ} Σ aᵢⱼ bᵢⱼ` of the metric `e^{2μ}δ`, to every `dˢU` with `U ∈ C³`, `U = 0` on `∂Ω`.
Then `‖p‖²_{L²} ≤ C ‖I f‖²`. The existence of such a decomposition is a hypothesis here, not a
conclusion; `V = 0` is the case of a solenoidal `f`. -/
theorem exists_solenoidal_stability
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∀ V : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (V k)) → (∀ k, ∀ x ∈ frontier Ω, V k x = 0) →
        (∀ U : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (U k)) → (∀ k, ∀ x ∈ frontier Ω, U k x = 0) →
          ∫ x in Ω, Real.exp (-μ x) *
            ∑ i, ∑ j, (f i j x - symDeriv μ V i j x) * symDeriv μ U i j x = 0) →
        ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ V i j x) ^ 2 ≤
          C * ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas := by
  obtain ⟨C, hC0, hC⟩ := exists_tensor_stability hμ hR hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  refine ⟨C, hC0, fun f hf hfs hfK V hV hV0 horth => ?_⟩
  obtain ⟨W, hWC, hW0, hle⟩ := hC f hf hfs hfK
  refine le_trans ?_ hle
  have hμ1 : ContDiff ℝ 1 μ := by
    exact_mod_cast hμ.of_le (m := ((1 : ℕ) : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)
  have hUC : ∀ k, ContDiff ℝ 3 fun y => V k y - W k y := fun k => (hV k).sub (hWC k)
  have ho := horth (fun k y => V k y - W k y) hUC fun k x hx => by
    simp [hV0 k x hx, hW0 k x hx]
  have cp : ∀ i j, Continuous fun x => f i j x - symDeriv μ V i j x := fun i j =>
    (hf i j).continuous.sub (continuous_symDeriv hμ1 (fun l => (hV l).of_le (by norm_num)) i j)
  have cu : ∀ i j, Continuous (symDeriv μ (fun k y => V k y - W k y) i j) := fun i j =>
    continuous_symDeriv hμ1 (fun l => (hUC l).of_le (by norm_num)) i j
  have ce : Continuous fun x => Real.exp (-μ x) := Real.continuous_exp.comp hμ1.continuous.neg
  have hio : ∀ {F : E3 → ℝ}, Continuous F → IntegrableOn F Ω := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR
  have i1 := hio (ce.mul (continuous_finsetSum _ fun i (_ : i ∈ Finset.univ) =>
    continuous_finsetSum _ fun j (_ : j ∈ Finset.univ) => (cp i j).pow 2))
  have i2 := hio (ce.mul (continuous_finsetSum _ fun i (_ : i ∈ Finset.univ) =>
    continuous_finsetSum _ fun j (_ : j ∈ Finset.univ) => (cp i j).mul (cu i j)))
  have i3 := hio (ce.mul (continuous_finsetSum _ fun i (_ : i ∈ Finset.univ) =>
    continuous_finsetSum _ fun j (_ : j ∈ Finset.univ) => (cu i j).pow 2))
  have hexp : ∀ x, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 =
      Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ V i j x) ^ 2 +
      2 * (Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ V i j x) *
        symDeriv μ (fun k y => V k y - W k y) i j x) +
      Real.exp (-μ x) * ∑ i, ∑ j, symDeriv μ (fun k y => V k y - W k y) i j x ^ 2 := fun x => by
    simp only [symDeriv_sub (fun k => (hV k).differentiable (by norm_num))
      (fun k => (hWC k).differentiable (by norm_num)), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 =
      (∫ x in Ω, Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ V i j x) ^ 2) +
      ∫ x in Ω, Real.exp (-μ x) *
        ∑ i, ∑ j, symDeriv μ (fun k y => V k y - W k y) i j x ^ 2 := by
    rw [setIntegral_expand i1 i2 i3 hexp]
    have ho' := ho
    simp only [Pi.mul_apply] at ho' ⊢
    rw [ho', mul_zero, add_zero]
    rfl
  rw [hsum]
  have : 0 ≤ ∫ x in Ω, Real.exp (-μ x) *
      ∑ i, ∑ j, symDeriv μ (fun k y => V k y - W k y) i j x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  linarith

/-- **Injectivity up to gauge, recovered from the estimate**: if `I f` vanishes over `Ω`, then
`f = dˢW` on `Ω` with `W = 0` on `∂Ω`. -/
theorem exists_eq_symDeriv_of_rayTensor_eq_zero
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K)
    (hI : ∀ x ∈ Ω, ∀ ξ : E3, ξ ≠ 0 → rayTensor hμ hR f x ξ = 0) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  obtain ⟨C, -, hC⟩ := exists_tensor_stability hμ hR hK hh hfol hΩ hΩc hΩR hsc hKc hKΩ
  obtain ⟨W, hWC, hW0, hle⟩ := hC f hf hfs hfK
  refine ⟨W, hWC, hW0, ?_⟩
  have hΩo : IsOpen Ω := by rw [hΩ]; exact isOpen_lt hh.continuous continuous_const
  have hr : ∫ x in Ω, ∫ s, (rayTensor hμ hR f x (s : E3) ^ 2 +
      ‖fderiv ℝ (rayTensor hμ hR f x) (s : E3)‖ ^ 2) ∂sphMeas = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
    have hs0 : (s : E3) ≠ 0 := by
      intro h0; have := norm_eq_of_mem_sphere s; simp [h0] at this
    have hev : rayTensor hμ hR f x =ᶠ[𝓝 (s : E3)] fun _ => 0 := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with ξ hξ using hI x hx ξ hξ
    simp [hev.fderiv_eq, hI x hx _ hs0]
  rw [hr, mul_zero] at hle
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by exact_mod_cast le_top)
  have hcont : Continuous fun x => Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 :=
    (Real.continuous_exp.comp hμ1.continuous.neg).mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hf i j).continuous.sub
        (continuous_symDeriv hμ1 (fun l => (hWC l).of_le (by norm_num)) i j)).pow 2)
  have hnn : ∀ x, 0 ≤ Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2 := fun x =>
    mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hio : IntegrableOn
      (fun x => Real.exp (-μ x) * ∑ i, ∑ j, (f i j x - symDeriv μ W i j x) ^ 2) Ω :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hΩR
  have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hio).1
    (le_antisymm hle (integral_nonneg hnn))
  have hz := Measure.eqOn_open_of_ae_eq h0 hΩo hcont.continuousOn continuousOn_const
  intro x hx i j
  have h1 := hz hx
  have h2 := (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _).1 h2 i (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 j (Finset.mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- The stability estimate on a ball in the flat metric (`μ = 0`), `0 < ρ ≤ R`. -/
theorem exists_tensor_stability_flat {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3}
    (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, ∑ i, ∑ j, (f i j x - (fderiv ℝ (W j) x (EuclideanSpace.single i 1) +
            fderiv ℝ (W i) x (EuclideanSpace.single j 1)) / 2) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s,
            (rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor ConformalGeodesicFlow3D.contDiff_zero_fun hR f x) (s : E3)‖ ^ 2)
              ∂sphMeas := by
  have hs : ∀ (W : Fin 3 → E3 → ℝ) i j x, symDeriv (fun _ : E3 => (0 : ℝ)) W i j x =
      (fderiv ℝ (W j) x (EuclideanSpace.single i 1) +
        fderiv ℝ (W i) x (EuclideanSpace.single j 1)) / 2 := fun W i j x => by
    simp [symDeriv, conformalChristoffel, dμ]
  have := exists_tensor_stability (μ := fun _ : E3 => (0 : ℝ))
    ConformalGeodesicFlow3D.contDiff_zero_fun hR
    (by
      have h0 : (fun _ : E3 => (0 : ℝ)) = tilt 0 := by funext x; simp [tilt]
      rw [h0]; exact curvForm_tilt_nonpos 0)
    (contDiff_ballDefining ρ) (convexFoliation_flat hR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_flat hR hρR) hKc hKρ
  simpa only [hs, neg_zero, Real.exp_zero, one_mul] using this

/-- The stability estimate on a ball in the curved metric `e^{2ε x₀}δ` (`K ≤ 0`, not flat for
`ε ≠ 0`), `0 ≤ ε`, `ε (R + 1) ≤ 1/6`, `0 < ρ ≤ R`. -/
theorem exists_tensor_stability_tilt {ε : ℝ} (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, Real.exp (-tilt ε x) *
            ∑ i, ∑ j, (f i j x - symDeriv (tilt ε) W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s, (rayTensor (contDiff_tilt ε) hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor (contDiff_tilt ε) hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  exists_tensor_stability (contDiff_tilt ε) hR (curvForm_tilt_nonpos ε) (contDiff_ballDefining ρ)
    (convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_tilt hR hε hεR hρR) hKc hKρ

end

end MathlibExt.Analysis.Scattering.CurvedPestovStability3D
