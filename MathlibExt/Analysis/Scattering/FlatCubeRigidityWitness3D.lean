/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlatFinal3D

/-!
# A non-trivial witness for local boundary rigidity of the flat cube (AH104 / BR1-Flat-Final)

`local_boundary_rigidity_flat_cube_final` (in `LocalBoundaryRigidityFlatFinal3D`) says: for
`0 < r < ρ < L/2`
and `6 L ≤ R` there is `δ > 0` such that every metric `g` meeting its hypotheses (Euclidean off
`closedBall 0 r`, `C^18`-close to Euclidean, same boundary distances on `∂Q_L` as the flat metric)
is `Φ^* δ_{ij}` for a diffeomorphism `Φ` that is the identity off `closedBall 0 r`.

Here we show the hypotheses are met by metrics that are **not** the Euclidean matrix field, for
**every** `δ > 0`. By the theorem such a metric is flat in disguise, and this one is built that
way: `g = Φ_s^* δ_{ij}` for the shear `Φ_s(x) = x + s χ(x) e₀`, `χ` a smooth bump supported in
`closedBall 0 (r/2)`, and `s ≠ 0` small. Its `(1,1)` entry is `1 + s² (∂₁χ)²`, which is `≠ 1`
somewhere.

## Main results
* `eventually_norm_iteratedFDeriv_param_le`: a jointly smooth family `F(t, ·)`, vanishing at
  `t = 0` and off a fixed compact set, has all `x`-derivatives up to order `N` uniformly `≤ δ`
  for `t` near `0`.
* `flat_cube_rigidity_witness`: for every `δ > 0` there are `G, gL, g` meeting every hypothesis of
  `local_boundary_rigidity_flat_cube_final` with that `δ`, and `g x ≠ 1` for some `x`.
* `local_boundary_rigidity_flat_cube_final_nonvacuous`: the theorem together with a witness at its
  own `δ`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D

open Real Metric Set Filter
open scoped _root_.Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-! ## W1: parametric smallness of derivatives -/

section Param

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The `x`-derivatives of a jointly smooth family are jointly smooth. -/
theorem contDiff_iteratedFDeriv_param {Fm : ℝ → E → F} (hF : ContDiff ℝ ∞ (Function.uncurry Fm))
    (k : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (Fm p.1) p.2) := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp hF
  | succ k ih =>
    have h : ContDiff ℝ ∞
        (fun p : ℝ × E => fderiv ℝ (fun x => iteratedFDeriv ℝ k (Fm p.1) x) p.2) :=
      ContDiff.fderiv (f := fun (p : ℝ × E) (x : E) => iteratedFDeriv ℝ k (Fm p.1) x)
        (g := Prod.snd) (ih.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
        (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm.contDiff.comp h

/-- **W1.** A jointly smooth family `F(t, x)` with `F(0, ·) = 0` and `F(t, x) = 0` off a fixed
compact set `K` has `‖D^k_x F(t, ·) x‖ ≤ δ` for all `k ≤ N` and all `x`, once `t` is near `0`. -/
theorem eventually_norm_iteratedFDeriv_param_le {Fm : ℝ → E → F}
    (hF : ContDiff ℝ ∞ (Function.uncurry Fm)) (h0 : ∀ x, Fm 0 x = 0) {K : Set E}
    (hK : IsCompact K) (hout : ∀ t, ∀ x ∉ K, Fm t x = 0) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (Fm t) x‖ ≤ δ := by
  have hoff : ∀ t (k : ℕ), ∀ x ∉ K, iteratedFDeriv ℝ k (Fm t) x = 0 := by
    intro t k x hx
    have he : Fm t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hout t y hy
    rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    simp
  have hin : ∀ k : ℕ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Fm t) x‖ ≤ δ := by
    intro k
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc := ((contDiff_iteratedFDeriv_param hF k).continuous.norm).continuousAt
      (x := ((0 : ℝ), y))
    have hz : Fm 0 = fun _ => 0 := funext h0
    have hz' : ‖iteratedFDeriv ℝ k (Fm ((0 : ℝ), y).1) ((0 : ℝ), y).2‖ < δ := by
      simp [hz, hδ]
    exact (hc.eventually (gt_mem_nhds hz')).mono fun z hz => le_of_lt hz
  filter_upwards [(Finset.range (N + 1)).eventually_all.2 fun k _ => hin k] with t ht k hk x
  by_cases hx : x ∈ K
  · exact ht k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) x hx
  · rw [hoff t k x hx, norm_zero]; exact hδ.le

end Param

/-! ## The shear `Φ_s(x) = x + s χ(x) e₀` -/

section Shear

local notation "E3" => Ed 3

variable {r : ℝ}

/-- The bump `χ`: `1` on `closedBall 0 (r/4)`, support `ball 0 (r/2)`. -/
def bump (hr : 0 < r) : ContDiffBump (0 : E3) :=
  ⟨r / 4, r / 2, by positivity, by linarith⟩

/-- The shear direction `e₀`. -/
abbrev e0 : E3 := EuclideanSpace.single 0 1

/-- The shear `Φ_s(x) = x + s χ(x) e₀`. -/
def shear (hr : 0 < r) (s : ℝ) (x : E3) : E3 := x + (s * bump hr x) • e0

/-- Its derivative `DΦ_s(x) = id + (s Dχ(x)) ⊗ e₀`. -/
def shearD (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 + (s • fderiv ℝ (bump hr) x).smulRight e0

lemma hasFDerivAt_shear (hr : 0 < r) (s : ℝ) (x : E3) :
    HasFDerivAt (shear hr s) (shearD hr s x) x :=
  (hasFDerivAt_id x).add
    ((((bump hr).contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt.const_mul s
      |>.smul_const e0)

lemma fderiv_shear (hr : 0 < r) (s : ℝ) (x : E3) : fderiv ℝ (shear hr s) x = shearD hr s x :=
  (hasFDerivAt_shear hr s x).fderiv

lemma contDiff_shear (hr : 0 < r) (s : ℝ) : ContDiff ℝ ∞ (shear hr s) :=
  contDiff_id.add ((contDiff_const.mul (bump hr).contDiff).smul contDiff_const)

lemma contDiff_shearD_comp (hr : 0 < r) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {g : X → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => shearD hr (f p) (g p)) :=
  contDiff_const.add ((hf.smul
    (((bump hr).contDiff (n := ⊤)).fderiv_right (m := ∞) (by simp) |>.comp hg)).smulRight
    contDiff_const)

lemma exists_bound_fderiv_bump (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (((bump hr).contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((bump hr).hasCompactSupport.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

lemma norm_shearD_sub_id_le (hr : 0 < r) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M)
    (s : ℝ) (x : E3) : ‖shearD hr s x - ContinuousLinearMap.id ℝ E3‖ ≤ |s| * M := by
  have he : ‖e0‖ = 1 := by simp [e0]
  simp only [shearD, add_sub_cancel_left, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    he, mul_one, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg s)

lemma shearD_zero (hr : 0 < r) (x : E3) : shearD hr 0 x = ContinuousLinearMap.id ℝ E3 := by
  simp [shearD]

lemma shearD_of_not_mem (hr : 0 < r) (s : ℝ) {x : E3} (hx : x ∉ closedBall (0 : E3) (r / 2)) :
    shearD hr s x = ContinuousLinearMap.id ℝ E3 := by
  have h : x ∉ tsupport (bump hr) := by rw [(bump hr).tsupport_eq]; exact hx
  simp [shearD, fderiv_of_notMem_tsupport ℝ h]

lemma shear_of_not_mem (hr : 0 < r) (s : ℝ) {x : E3} (hx : x ∉ ball (0 : E3) (r / 2)) :
    shear hr s x = x := by
  have h : bump hr x = 0 := Function.notMem_support.1 (by rw [(bump hr).support_eq]; exact hx)
  simp [shear, h]

/-! ### The reparametrisation `s = σ(t)`, keeping `|s| M ≤ 1/2` for every `t` -/

/-- `σ(t) = t / (1 + t²) / (M + 1)`. -/
def sig (M t : ℝ) : ℝ := t / (1 + t ^ 2) / (M + 1)

lemma contDiff_sig (M : ℝ) : ContDiff ℝ ∞ (sig M) :=
  (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun t => by positivity).div_const _

lemma sig_zero (M : ℝ) : sig M 0 = 0 := by simp [sig]

lemma sig_ne_zero {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : t ≠ 0) : sig M t ≠ 0 :=
  div_ne_zero (div_ne_zero ht (by positivity)) (by linarith)

lemma abs_sig_mul_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |sig M t| * M ≤ 1 / 2 := by
  have h1 : |t / (1 + t ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  rw [sig, abs_div, abs_of_pos (by linarith : (0 : ℝ) < M + 1), div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (t / (1 + t ^ 2))]

end Shear

/-! ## The cometric `G = (DΦ)⁻¹ (DΦ)⁻ᵀ` and the metric `g = Φ^* δ` -/

section Metric

local notation "E3" => Ed 3

open ContinuousLinearMap (adjoint)
open scoped Matrix

-- instance shortcuts for the operator space (otherwise elaboration times out)
local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance
local instance instNREnd3 : NormedRing (E3 →L[ℝ] E3) := inferInstance
local instance instNAEnd3 : NormedAlgebra ℝ (E3 →L[ℝ] E3) := inferInstance
local instance instCSEnd3 : CompleteSpace (E3 →L[ℝ] E3) := inferInstance
local instance instHSGEnd3 : HasSummableGeomSeries (E3 →L[ℝ] E3) := inferInstance

variable {r : ℝ}

/-- The adjoint, as a bounded real-linear map. -/
lemma isBoundedLinearMap_adjoint :
    IsBoundedLinearMap ℝ (fun B : E3 →L[ℝ] E3 => adjoint B) := by
  refine ⟨⟨fun B C => map_add _ B C, fun c B => ?_⟩, ⟨1, one_pos, fun B => by simp⟩⟩
  rw [LinearIsometryEquiv.map_smulₛₗ]
  simp

/-- `(DΦ_s(x))⁻¹` (`Ring.inverse`, a true inverse when `|s| M ≤ 1/2`). -/
def shearInv (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 := Ring.inverse (shearD hr s x)

/-- The cometric `G_s(x) = (DΦ_s)⁻¹ (DΦ_s)⁻ᵀ`, the inverse of `Φ_s^* δ`. -/
def cometric (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  shearInv hr s x ∘L adjoint (shearInv hr s x)

/-- The metric as a field of operators, `(DΦ_s)ᵀ DΦ_s`. -/
def metricCLM (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  adjoint (shearD hr s x) ∘L shearD hr s x

/-- The metric matrix field `g_s = Φ_s^* δ`. -/
def metricMat (hr : 0 < r) (s : ℝ) : AnisoMatR 3 := pullbackMetric (shear hr s) (flatMetric 3)

lemma isUnit_shearD (hr : 0 < r) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M) {s : ℝ}
    (hs : |s| * M ≤ 1 / 2) (x : E3) : IsUnit (shearD hr s x) := by
  have h : ‖(1 : E3 →L[ℝ] E3) - shearD hr s x‖ < 1 := by
    rw [norm_sub_rev, ContinuousLinearMap.one_def]
    exact (norm_shearD_sub_id_le hr hM s x).trans_lt (by linarith)
  have hu := (Units.oneSub _ h).isUnit
  simpa only [Units.val_oneSub, sub_sub_cancel] using hu

lemma shearInv_comp_shearD (hr : 0 < r) {s : ℝ} {x : E3} (hu : IsUnit (shearD hr s x)) :
    shearInv hr s x ∘L shearD hr s x = ContinuousLinearMap.id ℝ E3 :=
  Ring.inverse_mul_cancel _ hu

lemma shearD_comp_shearInv (hr : 0 < r) {s : ℝ} {x : E3} (hu : IsUnit (shearD hr s x)) :
    shearD hr s x ∘L shearInv hr s x = ContinuousLinearMap.id ℝ E3 :=
  Ring.mul_inverse_cancel _ hu

lemma cometric_of_shearD_eq_id (hr : 0 < r) {s : ℝ} {x : E3}
    (h : shearD hr s x = ContinuousLinearMap.id ℝ E3) :
    cometric hr s x = ContinuousLinearMap.id ℝ E3 := by
  have hi : shearInv hr s x = ContinuousLinearMap.id ℝ E3 := by
    rw [shearInv, h, ← ContinuousLinearMap.one_def, Ring.inverse_one]
  rw [cometric, hi, ContinuousLinearMap.adjoint_id]
  rfl

/-- Joint smoothness of `(t, x) ↦ G_{σ(t)}(x)`. -/
lemma contDiff_cometric_param (hr : 0 < r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M) :
    ContDiff ℝ ∞ (fun p : ℝ × E3 => cometric hr (sig M p.1) p.2) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × E3 => shearD hr (sig M p.1) p.2) :=
    contDiff_shearD_comp hr ((contDiff_sig M).comp contDiff_fst) contDiff_snd
  have hI : ContDiff ℝ ∞ (fun p : ℝ × E3 => shearInv hr (sig M p.1) p.2) := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    have hu := isUnit_shearD hr hM (abs_sig_mul_le hM0 p.1) p.2
    have h : ContDiffAt ℝ ∞ (Ring.inverse : (E3 →L[ℝ] E3) → (E3 →L[ℝ] E3))
        (shearD hr (sig M p.1) p.2) := by
      have h' := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
      rwa [IsUnit.unit_spec] at h'
    exact h.comp p hA.contDiffAt
  exact hI.clm_comp (isBoundedLinearMap_adjoint.contDiff.comp hI)

lemma isCometric_cometric (hr : 0 < r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M) (t : ℝ) : IsCometric (cometric hr (sig M t)) where
  smooth := by
    have h := (contDiff_cometric_param hr hM0 hM).comp
      ((contDiff_const (c := t)).prodMk (contDiff_id (𝕜 := ℝ) (E := E3)))
    exact h
  symm x u w := by
    simp only [cometric, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  pos x u hu := by
    have hU := isUnit_shearD hr hM (abs_sig_mul_le hM0 t) x
    simp only [cometric, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    refine pow_pos (norm_pos_iff.2 fun h0 => hu ?_) 2
    have hid : adjoint (shearD hr (sig M t) x) (adjoint (shearInv hr (sig M t) x) u) = u := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        shearInv_comp_shearD hr hU, ContinuousLinearMap.adjoint_id]
      rfl
    rw [← hid, h0, map_zero]

lemma metricCLM_comp_cometric (hr : 0 < r) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M)
    {s : ℝ} (hs : |s| * M ≤ 1 / 2) (x : E3) :
    (metricCLM hr s x).comp (cometric hr s x) = ContinuousLinearMap.id ℝ E3 := by
  have hU := isUnit_shearD hr hM hs x
  simp only [metricCLM, cometric]
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (shearD hr s x),
    shearD_comp_shearInv hr hU, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.adjoint_comp,
    shearInv_comp_shearD hr hU, ContinuousLinearMap.adjoint_id]

lemma clmToMat_transpose (B : E3 →L[ℝ] E3) : (clmToMat B)ᵀ = clmToMat (adjoint B) := by
  ext i j
  simp only [Matrix.transpose_apply, clmToMat]
  have h1 : (B (EuclideanSpace.single i 1)) j =
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (B (EuclideanSpace.single i 1)) := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : (adjoint B (EuclideanSpace.single j 1)) i =
      inner ℝ (adjoint B (EuclideanSpace.single j (1 : ℝ))) (EuclideanSpace.single i 1) := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

lemma clmToMat_mulVec (B : E3 →L[ℝ] E3) (v : E3) :
    (clmToMat B).mulVec v.ofLp = (B v).ofLp := by
  have hv : v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, clmToMat, map_smul]
  rw [show (∑ j : Fin 3, v j • B (EuclideanSpace.single j 1)).ofLp i =
      ∑ j : Fin 3, v j * (B (EuclideanSpace.single j 1)).ofLp i by
    simp [Pi.smul_apply, smul_eq_mul]]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma metricMat_eq (hr : 0 < r) (s : ℝ) (x : E3) :
    metricMat hr s x = (clmToMat (shearD hr s x))ᵀ * clmToMat (shearD hr s x) := by
  simp [metricMat, pullbackMetric, fderiv_shear, flatMetric,
    ConformalMukhometov3D.expConformalMetric]

lemma metricCLM_link (hr : 0 < r) (s : ℝ) (x v : E3) :
    (metricCLM hr s x v).ofLp = (metricMat hr s x).mulVec v.ofLp := by
  rw [metricMat_eq, ← Matrix.mulVec_mulVec, clmToMat_mulVec, clmToMat_transpose, clmToMat_mulVec]
  rfl

lemma metricMat_isSymm (hr : 0 < r) (s : ℝ) (x : E3) : (metricMat hr s x).IsSymm := by
  rw [metricMat_eq]; exact Matrix.isSymm_transpose_mul_self _

lemma contDiff_metricMat_entry (hr : 0 < r) (s : ℝ) (k l : Fin 3) :
    ContDiff ℝ ∞ (fun x => metricMat hr s x k l) := by
  have hA : ContDiff ℝ ∞ (fun x : E3 => shearD hr s x) :=
    contDiff_shearD_comp hr contDiff_const contDiff_id
  have he : ∀ (i j : Fin 3), ContDiff ℝ ∞ (fun x => clmToMat (shearD hr s x) i j) := fun i j =>
    show ContDiff ℝ ∞ (fun x => (shearD hr s x (EuclideanSpace.single j 1)) i) from
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hA.clm_apply contDiff_const)
  simp only [metricMat_eq, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiff.sum fun m _ => (he m k).mul (he m l)

end Metric

/-! ## The witness -/

section Witness

local notation "E3" => Ed 3

open scoped Matrix

/-- `∂₁χ ≠ 0` at some point of the `e₁` axis (`χ(0) = 1`, `χ(r e₁) = 0`, mean value theorem). -/
lemma exists_fderiv_bump_ne_zero {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, fderiv ℝ (bump hr) (c • EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1) ≠ 0 := by
  set e1 : E3 := EuclideanSpace.single 1 1
  set f : ℝ → ℝ := fun τ => bump hr (τ • e1)
  have hd : ∀ τ, HasDerivAt f (fderiv ℝ (bump hr) (τ • e1) e1) τ := fun τ => by
    have h := (((bump hr).contDiff (n := 1)).differentiable one_ne_zero
      (τ • e1)).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).smul_const e1)
    rw [one_smul] at h
    exact h
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul]
    exact (bump hr).one_of_mem_closedBall
      (mem_closedBall_self (show (0 : ℝ) ≤ r / 4 by positivity))
  have hfr : f r = 0 := by
    change (bump hr) (r • e1) = 0
    refine Function.notMem_support.1 ?_
    rw [(bump hr).support_eq, mem_ball_zero_iff, norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
    change ¬ r < r / 2
    linarith
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun τ => fderiv ℝ (bump hr) (τ • e1) e1) hr
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
  refine ⟨c, ?_⟩
  rw [hc, hfr, hf0, sub_zero]
  exact div_ne_zero (by norm_num) hr.ne'

/-- The `(1,1)` entry of `g_s = Φ_s^* δ` is `1 + (s ∂₁χ)²`. -/
lemma metricMat_one_one {r : ℝ} (hr : 0 < r) (s : ℝ) (x : E3) :
    metricMat hr s x 1 1 =
      1 + (s * fderiv ℝ (bump hr) x (EuclideanSpace.single 1 1)) ^ 2 := by
  rw [metricMat_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_three, clmToMat, shearD]
  ring

/-- **The witness.** For every `δ > 0` there are a cometric `G`, its operator inverse `gL` and its
matrix `g` meeting every hypothesis of `local_boundary_rigidity_flat_cube_final` with that `δ`,
and `g` is not the Euclidean matrix field. (`g = Φ_s^* δ` for the shear `Φ_s`.) -/
theorem flat_cube_rigidity_witness {L r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') ∧
      ∃ x, g x ≠ 1 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_bump hr
  set Fm : ℝ → E3 → (E3 →L[ℝ] E3) :=
    fun t x => cometric hr (sig M t) x - ContinuousLinearMap.id ℝ E3 with hFm
  have hF : ContDiff ℝ ∞ (Function.uncurry Fm) :=
    (contDiff_cometric_param hr hM0 hM).sub contDiff_const
  have hoff : ∀ s, ∀ x ∉ closedBall (0 : E3) (r / 2),
      cometric hr s x = ContinuousLinearMap.id ℝ E3 := fun s x hx =>
    cometric_of_shearD_eq_id hr (shearD_of_not_mem hr s hx)
  have h0 : ∀ x, Fm 0 x = 0 := fun x => by
    simp only [hFm, sig_zero, cometric_of_shearD_eq_id hr (shearD_zero hr x), sub_self]
  have hout : ∀ t, ∀ x ∉ closedBall (0 : E3) (r / 2), Fm t x = 0 := fun t x hx => by
    simp only [hFm, hoff _ x hx, sub_self]
  have hev := eventually_norm_iteratedFDeriv_param_le hF h0 (isCompact_closedBall 0 (r / 2))
    hout 18 hδ
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  have ht0' : t ≠ 0 := ht0
  set s := sig M t with hsdef
  have hs : |s| * M ≤ 1 / 2 := abs_sig_mul_le hM0 t
  have hs0 : s ≠ 0 := sig_ne_zero hM0 ht0'
  obtain ⟨Φ, hΦ, hΦs⟩ := SemigeodesicGauge3D.exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_shear hr s) (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun x => by rw [fderiv_shear]; exact (norm_shearD_sub_id_le hr hM s x).trans hs)
  refine ⟨cometric hr s, isCometric_cometric hr hM0 hM t, metricCLM hr s, metricMat hr s,
    metricCLM_comp_cometric hr hM hs, metricCLM_link hr s, metricMat_isSymm hr s,
    fun k l n => contDiff_infty.1 (contDiff_metricMat_entry hr s k l) n, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => hoff s z fun h => hz (closedBall_subset_closedBall (by linarith) h)
  · exact fun k hk x => ht k hk x
  · intro p hp p' hp'
    have hKQ : closedBall (0 : E3) r ⊆ openCube 3 L :=
      RayLowerBoundFlat3D.closedBall_subset_openCube hrL
    have hid : ∀ x ∉ closedBall (0 : E3) r, shear hr s x = x := fun x hx =>
      shear_of_not_mem hr s fun h =>
        hx (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h))
    have hnot : ∀ z ∈ frontier (openCube 3 L), z ∉ closedBall (0 : E3) r := fun z hz hzK => by
      rw [(isOpen_openCube L).frontier_eq] at hz
      exact hz.2 (hKQ hzK)
    have hinj : Function.Injective (shear hr s) := hΦ ▸ Φ.injective
    have hΦ1 : ContDiff ℝ 1 (shear hr s) :=
      (contDiff_shear hr s).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hΨ1 : ContDiff ℝ 1 (Φ.symm : E3 → E3) :=
      hΦs.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    exact boundary_rigidity_isometry_gauge_invariance hΦ1 hΨ1
      (fun x => by rw [← hΦ]; exact Φ.symm_apply_apply x)
      (fun y => by rw [← hΦ]; exact Φ.apply_symm_apply y)
      (LocalBoundaryRigidityFlat3D.mem_iff_of_injective_of_eq_self hinj
        (hKQ.trans subset_closure) hid)
      (hid p (hnot p hp)) (hid p' (hnot p' hp'))
  · obtain ⟨c, hc⟩ := exists_fderiv_bump_ne_zero hr
    refine ⟨c • EuclideanSpace.single 1 1, fun h => ?_⟩
    have h11 := congrFun (congrFun h 1) 1
    rw [metricMat_one_one, Matrix.one_apply_eq] at h11
    have hsq : (s * fderiv ℝ (bump hr) (c • EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq) with h' | h'
    · exact hs0 h'
    · exact hc h'

/-- **The theorem is not vacuous.** With the `δ` of `local_boundary_rigidity_flat_cube_final`,
some metric `g` that is not the Euclidean matrix field meets all its hypotheses, and the theorem
then gives the diffeomorphism `Φ` (identity off `closedBall 0 r`) with `Φ^* g = 1`. -/
theorem local_boundary_rigidity_flat_cube_final_nonvacuous {L r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρL : ρ < L / 2) (hLR : 6 * L ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = ContinuousLinearMap.id ℝ E3) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
        riemDist (closure (openCube 3 L)) g p p' =
          riemDist (closure (openCube 3 L)) (flatMetric 3) p p') ∧
      (∃ x, g x ≠ 1) ∧
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = 1 := by
  obtain ⟨δ, hδ, hthm⟩ :=
    LocalBoundaryRigidityFlatFinal3D.local_boundary_rigidity_flat_cube_final hR hr hrρ hρL hLR
  obtain ⟨G, hG, gL, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    flat_cube_rigidity_witness (L := L) hr (hrρ.trans hρL) hδ
  exact ⟨δ, hδ, G, hG, gL, g, h1, h2, h3, h4, h5, h6, h7, h8,
    hthm G hG gL g h1 h2 h3 h4 h5 h6 h7⟩

end Witness

end MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D
