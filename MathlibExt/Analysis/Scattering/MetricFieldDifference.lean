/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
public import MathlibExt.Analysis.Calculus.CompDifference

/-!
# A cometric close to the identity has a cut-off geodesic field close to the flat one
(BR1 smallness, field layer)

For a cometric `G` on `ℝ^d` write `V_G = hamCutoffField (metricHam G) hR` for the cut-off
Hamiltonian field whose global flow is `metricFlow`. We show: for every `k` there are constants
`C, B` such that whenever `‖D^j (G - id)‖ ≤ δ ≤ 1/4` for `j ≤ k + 1`,

  `‖D^j (V_G - V_flat)‖ ≤ C δ`  for `j ≤ k`,   and   `‖D^j V_G‖ ≤ B`  for `1 ≤ j ≤ k`.

Route: on the set `‖G - id‖ ≤ 1/4`, `‖DG‖ ≤ 1` the field is a fixed compactly supported smooth
function of the jet `(q, G(q.1), DG(q.1))` (`fieldModel`, `hamCutoffField_eq_fieldModel`), so the
composition-difference bound `compDiffBound` of `CompDifference` applies with `u = jet of G`,
`v = jet of id`.

## Main results
* `posGrad_metricHam`: `∂ₓ H(x, ξ) = ½ ⟨ξ, DG(x)(·) ξ⟩` as a vector (`posVec`).
* `hamCutoffField_eq_fieldModel`, `contDiff_fieldModel`, `fieldModel_eq_zero_of_large`.
* `exists_uniform_bound`: finitely many bounded derivatives have one common bound.
* `exists_fieldDiff`: the field layer stated above.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricFieldDifference

open Real Metric Set Filter
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Calculus.CompDifference

noncomputable section

variable {d : ℕ}

/-! Instance shortcuts: the nested operator spaces over `Ed d` are slow to synthesise. -/
local instance instNACGEnd : NormedAddCommGroup (Ed d →L[ℝ] Ed d) := inferInstance
local instance instNSEnd : NormedSpace ℝ (Ed d →L[ℝ] Ed d) := inferInstance
local instance instNACGBil : NormedAddCommGroup (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance
local instance instNSBil : NormedSpace ℝ (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance
local instance instFDEnd : FiniteDimensional ℝ (Ed d →L[ℝ] Ed d) := inferInstance
local instance instFDBil : FiniteDimensional ℝ (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance

/-! ## Small bookkeeping for iterated derivatives -/

section Bookkeeping

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Adding a constant does not change derivatives of order `≥ 1`. -/
theorem iteratedFDeriv_succ_add_const (f : E → F) (c : F) (n : ℕ) :
    iteratedFDeriv ℝ (n + 1) (fun x => f x + c) = iteratedFDeriv ℝ (n + 1) f := by
  funext x
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  have : (fun y => fderiv ℝ (fun x => f x + c) y) = fun y => fderiv ℝ f y :=
    funext fun y => fderiv_add_const c
  simp only [Function.comp_apply, this]

/-- `‖D^i id‖ ≤ 1` for `i ≥ 1`. -/
theorem norm_iteratedFDeriv_id_le {i : ℕ} (hi : 1 ≤ i) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y : E => y) x‖ ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have : (fderiv ℝ fun y : E => y) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun _ => fderiv_fun_id
  rw [this]
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- Derivatives of a constant vanish in every order `≥ 1`. -/
theorem norm_iteratedFDeriv_const_le {i : ℕ} (hi : 1 ≤ i) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun _ : E => c) x‖ ≤ 0 := by
  rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- Finitely many globally bounded derivatives have a common bound. -/
theorem exists_uniform_bound {f : E → F} {n : ℕ} (hf : ∀ k ≤ n, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f
    x‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hf 0 le_rfl
    exact ⟨max C 0, le_max_right _ _, fun k hk x => by
      obtain rfl : k = 0 := by omega
      exact (hC x).trans (le_max_left _ _)⟩
  | succ n ih =>
    obtain ⟨B, hB0, hB⟩ := ih fun k hk => hf k (by omega)
    obtain ⟨C, hC⟩ := hf (n + 1) le_rfl
    refine ⟨max B C, hB0.trans (le_max_left _ _), fun k hk x => ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (hB k (by omega) x).trans (le_max_left _ _)
    · obtain rfl : k = n + 1 := by omega
      exact (hC x).trans (le_max_right _ _)

end Bookkeeping

/-! ## The position gradient of the metric Hamiltonian -/

/-- `½ ⟨ξ, A'(·) ξ⟩` as a vector. -/
def posVec (ξ : Ed d) (A' : Ed d →L[ℝ] Ed d →L[ℝ] Ed d) : Ed d :=
  (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((innerSL ℝ ξ).comp ((ContinuousLinearMap.apply ℝ (Ed d) ξ).comp A'))

lemma inner_posVec (ξ : Ed d) (A' : Ed d →L[ℝ] Ed d →L[ℝ] Ed d) (a : Ed d) :
    ⟪posVec ξ A', a⟫ = 1 / 2 * ⟪ξ, A' a ξ⟫ := by
  simp [posVec, inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-- **`∂ₓ H = ½ ⟨ξ, DG(x)(·) ξ⟩`** for `H(x, ξ) = ½ ⟨ξ, G(x) ξ⟩`. -/
theorem posGrad_metricHam {G : Ed d → Ed d →L[ℝ] Ed d} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (q : Phase d) : posGrad (metricHam G) q = posVec q.2 (fderiv ℝ G q.1) := by
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_posGrad, inner_posVec]
  have hline : HasDerivAt (fun s : ℝ => q + s • (a, (0 : Ed d))) (a, (0 : Ed d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, (0 : Ed d))).const_add q
  have h1 := ((contDiff_metricHam hG).differentiable (by simp) q).hasFDerivAt
  rw [show q = q + (0 : ℝ) • (a, (0 : Ed d)) by simp] at h1
  have h1 := h1.comp_hasDerivAt (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hx : HasDerivAt (fun s : ℝ => q.1 + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q.1
  have hGs : HasDerivAt (fun s : ℝ => G (q.1 + s • a)) (fderiv ℝ G q.1 a) 0 := by
    have := (hGd q.1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hx (by simp)
    exact this
  have hGξ : HasDerivAt (fun s : ℝ => G (q.1 + s • a) q.2) (fderiv ℝ G q.1 a q.2) 0 :=
    hGs.clm_apply (hasDerivAt_const 0 q.2) |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ => metricHam G (q + s • (a, (0 : Ed d))))
      (1 / 2 * ⟪q.2, fderiv ℝ G q.1 a q.2⟫) 0 := by
    have hin := ((hasDerivAt_const (0 : ℝ) q.2).inner ℝ hGξ).const_mul (1 / 2 : ℝ)
    refine (hin.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [metricHam]
  exact h1.unique h2

/-! ## The field as a function of the jet `(q, G, DG)` -/

/-- The jet space `(q, A, A')`. -/
abbrev FieldIn (d : ℕ) : Type := Phase d × (Ed d →L[ℝ] Ed d) × (Ed d →L[ℝ] Ed d →L[ℝ] Ed d)

local instance instNACGFieldIn : NormedAddCommGroup (FieldIn d) := inferInstance
local instance instNSFieldIn : NormedSpace ℝ (FieldIn d) := inferInstance
local instance instFDFieldIn : FiniteDimensional ℝ (FieldIn d) := inferInstance

/-- Cut-off in `A` around the identity: `1` on `‖A - id‖ ≤ 1/4`, `0` off `‖A - id‖ < 1/2`. -/
def bumpA (d : ℕ) : ContDiffBump (ContinuousLinearMap.id ℝ (Ed d)) := ⟨1 / 4, 1 / 2, by norm_num,
    by norm_num⟩

/-- Cut-off in `A'`: `1` on `‖A'‖ ≤ 1`, `0` off `‖A'‖ < 2`. -/
def bumpB (d : ℕ) : ContDiffBump (0 : Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := ⟨1, 2, by norm_num, by
    norm_num⟩

/-- **The model field** `F(q, A, A') = χ(x) ψ(½⟨ξ, Aξ⟩) β₁(A) β₂(A') • (A ξ, -½⟨ξ, A'(·)ξ⟩)`. -/
def fieldModel {R : ℝ} (hR : 0 < R) (y : FieldIn d) : Phase d :=
  (spaceBump hR y.1.1 * hamBump (1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) * bumpA d y.2.1 * bumpB d y.2.2) •
    (y.2.1 y.1.2, -posVec y.1.2 y.2.2)

/-- The jet `(q, G(q.1), DG(q.1))` of a cometric. -/
def fieldIn (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : FieldIn d :=
  (q, G q.1, fderiv ℝ G q.1)

theorem hamCutoffField_eq_fieldModel {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) (h0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4)
    (h1 : ∀ x, ‖fderiv ℝ G x‖ ≤ 1) (q : Phase d) :
    hamCutoffField (metricHam G) hR q = fieldModel hR (fieldIn G q) := by
  have hA : bumpA d (G q.1) = 1 :=
    (bumpA d).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm]; exact h0 q.1)
  have hB : bumpB d (fderiv ℝ G q.1) = 1 :=
    (bumpB d).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm]; simpa [bumpB] using h1 q.1)
  simp only [hamCutoffField, fieldModel, fieldIn, hA, hB, mul_one, hamField,
    momGrad_metricHam hG, posGrad_metricHam hG.smooth]
  rfl

theorem contDiff_fieldModel {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (fieldModel (d := d) hR) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.1.1) := contDiff_fst.comp contDiff_fst
  have hξ : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.1.2) := contDiff_snd.comp contDiff_fst
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.1) := contDiff_fst.comp contDiff_snd
  have hA' : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.2) := contDiff_snd.comp contDiff_snd
  have hAξ : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.1 y.1.2) := hA.clm_apply hξ
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => 1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) :=
    contDiff_const.mul (hξ.inner ℝ hAξ)
  have hflip : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : FieldIn d => (ContinuousLinearMap.apply ℝ (Ed d) y.1.2).comp y.2.2) :=
    ((ContinuousLinearMap.apply ℝ (Ed d) :
      Ed d →L[ℝ] (Ed d →L[ℝ] Ed d) →L[ℝ] Ed d).contDiff.comp hξ).clm_comp hA'
  have hinn : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => innerSL ℝ y.1.2) :=
    (innerSL ℝ).contDiff.comp hξ
  have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => posVec y.1.2 y.2.2) := by
    have := ((InnerProductSpace.toDual ℝ (Ed d)).symm.contDiff.comp
      (hinn.clm_comp hflip)).const_smul (1 / 2 : ℝ)
    exact this
  unfold fieldModel
  exact ((((spaceBump hR).contDiff.comp hx).mul (hamBump.contDiff.comp hH)).mul
    ((bumpA d).contDiff.comp hA)).mul ((bumpB d).contDiff.comp hA') |>.smul (hAξ.prodMk hpos.neg)

theorem fieldModel_eq_zero_of_large {R : ℝ} (hR : 0 < R) (y : FieldIn d)
    (hy : max (R + 1) 2 ≤ ‖y‖) : fieldModel hR y = 0 := by
  suffices h : spaceBump hR y.1.1 * hamBump (1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) * bumpA d y.2.1 *
      bumpB d y.2.2 = 0 by simp only [fieldModel, h, zero_smul]
  by_cases hA : 1 / 2 ≤ ‖y.2.1 - ContinuousLinearMap.id ℝ (Ed d)‖
  · rw [(bumpA d).zero_of_le_dist (by rw [dist_eq_norm]; exact hA)]; ring
  push Not at hA
  by_cases hx : R + 1 ≤ ‖y.1.1‖
  · rw [(spaceBump hR).zero_of_le_dist (by simpa [spaceBump, dist_zero_right] using hx)]; ring
  by_cases hA' : 2 ≤ ‖y.2.2‖
  · rw [(bumpB d).zero_of_le_dist (by rw [dist_eq_norm]; simpa [bumpB] using hA')]; ring
  push Not at hx hA'
  -- then the momentum is large
  have hAn : ‖y.2.1‖ < 2 := by
    have := norm_le_norm_add_norm_sub' y.2.1 (ContinuousLinearMap.id ℝ (Ed d))
    have h1 : ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have : ‖y.2.1‖ ≤ ‖ContinuousLinearMap.id ℝ (Ed d)‖ + ‖y.2.1 - ContinuousLinearMap.id ℝ (Ed d)‖
        := by
      have := norm_add_le (ContinuousLinearMap.id ℝ (Ed d)) (y.2.1 - ContinuousLinearMap.id ℝ (Ed
          d))
      simpa using this
    linarith
  have hξ : 2 ≤ ‖y.1.2‖ := by
    have hy' := hy
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def] at hy'
    simp only [max_le_iff, le_max_iff] at hy'
    rcases le_max_iff.mp (show max (R + 1) 2 ≤ max (max ‖y.1.1‖ ‖y.1.2‖)
        (max ‖y.2.1‖ ‖y.2.2‖) by
          simpa [Prod.norm_def] using hy) with h | h
    · rcases le_max_iff.mp h with h | h
      · have : R + 1 ≤ max (R + 1) 2 := le_max_left _ _
        linarith
      · exact (le_max_right _ _).trans h
    · rcases le_max_iff.mp h with h | h
      · have : (2 : ℝ) ≤ max (R + 1) 2 := le_max_right _ _
        linarith
      · have : (2 : ℝ) ≤ max (R + 1) 2 := le_max_right _ _
        linarith
  -- `⟨ξ, Aξ⟩ ≥ ½|ξ|²`
  have hlow : 1 / 2 * ‖y.1.2‖ ^ 2 ≤ ⟪y.1.2, y.2.1 y.1.2⟫ := by
    set ξ := y.1.2
    set A := y.2.1
    have hsplit : ⟪ξ, A ξ⟫ = ‖ξ‖ ^ 2 + ⟪ξ, (A - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫ := by
      simp [inner_sub_right]
    have hb : |⟪ξ, (A - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫| ≤ 1 / 2 * ‖ξ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm ξ
      calc ‖ξ‖ * ‖(A - ContinuousLinearMap.id ℝ (Ed d)) ξ‖
          ≤ ‖ξ‖ * (‖A - ContinuousLinearMap.id ℝ (Ed d)‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ ≤ ‖ξ‖ * (1 / 2 * ‖ξ‖) := by gcongr
        _ = 1 / 2 * ‖ξ‖ ^ 2 := by ring
    rw [hsplit]
    linarith [neg_abs_le ⟪ξ, (A - ContinuousLinearMap.id ℝ (Ed d)) ξ⟫]
  have hH : 3 / 4 ≤ 1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫ := by nlinarith
  rw [hamBump.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; simp only [hamBump]; linarith)]
  ring

/-! ## Bounds on the jets -/

theorem norm_iteratedFDeriv_comp_fst_fderiv_le {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (i : ℕ) (q : Phase d) :
    ‖iteratedFDeriv ℝ i (fun q : Phase d => fderiv ℝ G q.1) q‖ ≤
      ‖iteratedFDeriv ℝ (i + 1) G q.1‖ := by
  have hD : ContDiff ℝ i (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast le_top)
  refine (norm_iteratedFDeriv_comp_fst_le (F := Ed d) hD le_rfl q).trans_eq ?_
  rw [norm_iteratedFDeriv_fderiv]

/-- The jet difference `fieldIn G - fieldIn id = (0, G - id, DG)` is small. -/
theorem norm_iteratedFDeriv_fieldIn_sub_le {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {δ : ℝ} {k : ℕ}
    (hδ : ∀ j ≤ k + 1, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => G y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ δ) :
    ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i
      (fun q => fieldIn G q - fieldIn (flatCometric d) q) q‖ ≤ δ := by
  intro i hi q
  set H : Ed d → Ed d →L[ℝ] Ed d := fun y => G y - ContinuousLinearMap.id ℝ (Ed d)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := hG.sub contDiff_const
  have hfd : ∀ x, fderiv ℝ (flatCometric d) x = 0 := fun x =>
    fderiv_const_apply (ContinuousLinearMap.id ℝ (Ed d))
  have hDH : ∀ x, fderiv ℝ G x = fderiv ℝ H x := fun x => by
    simp [H, fderiv_sub_const]
  have heq : (fun q => fieldIn G q - fieldIn (flatCometric d) q) =
      fun q : Phase d => ((0 : Phase d), (H q.1, fderiv ℝ H q.1)) := by
    funext q
    simp only [fieldIn, hfd, hDH, Prod.mk_sub_mk, sub_self, H, flatCometric]
    congr 2; exact sub_zero _
  rw [heq]
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => H q.1) := hH.comp contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => fderiv ℝ H q.1) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst
  rw [iteratedFDeriv_prodMk contDiff_const.contDiffAt (c1.prodMk c2).contDiffAt hi',
    iteratedFDeriv_prodMk c1.contDiffAt c2.contDiffAt hi']
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Nat.zero_le _) q.1)
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_
    ((ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)))
  · rw [show (fun _ : Phase d => (0 : Phase d)) = (0 : Phase d → Phase d) from rfl,
      iteratedFDeriv_zero]; simpa using hδ0
  · exact (norm_iteratedFDeriv_comp_fst_le (F := Ed d) (hH.of_le hi')
      le_rfl q).trans (hδ i (by omega) q.1)
  · exact (norm_iteratedFDeriv_comp_fst_fderiv_le hH i q).trans (hδ (i + 1) (by omega) q.1)

/-- The jet of `G` has derivatives `≤ 1` in orders `1..k` when `δ ≤ 1`. -/
theorem norm_iteratedFDeriv_fieldIn_le {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {δ : ℝ} (hδ1 : δ ≤ 1) {k : ℕ}
    (hδ : ∀ j ≤ k + 1, ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => G y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ δ) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ q, ‖iteratedFDeriv ℝ i (fieldIn G) q‖ ≤ 1 := by
  intro i hi1 hik q
  set H : Ed d → Ed d →L[ℝ] Ed d := fun y => G y - ContinuousLinearMap.id ℝ (Ed d)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := hG.sub contDiff_const
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => G q.1) := hG.comp contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => fderiv ℝ G q.1) :=
    (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst
  have hfun : fieldIn G = fun q : Phase d => (id q, (G q.1, fderiv ℝ G q.1)) := rfl
  rw [hfun, iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (E := Phase d)).contDiffAt (c1.prodMk
      c2).contDiffAt hi',
    iteratedFDeriv_prodMk c1.contDiffAt c2.contDiffAt hi']
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_
    ((ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)))
  · exact norm_iteratedFDeriv_id_le hi1 q
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hGH : (fun q : Phase d => G q.1) = fun q => H q.1 + ContinuousLinearMap.id ℝ (Ed d) := by
      funext q; simp [H]
    rw [hGH, iteratedFDeriv_succ_add_const]
    exact (norm_iteratedFDeriv_comp_fst_le (F := Ed d) (hH.of_le
      (m := ((j + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)) le_rfl q).trans ((hδ (j + 1)
          (by omega) q.1).trans hδ1)
  · have hDH : (fun q : Phase d => fderiv ℝ G q.1) = fun q => fderiv ℝ H q.1 := by
      funext q; simp [H, fderiv_sub_const]
    rw [hDH]
    exact (norm_iteratedFDeriv_comp_fst_fderiv_le hH i q).trans
      ((hδ (i + 1) (by omega) q.1).trans hδ1)

/-! ## The field layer -/

/-- The cut-off geodesic field of the cometric `G`. -/
abbrev cutField (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) : Phase d → Phase d :=
  hamCutoffField (metricHam G) hR

theorem contDiff_cutField {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (cutField G hR) :=
  contDiff_hamCutoffField (contDiff_metricHam hG.smooth) hR

/-- **Field layer.** For each order `k` there are `C, B ≥ 0` such that every cometric with
`‖D^j (G - id)‖ ≤ δ ≤ 1/4` for `j ≤ k + 1` has
`‖D^j (V_G - V_flat)‖ ≤ C δ` for `j ≤ k` and `‖D^j V_G‖ ≤ B` for `j ≤ k`. -/
theorem exists_fieldDiff {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ G : Ed d → Ed d →L[ℝ] Ed d, IsCometric G → ∀ δ : ℝ, δ ≤ 1 / 4 →
      (∀ j ≤ k + 1, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => G y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ δ) →
      (∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j
        (fun q => cutField G hR q - cutField (flatCometric d) hR q) q‖ ≤ C * δ) ∧
      (∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j (cutField G hR) q‖ ≤ B) := by
  -- bounds on the model
  have hFb : IsBoundedContDiff (k + 1) (fieldModel (d := d) hR) :=
    isBoundedContDiff_of_compact_support (contDiff_fieldModel hR)
      (fun y hy => fieldModel_eq_zero_of_large hR y hy) (k + 1)
  obtain ⟨BF, hBF0, hBF⟩ := exists_uniform_bound hFb.2
  -- bounds on the flat field
  have hV0b : IsBoundedContDiff k (cutField (flatCometric d) hR) :=
    isBoundedContDiff_hamCutoffField (contDiff_metricHam (isCometric_flat d).smooth) hR
      (isCoerciveOn_metricHam (isCometric_flat d) R) k
  obtain ⟨B0, hB00, hB0⟩ := exists_uniform_bound hV0b.2
  set Bc : ℝ := max BF 1
  obtain ⟨C, hC0, hC⟩ := compDiffBound k (Phase d) (FieldIn d) (Phase d) Bc
  refine ⟨C, B0 + C * (1 / 4), hC0, by positivity, fun G hG δ hδ hGb => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  have h0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := fun x => by
    have := hGb 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at this
    linarith
  have h1 : ∀ x, ‖fderiv ℝ G x‖ ≤ 1 := fun x => by
    have := hGb 1 (by omega) x
    rw [norm_iteratedFDeriv_one] at this
    have e : fderiv ℝ (fun y => G y - ContinuousLinearMap.id ℝ (Ed d)) x = fderiv ℝ G x :=
      fderiv_sub_const _
    rw [e] at this; linarith
  have h0f : ∀ x, ‖flatCometric d x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := fun x => by
    simp [flatCometric]
  have h1f : ∀ x, ‖fderiv ℝ (flatCometric d) x‖ ≤ 1 := fun x => by
    rw [show fderiv ℝ (flatCometric d) x = 0 from
      fderiv_const_apply (ContinuousLinearMap.id ℝ (Ed d))]; simp
  have hVG : cutField G hR = fun q => fieldModel hR (fieldIn G q) :=
    funext (hamCutoffField_eq_fieldModel hG hR h0 h1)
  have hV0 : cutField (flatCometric d) hR = fun q => fieldModel hR (fieldIn (flatCometric d) q) :=
    funext (hamCutoffField_eq_fieldModel (isCometric_flat d) hR h0f h1f)
  have hGs := hG.smooth
  have hflat : ContDiff ℝ (⊤ : ℕ∞) (flatCometric d) := (isCometric_flat d).smooth
  have hjet : ∀ {G' : Ed d → Ed d →L[ℝ] Ed d}, ContDiff ℝ (⊤ : ℕ∞) G' →
      ContDiff ℝ k (fieldIn G') := fun hG' =>
    (contDiff_id.prodMk ((hG'.comp contDiff_fst).prodMk
      ((hG'.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst))).of_le
        (by exact_mod_cast le_top)
  have hflatb : ∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j
      (fun y => flatCometric d y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ 0 := fun j _ x => by
    rw [show (fun y => flatCometric d y - ContinuousLinearMap.id ℝ (Ed d)) =
      (0 : Ed d → Ed d →L[ℝ] Ed d) from funext fun y => by simp [flatCometric],
      iteratedFDeriv_zero]; simp
  have hdiff : ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i
      (fun q => fieldModel hR (fieldIn G q) - fieldModel hR (fieldIn (flatCometric d) q)) q‖ ≤
        C * δ :=
    hC (fieldModel hR) (fieldIn G) (fieldIn (flatCometric d)) δ
      ((contDiff_fieldModel hR).of_le (by exact_mod_cast le_top)) (hjet hGs) (hjet hflat)
      (fun j hj1 hj y => (hBF j hj y).trans (le_max_left _ _))
      (fun i hi1 hi q => (norm_iteratedFDeriv_fieldIn_le hGs (by linarith) hGb i hi1 hi q).trans
        (le_max_right _ _))
      (fun i hi1 hi q => (norm_iteratedFDeriv_fieldIn_le hflat (by norm_num) hflatb i hi1 hi
        q).trans (le_max_right _ _))
      (norm_iteratedFDeriv_fieldIn_sub_le hGs hGb)
  have hdiff' : ∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j
      (fun q => cutField G hR q - cutField (flatCometric d) hR q) q‖ ≤ C * δ := by
    intro j hj q
    rw [hVG, hV0]; exact hdiff j hj q
  refine ⟨hdiff', fun j hj q => ?_⟩
  have hsum : cutField G hR = cutField (flatCometric d) hR +
      fun q => cutField G hR q - cutField (flatCometric d) hR q := by
    funext q; simp
  have c0 : ContDiff ℝ (⊤ : ℕ∞) (cutField (flatCometric d) hR) :=
    contDiff_cutField (isCometric_flat d) hR
  have cG : ContDiff ℝ (⊤ : ℕ∞) (cutField G hR) := contDiff_cutField hG hR
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  rw [hsum, iteratedFDeriv_add_apply (c0.of_le hj').contDiffAt ((cG.sub c0).of_le hj').contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add (hB0 j hj q) ((hdiff' j hj q).trans ?_))
  exact mul_le_mul_of_nonneg_left hδ hC0

/-! ## The inverse metric `g = G⁻¹` -/

instance instCompleteSpaceEndEd : CompleteSpace (Ed d →L[ℝ] Ed d) :=
  FiniteDimensional.completeSpace ℝ _

instance instHasSummableGeomSeriesEndEd : HasSummableGeomSeries (Ed d →L[ℝ] Ed d) :=
  inferInstance

/-- Cut-off around the identity for the inverse: `1` on `‖A - id‖ ≤ 1/2`, `0` off `< 3/4`. -/
def bumpI (d : ℕ) : ContDiffBump (ContinuousLinearMap.id ℝ (Ed d)) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The cut-off inverse `A ↦ β(A) • A⁻¹`, smooth and compactly supported. -/
def invModel (A : Ed d →L[ℝ] Ed d) : Ed d →L[ℝ] Ed d := bumpI d A • Ring.inverse A

lemma isUnit_of_norm_sub_id_lt {A : Ed d →L[ℝ] Ed d}
    (h : ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ < 1) : IsUnit A := by
  have h' : ‖1 - A‖ < 1 := by rwa [norm_sub_rev, ContinuousLinearMap.one_def]
  simpa [sub_sub_self] using (Units.oneSub (1 - A) h').isUnit

theorem contDiff_invModel : ContDiff ℝ (⊤ : ℕ∞) (invModel (d := d)) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  by_cases hA : ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ < 1
  · have hu := isUnit_of_norm_sub_id_lt hA
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) Ring.inverse A := by
      simpa using contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) hu.unit
    exact (bumpI d).contDiff.contDiffAt.smul hinv
  · push Not at hA
    have hopen : IsOpen {B : Ed d →L[ℝ] Ed d | 3 / 4 < dist B (ContinuousLinearMap.id ℝ (Ed d))} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hev : invModel (d := d) =ᶠ[nhds A] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (show 3 / 4 < dist A (ContinuousLinearMap.id ℝ (Ed d)) by
        rw [dist_eq_norm]; linarith)] with B hB
      rw [invModel, (bumpI d).zero_of_le_dist (by simpa [bumpI] using hB.le)]; exact zero_smul ℝ
          (Ring.inverse B)
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma invModel_eq {A : Ed d →L[ℝ] Ed d} (h : ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 2) :
    invModel A = Ring.inverse A := by
  rw [invModel, (bumpI d).one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact h),
    one_smul]

lemma invModel_eq_zero_of_large (A : Ed d →L[ℝ] Ed d) (h : 2 ≤ ‖A‖) : invModel A = 0 := by
  have h1 : ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have : 3 / 4 ≤ dist A (ContinuousLinearMap.id ℝ (Ed d)) := by
    rw [dist_eq_norm]
    have := norm_sub_norm_le A (ContinuousLinearMap.id ℝ (Ed d))
    linarith
  rw [invModel, (bumpI d).zero_of_le_dist (by simpa [bumpI] using this)]; exact zero_smul ℝ
      (Ring.inverse A)

/-- **Inverse layer.** If `g ∘ G = id` and `‖D^j (G - id)‖ ≤ δ ≤ 1/4` for `j ≤ k`, then
`g` is smooth and `‖D^j (g - id)‖ ≤ C δ` for `j ≤ k`. -/
theorem exists_inverseDiff (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G g : Ed d → Ed d →L[ℝ] Ed d) (δ : ℝ), δ ≤ 1 / 4 →
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ (Ed d)) →
      (∀ j ≤ k, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => G y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ δ) →
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ j ≤ k, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => g y - ContinuousLinearMap.id ℝ (Ed d)) x‖ ≤ C * δ) := by
  have hFb : IsBoundedContDiff (k + 1) (invModel (d := d)) :=
    isBoundedContDiff_of_compact_support contDiff_invModel invModel_eq_zero_of_large (k + 1)
  obtain ⟨BF, hBF0, hBF⟩ := exists_uniform_bound hFb.2
  obtain ⟨C, hC0, hC⟩ := compDiffBound k (Ed d) (Ed d →L[ℝ] Ed d) (Ed d →L[ℝ] Ed d) (max BF 1)
  refine ⟨C, hC0, fun G g δ hδ hG hgG hGb => ?_⟩
  have h0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := fun x => by
    have := hGb 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at this; linarith
  have hg : g = fun x => invModel (G x) := by
    funext x
    have hu := isUnit_of_norm_sub_id_lt ((h0 x).trans_lt (by norm_num))
    rw [invModel_eq ((h0 x).trans (by norm_num))]
    have hm : g x * G x = 1 := by
      rw [ContinuousLinearMap.mul_def, hgG x, ContinuousLinearMap.one_def]
    calc g x = g x * (G x * Ring.inverse (G x)) := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = (g x * G x) * Ring.inverse (G x) := by rw [mul_assoc]
      _ = Ring.inverse (G x) := by rw [hm, one_mul]
  have hid : invModel (ContinuousLinearMap.id ℝ (Ed d)) = ContinuousLinearMap.id ℝ (Ed d) := by
    rw [invModel_eq (by simp), ← ContinuousLinearMap.one_def, Ring.inverse_one]
  refine ⟨hg ▸ contDiff_invModel.comp hG, fun j hj x => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) x)
  have heq : (fun y => g y - ContinuousLinearMap.id ℝ (Ed d)) =
      fun y => invModel (G y) - invModel ((fun _ => ContinuousLinearMap.id ℝ (Ed d)) y) := by
    funext y; rw [hg, hid]
  rw [heq]
  refine hC invModel G (fun _ => ContinuousLinearMap.id ℝ (Ed d)) δ
    (contDiff_invModel.of_le (by exact_mod_cast le_top)) (hG.of_le (by exact_mod_cast le_top))
    contDiff_const (fun i _ hi y => (hBF i hi y).trans (le_max_left _ _)) ?_ ?_ ?_ j hj x
  · intro i hi1 hi y
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hGH : G = fun y => (G y - ContinuousLinearMap.id ℝ (Ed d)) +
        ContinuousLinearMap.id ℝ (Ed d) := by funext y; abel
    rw [hGH, iteratedFDeriv_succ_add_const]
    exact (hGb (i' + 1) hi y).trans ((by linarith : δ ≤ 1).trans (le_max_right _ _))
  · intro i hi1 _ y
    exact (norm_iteratedFDeriv_const_le hi1 _ y).trans (by positivity)
  · exact hGb

end

end MathlibExt.Analysis.Scattering.MetricFieldDifference
