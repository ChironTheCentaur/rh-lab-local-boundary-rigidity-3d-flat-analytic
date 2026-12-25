/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

/-!
# Near-flat metrics have no conjugate points (AH104 / BR1, simplicity rung S2)

For a cometric `G` that is `C²`-close to the identity,

  `‖G x - id‖ ≤ δ`, `‖DG x‖ ≤ δ`, `‖D²G x‖ ≤ δ` for all `x`,  `δ ≤ 1/2`,

and an open `U ⊆ closedBall 0 R` on which every unit geodesic leaves by time `T`, the polar
exponential map has injective (hence onto) derivative on its punctured domain as soon as
`8 δ (1 + T)² ≤ 1` (`metricNoConjugatePointsOn_of_near_flat_of_nonTrapping`, any dimension).

Route (no integrals, no Gronwall exponential):

* `fderiv_metricExp_apply`: `D exp_p(ξ) b = J_x(N) + n • ẋ(N)`, `N = N(ξ)`, `θ = ξ / N`,
  `n = DN(ξ) b`, `J(t) = Dφ_t(p, θ)(0, c)` the Jacobi field with `c = Dθ(ξ) b`.
* The polar Gauss lemma `⟨ξ(N), D exp_p(ξ) b⟩ = n` (`inner_fderiv_metricExp`): if
  `D exp_p(ξ) b = 0` then `n = 0`, so `b = N • c` (`polar_fderiv_identity`) and `J_x(N) = 0`.
* `J = (X, V)` solves `X' = V + f`, `V' = g` with `‖f‖, ‖g‖ ≤ 2 δ (‖X‖ + ‖V‖)` along the unit
  trajectory (`norm_fderiv_hamField_fst_sub_le`, `norm_fderiv_hamField_snd_le`, `‖ξ‖ ≤ 2`).
  A sup bootstrap (`first_order_bootstrap`) gives `‖X(N) - N c‖ ≤ N ‖c‖ / 3`, so `X(N) = 0`
  forces `c = 0` (`eq_zero_of_jacobi_fst_eq_zero`), hence `b = 0`.

On the cube (`d = 3`):

* `metricNoConjugatePointsOn_of_near_flat`: no conjugate points on `Q_{2L}` with the explicit
  non-trapping time `8 √3 L + 1` of `NearFlatSimple3D`, if `8 δ (8 √3 L + 2)² ≤ 1`,
  `δ √3 L ≤ 1/2`, `√3 L ≤ R`.
* `simpleCubeHyps_of_near_flat_explicit` and `simpleCubeHyps_of_nearFlat`: the whole bundle
  `SimpleCubeHyps` of `LocalBoundaryRigidityFlat3D` for a cometric equal to `id` off a closed
  `K ⊆ Q_L` with `‖D^k (G - id)‖ ≤ δ₁` (`k ≤ 2`), `6 L ≤ R`; no named input left.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.NearFlatSimple3D

/-! ## A first-order sup bootstrap -/

section Bootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bootstrap for a perturbed free system.** If `X' = V + f`, `V' = g` on `[0, N]` with
`‖f‖, ‖g‖ ≤ a (‖X‖ + ‖V‖)`, `X 0 = 0`, `V 0 = c` and `a (1 + N)² ≤ 1/4`, then
`‖X N - N c‖ ≤ N ‖c‖ / 3`. -/
theorem first_order_bootstrap {X V f g : ℝ → E} {a N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N)
    (hX : ∀ t ∈ Icc 0 N, HasDerivAt X (V t + f t) t) (hV : ∀ t ∈ Icc 0 N, HasDerivAt V (g t) t)
    (hf : ∀ t ∈ Icc 0 N, ‖f t‖ ≤ a * (‖X t‖ + ‖V t‖))
    (hg : ∀ t ∈ Icc 0 N, ‖g t‖ ≤ a * (‖X t‖ + ‖V t‖)) (hX0 : X 0 = 0) {c : E} (hV0 : V 0 = c)
    (hk : a * (1 + N) ^ 2 ≤ 1 / 4) :
    ‖X N - N • c‖ ≤ N / 3 * ‖c‖ := by
  have hcont : ContinuousOn (fun t => ‖X t‖ + ‖V t‖) (Icc 0 N) := fun t ht =>
    ((hX t ht).continuousAt.norm.add (hV t ht).continuousAt.norm).continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hN) hcont
  set S := ‖X s‖ + ‖V s‖ with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hle : ∀ t ∈ Icc 0 N, ‖X t‖ + ‖V t‖ ≤ S := fun t ht => hmax ht
  have hfS : ∀ t ∈ Icc 0 N, ‖f t‖ ≤ a * S := fun t ht =>
    (hf t ht).trans (mul_le_mul_of_nonneg_left (hle t ht) ha)
  have hgS : ∀ t ∈ Icc 0 N, ‖g t‖ ≤ a * S := fun t ht =>
    (hg t ht).trans (mul_le_mul_of_nonneg_left (hle t ht) ha)
  -- `V` drifts by `≤ a S t`
  have hVc : ∀ t ∈ Icc 0 N, ‖V t - c‖ ≤ a * S * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := g) (C := a * S)
      (a := 0) (b := N) (fun t ht => (hV t ht).hasDerivWithinAt)
      (fun t ht => hgS t (Ico_subset_Icc_self ht))
    intro t ht
    have h' := h t ht
    rwa [hV0, sub_zero] at h'
  have haS : 0 ≤ a * S := mul_nonneg ha hS0
  -- `X t - t c` moves at speed `≤ a S (N + 1)`
  have hXc : ∀ t ∈ Icc 0 N, ‖X t - t • c‖ ≤ a * S * (N + 1) * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => X t - t • c)
      (f' := fun t => (V t - c) + f t) (C := a * S * (N + 1)) (a := 0) (b := N)
      (fun t ht => by
        have := (hX t ht).sub ((hasDerivAt_id t).smul_const c)
        rw [one_smul] at this
        refine this.hasDerivWithinAt.congr_deriv ?_
        abel)
      (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        calc ‖V t - c + f t‖ ≤ ‖V t - c‖ + ‖f t‖ := norm_add_le _ _
          _ ≤ a * S * t + a * S := add_le_add (hVc t ht') (hfS t ht')
          _ ≤ a * S * N + a * S := by gcongr; exact ht'.2
          _ = a * S * (N + 1) := by ring)
    intro t ht
    simpa [hX0] using h t ht
  -- hence `S ≤ (4/3) (1 + N) ‖c‖`
  have hSb : S ≤ 4 / 3 * (1 + N) * ‖c‖ := by
    have hs1 : ‖X s‖ ≤ a * S * (N + 1) * N + N * ‖c‖ := by
      calc ‖X s‖ = ‖(X s - s • c) + s • c‖ := by rw [sub_add_cancel]
        _ ≤ ‖X s - s • c‖ + ‖s • c‖ := norm_add_le _ _
        _ ≤ a * S * (N + 1) * s + s * ‖c‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]; exact add_le_add (hXc s hs) le_rfl
        _ ≤ a * S * (N + 1) * N + N * ‖c‖ := by
          have := hs.2
          have h1 : a * S * (N + 1) * s ≤ a * S * (N + 1) * N :=
            mul_le_mul_of_nonneg_left this (by positivity)
          have h2 : s * ‖c‖ ≤ N * ‖c‖ := mul_le_mul_of_nonneg_right this (norm_nonneg c)
          linarith
    have hs2 : ‖V s‖ ≤ ‖c‖ + a * S * N := by
      calc ‖V s‖ = ‖(V s - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖V s - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ a * S * s + ‖c‖ := add_le_add (hVc s hs) le_rfl
        _ ≤ ‖c‖ + a * S * N := by
          have := mul_le_mul_of_nonneg_left hs.2 haS
          linarith
    have hkS : a * (N ^ 2 + 2 * N) * S ≤ 1 / 4 * S := by
      have : a * (N ^ 2 + 2 * N) ≤ 1 / 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hS0
    have : S ≤ (1 + N) * ‖c‖ + a * (N ^ 2 + 2 * N) * S := by
      have := add_le_add hs1 hs2
      rw [← hSdef] at this
      nlinarith
    nlinarith
  have hfin := hXc N (right_mem_Icc.2 hN)
  have hc0 := norm_nonneg c
  calc ‖X N - N • c‖ ≤ a * S * (N + 1) * N := hfin
    _ ≤ a * (4 / 3 * (1 + N) * ‖c‖) * (N + 1) * N := by gcongr
    _ = 4 / 3 * (a * (1 + N) ^ 2) * (N * ‖c‖) := by ring
    _ ≤ 4 / 3 * (1 / 4) * (N * ‖c‖) := by gcongr
    _ = N / 3 * ‖c‖ := by ring

end Bootstrap

/-! ## The derivative of the Hamiltonian field -/

section Field

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)

lemma hasDerivAt_line' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (q v : F) :
    HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q

include hG in
lemma hasDerivAt_hamField_line (q v : Phase d) :
    HasDerivAt (fun s : ℝ => hamField (metricHam G) (q + s • v))
      (fderiv ℝ (hamField (metricHam G)) q v) 0 :=
  (differentiable_hamField_metricHam hG q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line' q v) (by simp)

include hG in
lemma hasDerivAt_fderiv_line (x a : Ed d) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (x + s • a)) (fderiv ℝ (fderiv ℝ G) x a) 0 := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ G) := hG.smooth.fderiv_right (by simp)
  exact ((h2.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line' x a) (by simp)

include hG in
/-- The position part of `D X_H(q) v`: `DG(x)[a] ξ + G(x) w`. -/
lemma fderiv_hamField_fst (q v : Phase d) :
    (fderiv ℝ (hamField (metricHam G)) q v).1 = fderiv ℝ G q.1 v.1 q.2 + G q.1 v.2 := by
  have h1 : HasDerivAt (fun s : ℝ => (hamField (metricHam G) (q + s • v)).1)
      (fderiv ℝ (hamField (metricHam G)) q v).1 0 :=
    (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_hamField_line hG q v)
  have hdiff : Differentiable ℝ G := hG.smooth.differentiable (by simp)
  have hGd : HasDerivAt (fun s : ℝ => G (q.1 + s • v.1)) (fderiv ℝ G q.1 v.1) 0 :=
    (hdiff q.1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line' q.1 v.1) (by simp)
  have h2 := hGd.clm_apply (hasDerivAt_line' q.2 v.2)
  have hfun : (fun s : ℝ => (hamField (metricHam G) (q + s • v)).1) =
      fun s => G (q.1 + s • v.1) (q.2 + s • v.2) := by
    funext s
    simp [hamField, momGrad_metricHam hG]
  rw [hfun] at h1
  have := h1.unique h2
  simpa using this

include hG in
/-- The momentum part of `D X_H(q) v`, paired with `e`. -/
lemma inner_fderiv_hamField_snd (q v : Phase d) (e : Ed d) :
    ⟪(fderiv ℝ (hamField (metricHam G)) q v).2, e⟫ =
      -(1 / 2 * (⟪v.2, fderiv ℝ G q.1 e q.2⟫ +
        ⟪q.2, fderiv ℝ (fderiv ℝ G) q.1 v.1 e q.2 + fderiv ℝ G q.1 e v.2⟫)) := by
  have h0 : HasDerivAt (fun s : ℝ => (hamField (metricHam G) (q + s • v)).2)
      (fderiv ℝ (hamField (metricHam G)) q v).2 0 :=
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_hamField_line hG q v)
  have h1 := h0.inner ℝ (hasDerivAt_const (0 : ℝ) e)
  have hfun : (fun s : ℝ => ⟪(hamField (metricHam G) (q + s • v)).2, e⟫) = fun s =>
      -(1 / 2 * ⟪q.2 + s • v.2, fderiv ℝ G (q.1 + s • v.1) e (q.2 + s • v.2)⟫) := by
    funext s
    simp only [hamField, inner_neg_left]
    rw [inner_posGrad_metricHam hG]
    rfl
  rw [hfun] at h1
  have hDe := ((hasDerivAt_fderiv_line hG q.1 v.1).clm_apply (hasDerivAt_const (0 : ℝ) e)).clm_apply
    (hasDerivAt_line' q.2 v.2)
  have h2 := (((hasDerivAt_line' q.2 v.2).inner ℝ hDe).const_mul (1 / 2)).neg
  have := h1.unique h2
  simp only [inner_zero_right, zero_add, zero_smul, add_zero, map_zero] at this
  rw [this]
  ring

lemma norm_clm₂_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] E) (a b : E) :
    ‖A a b‖ ≤ ‖A‖ * ‖a‖ * ‖b‖ :=
  A.le_opNorm₂ a b

include hG in
/-- `‖(D X_H(q) v)₁ - w‖ ≤ ‖DG‖ ‖a‖ ‖ξ‖ + ‖G - id‖ ‖w‖`. -/
lemma norm_fderiv_hamField_fst_sub_le (q v : Phase d) :
    ‖(fderiv ℝ (hamField (metricHam G)) q v).1 - v.2‖ ≤
      ‖fderiv ℝ G q.1‖ * ‖v.1‖ * ‖q.2‖ + ‖G q.1 - ContinuousLinearMap.id ℝ (Ed d)‖ * ‖v.2‖ := by
  rw [fderiv_hamField_fst hG]
  have he : fderiv ℝ G q.1 v.1 q.2 + G q.1 v.2 - v.2 =
      fderiv ℝ G q.1 v.1 q.2 + (G q.1 - ContinuousLinearMap.id ℝ (Ed d)) v.2 := by
    simp only [sub_apply, ContinuousLinearMap.id_apply]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_clm₂_apply_le _ _ _)
    (ContinuousLinearMap.le_opNorm _ _))

include hG in
/-- `‖(D X_H(q) v)₂‖ ≤ ½ (2 ‖DG‖ ‖w‖ ‖ξ‖ + ‖D²G‖ ‖a‖ ‖ξ‖²)`. -/
lemma norm_fderiv_hamField_snd_le (q v : Phase d) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ a e w : Ed d, ‖fderiv ℝ (fderiv ℝ G) q.1 a e w‖ ≤ β * ‖a‖ * ‖e‖ * ‖w‖) :
    ‖(fderiv ℝ (hamField (metricHam G)) q v).2‖ ≤
      1 / 2 * (2 * (‖fderiv ℝ G q.1‖ * ‖v.2‖ * ‖q.2‖) + β * ‖v.1‖ * ‖q.2‖ ^ 2) := by
  set P := (fderiv ℝ (hamField (metricHam G)) q v).2
  set B := 1 / 2 * (2 * (‖fderiv ℝ G q.1‖ * ‖v.2‖ * ‖q.2‖) + β * ‖v.1‖ * ‖q.2‖ ^ 2)
  have hP := inner_fderiv_hamField_snd hG q v P
  have hsq : ‖P‖ ^ 2 ≤ ‖P‖ * B := by
    rw [← real_inner_self_eq_norm_sq, hP]
    have t1 : |⟪v.2, fderiv ℝ G q.1 P q.2⟫| ≤ ‖v.2‖ * (‖fderiv ℝ G q.1‖ * ‖P‖ * ‖q.2‖) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_clm₂_apply_le _ _ _)
    have t2 : |⟪q.2, fderiv ℝ (fderiv ℝ G) q.1 v.1 P q.2⟫| ≤
        ‖q.2‖ * (β * ‖v.1‖ * ‖P‖ * ‖q.2‖) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact hβ _ _ _)
    have t3 : |⟪q.2, fderiv ℝ G q.1 P v.2⟫| ≤ ‖q.2‖ * (‖fderiv ℝ G q.1‖ * ‖P‖ * ‖v.2‖) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_clm₂_apply_le _ _ _)
    rw [inner_add_right]
    have := neg_abs_le ⟪v.2, fderiv ℝ G q.1 P q.2⟫
    have := neg_abs_le ⟪q.2, fderiv ℝ (fderiv ℝ G) q.1 v.1 P q.2⟫
    have := neg_abs_le ⟪q.2, fderiv ℝ G q.1 P v.2⟫
    have e : ‖P‖ * B = 1 / 2 * (‖v.2‖ * (‖fderiv ℝ G q.1‖ * ‖P‖ * ‖q.2‖) +
        (‖q.2‖ * (β * ‖v.1‖ * ‖P‖ * ‖q.2‖) +
          ‖q.2‖ * (‖fderiv ℝ G q.1‖ * ‖P‖ * ‖v.2‖))) := by
      simp only [B]; ring
    rw [e]
    linarith
  have hB : 0 ≤ B := by
    have := (fderiv ℝ G q.1).opNorm_nonneg
    have := norm_nonneg v.1
    have := norm_nonneg v.2
    have := norm_nonneg q.2
    simp only [B]; positivity
  rcases (norm_nonneg P).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hB
  · nlinarith

end Field

/-! ## One trajectory: `J_x(N) = 0` forces `J ≡ 0` -/

section Trajectory

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG hR in
/-- **Near-flat Jacobi fields do not vanish at positive time.** Along a unit trajectory from
`(p, θ)` that stays in `closedBall 0 R` up to time `N > 0`, with `‖G - id‖, ‖DG‖, ‖D²G‖ ≤ δ`,
`δ ≤ 1/2` and `8 δ (1 + N)² ≤ 1`, the Jacobi field with initial data `(0, c)` has
`J_x(N) = 0` only for `c = 0`. -/
theorem eq_zero_of_jacobi_fst_eq_zero {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hG2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖)
    (hδ : δ ≤ 1 / 2) {p θ c : Ed d}
    (hθ : metricHam G (p, θ) = 1 / 2) {N : ℝ} (hN : 0 < N)
    (hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R)
    (hk : 8 * δ * (1 + N) ^ 2 ≤ 1) (hJ : (metricJacobi hG hR p θ c N).1 = 0) : c = 0 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG0 0)
  have hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  set J := metricJacobi hG hR p θ c
  set D : ℝ → Phase d →L[ℝ] Phase d := fun t =>
    fderiv ℝ (hamField (metricHam G)) (metricFlow hG hR t (p, θ))
  have hJd : ∀ t ∈ Icc 0 N, HasDerivAt J (D t (J t)) t := fun t ht =>
    hasDerivAt_metricJacobi hG hR hq (hball t ht)
  have hξ : ∀ t, ‖(metricFlow hG hR t (p, θ)).2‖ ≤ 2 := fun t => by
    have h := metricFlow_unitSpeed hG hR hθ t
    rw [real_inner_comm] at h
    have := norm_sq_le_two_of_unit (hG0 _) hδ h
    nlinarith [norm_nonneg (metricFlow hG hR t (p, θ)).2]
  have hX : ∀ t ∈ Icc 0 N, HasDerivAt (fun t => (J t).1)
      ((J t).2 + ((D t (J t)).1 - (J t).2)) t := fun t ht => by
    have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t (hJd t ht)
    rw [add_sub_cancel]
    exact this
  have hV : ∀ t ∈ Icc 0 N, HasDerivAt (fun t => (J t).2) (D t (J t)).2 t := fun t ht =>
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt t (hJd t ht)
  have hf : ∀ t ∈ Icc 0 N, ‖(D t (J t)).1 - (J t).2‖ ≤ 2 * δ * (‖(J t).1‖ + ‖(J t).2‖) := by
    intro t _
    have h := norm_fderiv_hamField_fst_sub_le hG (metricFlow hG hR t (p, θ)) (J t)
    have h1 := hG1 (metricFlow hG hR t (p, θ)).1
    have h0 := hG0 (metricFlow hG hR t (p, θ)).1
    have h2 := hξ t
    have hn1 := norm_nonneg (J t).1
    have hn2 := norm_nonneg (J t).2
    have a1 : ‖fderiv ℝ G (metricFlow hG hR t (p, θ)).1‖ * ‖(J t).1‖ *
        ‖(metricFlow hG hR t (p, θ)).2‖ ≤ δ * ‖(J t).1‖ * 2 := by gcongr
    have a2 : ‖G (metricFlow hG hR t (p, θ)).1 - ContinuousLinearMap.id ℝ (Ed d)‖ * ‖(J t).2‖ ≤
        δ * ‖(J t).2‖ := by gcongr
    have : δ * ‖(J t).2‖ ≤ 2 * δ * ‖(J t).2‖ := by nlinarith
    exact h.trans (by nlinarith)
  have hg : ∀ t ∈ Icc 0 N, ‖(D t (J t)).2‖ ≤ 2 * δ * (‖(J t).1‖ + ‖(J t).2‖) := by
    intro t _
    have h := norm_fderiv_hamField_snd_le hG (metricFlow hG hR t (p, θ)) (J t) hδ0
      (hG2 (metricFlow hG hR t (p, θ)).1)
    have h1 := hG1 (metricFlow hG hR t (p, θ)).1
    have h2 := hξ t
    have hn1 := norm_nonneg (J t).1
    have hn2 := norm_nonneg (J t).2
    have hξ0 := norm_nonneg (metricFlow hG hR t (p, θ)).2
    have a1 : ‖fderiv ℝ G (metricFlow hG hR t (p, θ)).1‖ * ‖(J t).2‖ *
        ‖(metricFlow hG hR t (p, θ)).2‖ ≤ δ * ‖(J t).2‖ * 2 := by gcongr
    have a2 : δ * ‖(J t).1‖ * ‖(metricFlow hG hR t (p, θ)).2‖ ^ 2 ≤ δ * ‖(J t).1‖ * 2 ^ 2 := by
      gcongr
    exact h.trans (by nlinarith)
  have hJ0 : J 0 = (0, c) := metricJacobi_zero hG hR p θ c
  have hboot := first_order_bootstrap (a := 2 * δ) (by positivity) hN.le hX hV hf hg
    (by simp [hJ0]) (c := c) (by simp [hJ0]) (by nlinarith)
  rw [hJ, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hN.le] at hboot
  have hc : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
  exact norm_eq_zero.1 hc

end Trajectory

/-! ## The derivative of the polar exponential map -/

section Polar

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG in
/-- **Polar identity:** `b = N • Dθ(ξ) b + DN(ξ) b • θ`, from `ξ = N(ξ) • θ(ξ)`. -/
lemma polar_fderiv_identity {p ξ : Ed d} (hξ : ξ ≠ 0) (b : Ed d) :
    metricNorm G p ξ • fderiv ℝ (metricDir G p) ξ b +
      fderiv ℝ (metricNorm G p) ξ b • metricDir G p ξ = b := by
  have hdir := ((contDiffAt_metricDir hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have hN := ((contDiffAt_metricNorm hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasFDerivAt (fun ξ' => metricNorm G p ξ' • metricDir G p ξ') _ ξ := hN.smul hdir
  have hfun : (fun ξ' => metricNorm G p ξ' • metricDir G p ξ') = fun ξ' => ξ' :=
    funext fun ξ' => smul_metricDir hG p ξ'
  rw [hfun] at h1
  have h := congrArg (fun A : Ed d →L[ℝ] Ed d => A b) (h1.unique (hasFDerivAt_id ξ))
  simpa using h

/-- **`D exp_p(ξ) b = J_x(N) + DN(ξ) b • ẋ(N)`**, `J` the Jacobi field with initial data
`(0, Dθ(ξ) b)`. -/
theorem fderiv_metricExp_apply {p ξ : Ed d} (hξ : ξ ≠ 0)
    (hball : ∀ t ∈ Icc 0 (metricNorm G p ξ),
      ‖(metricFlow hG hR t (p, metricDir G p ξ)).1‖ ≤ R) (b : Ed d) :
    fderiv ℝ (metricExp hG hR p) ξ b =
      (metricJacobi hG hR p (metricDir G p ξ) (fderiv ℝ (metricDir G p) ξ b)
          (metricNorm G p ξ)).1 +
        fderiv ℝ (metricNorm G p) ξ b •
          G (metricFlow hG hR (metricNorm G p ξ) (p, metricDir G p ξ)).1
            (metricFlow hG hR (metricNorm G p ξ) (p, metricDir G p ξ)).2 := by
  set N := metricNorm G p ξ
  set θ := metricDir G p ξ
  set q0 : Phase d := (p, θ)
  set F : Phase d × ℝ → Ed d := fun z => (metricFlow hG hR z.2 z.1).1
  set A := fderiv ℝ F (q0, N)
  have hF : Differentiable ℝ F := (contDiff_metricFlow_fst hG hR 1).differentiable one_ne_zero
  have hdir := ((contDiffAt_metricDir hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have hN := ((contDiffAt_metricNorm hG p hξ 1).differentiableAt (by norm_num)).hasFDerivAt
  have hι := ((hasFDerivAt_const p ξ).prodMk hdir).prodMk hN
  have hexp : HasFDerivAt (metricExp hG hR p) (A.comp
      (((0 : Ed d →L[ℝ] Ed d).prod (fderiv ℝ (metricDir G p) ξ)).prod
        (fderiv ℝ (metricNorm G p) ξ))) ξ := by
    have h := (hF (q0, N)).hasFDerivAt.comp ξ hι
    exact h
  rw [hexp.fderiv]
  set θ' := fderiv ℝ (metricDir G p) ξ b
  set N' := fderiv ℝ (metricNorm G p) ξ b
  have hsplit : A ((0, θ'), N') = A ((0, θ'), 0) + A (0, N') := by
    rw [← map_add]; congr 1; ext <;> simp
  have hA1 : A ((0, θ'), 0) = (fderiv ℝ (metricFlow hG hR N) q0 (0, θ')).1 := by
    have hl : HasDerivAt (fun u : ℝ => ((q0 + u • ((0 : Ed d), θ'), N) : Phase d × ℝ))
        (((0 : Ed d), θ'), (0 : ℝ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), θ')).const_add q0 |>.congr_deriv
        (by simp)).prodMk (hasDerivAt_const 0 N)
    have h1 := (hF (q0, N)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hl2 : HasDerivAt (fun u : ℝ => q0 + u • ((0 : Ed d), θ')) ((0 : Ed d), θ') 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), θ')).const_add q0 |>.congr_deriv (by simp)
    have h2 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp q0
      (differentiableAt_metricFlow hG hR N q0).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl2 (by simp)
    exact h1.unique h2
  have hq : metricHam G q0 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [metricHam_metricDir hG hξ]; norm_num
  have hNn : 0 ≤ N := (metricNorm_pos hG hξ).le
  have hA2 : A (0, N') = N' • G (metricFlow hG hR N q0).1 (metricFlow hG hR N q0).2 := by
    have hl : HasDerivAt (fun u : ℝ => ((q0, N + u * N') : Phase d × ℝ)) ((0 : Phase d), N') 0 :=
      (hasDerivAt_const 0 q0).prodMk (((hasDerivAt_id (0 : ℝ)).mul_const N').const_add N
        |>.congr_deriv (by simp))
    have h1 := (hF (q0, N)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hv := metricFlow_velocity hG hR hq (t := N) (hball N ⟨hNn, le_rfl⟩)
    have hg : HasDerivAt (fun u : ℝ => N + u * N') N' 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const N').const_add N |>.congr_deriv (by simp)
    have h2 := hv.scomp_of_eq 0 hg (by simp)
    exact h1.unique h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply]
  rw [hsplit, hA1, hA2, metricJacobi_eq_fderiv]

end Polar

/-! ## No conjugate points -/

section NoConjugate

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG hR in
/-- **Pointwise:** `D exp_p(ξ)` is injective on the punctured domain of `U ⊆ closedBall 0 R`
when `N(ξ) ≤ T` and `8 δ (1 + T)² ≤ 1`. -/
theorem injective_fderiv_metricExp_of_near_flat {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hG2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖)
    (hδ : δ ≤ 1 / 2) {U : Set (Ed d)}
    (hUb : U ⊆ closedBall 0 R) {T : ℝ} (hk : 8 * δ * (1 + T) ^ 2 ≤ 1) {p : Ed d} (hp : p ∈ U)
    {ξ : Ed d} (hξ : ξ ∈ metricPolarDomain hG hR p U) (hNT : metricNorm G p ξ ≤ T) :
    Injective (fderiv ℝ (metricExp hG hR p) ξ) := by
  have hξ0 : ξ ≠ 0 := hξ.1
  set N := metricNorm G p ξ with hNdef
  set θ := metricDir G p ξ with hθdef
  have hN : 0 < N := metricNorm_pos hG hξ0
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG0 0)
  have hθu : metricHam G (p, θ) = 1 / 2 := metricHam_metricDir hG hξ0
  have hin : ∀ t ∈ Icc 0 N, (metricFlow hG hR t (p, θ)).1 ∈ U := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hp
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hξ.2 _ hs
      rwa [metricExp_smul hG hR p ξ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  have hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R := fun t ht => by
    have := hUb (hin t ht)
    rwa [mem_closedBall, dist_zero_right] at this
  have hkN : 8 * δ * (1 + N) ^ 2 ≤ 1 := by
    have : (1 + N) ^ 2 ≤ (1 + T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  refine (injective_iff_map_eq_zero (fderiv ℝ (metricExp hG hR p) ξ)).2 fun b hb => ?_
  have hgauss := inner_fderiv_metricExp hG hR hξ0 hball b
  rw [hb, inner_zero_right] at hgauss
  have hD := fderiv_metricExp_apply hG hR hξ0 hball b
  rw [hb, ← hgauss, zero_smul, add_zero] at hD
  have hc := eq_zero_of_jacobi_fst_eq_zero hG hR hG0 hG1 hG2 hδ hθu hN hball hkN hD.symm
  have hpol := polar_fderiv_identity hG (p := p) hξ0 b
  rw [hc, ← hgauss, smul_zero, zero_smul, add_zero] at hpol
  exact hpol.symm

include hG hR in
/-- **No conjugate points for near-flat metrics** on any `U ⊆ closedBall 0 R` that is
non-trapping by time `T`, if `‖G - id‖, ‖DG‖, ‖D²G‖ ≤ δ ≤ 1/2` and `8 δ (1 + T)² ≤ 1`. -/
theorem metricNoConjugatePointsOn_of_near_flat_of_nonTrapping {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hG2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖)
    (hδ : δ ≤ 1 / 2) {U : Set (Ed d)}
    (hUb : U ⊆ closedBall 0 R) {T : ℝ} (hNT : IsMetricNonTrappingOn hG hR U T)
    (hk : 8 * δ * (1 + T) ^ 2 ≤ 1) :
    MetricNoConjugatePointsOn hG hR U := by
  intro p hp ξ hξ
  have h := injective_fderiv_metricExp_of_near_flat hG hR hG0 hG1 hG2 hδ hUb hk hp hξ
    (metricNorm_lt_of_nonTrapping hG hR hNT hp hξ).le
  exact LinearMap.injective_iff_surjective.1 (by exact h)

end NoConjugate

/-! ## The cube `Q_{2L}` and the bundle `SimpleCubeHyps` -/

section Cube

open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D
open MathlibExt.Analysis.Scattering.NearFlatSimpleCube3D

local notation "E3" => Ed 3

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG hR in
/-- **No conjugate points on `Q_{2L}`** for a `C²`-near-flat cometric:
`‖G - id‖, ‖DG‖, ‖D²G‖ ≤ δ ≤ 1/2`, `δ √3 L ≤ 1/2`, `√3 L ≤ R`, `8 δ (8 √3 L + 2)² ≤ 1`. -/
theorem metricNoConjugatePointsOn_of_near_flat {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ E3‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hG2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖)
    (hδ : δ ≤ 1 / 2) {L : ℝ}
    (hLR : Real.sqrt 3 * L ≤ R) (hδL : δ * (Real.sqrt 3 * L) ≤ 1 / 2)
    (hk : 8 * δ * (8 * (Real.sqrt 3 * L) + 2) ^ 2 ≤ 1) :
    MetricNoConjugatePointsOn hG hR (openCube 3 (2 * L)) := by
  have hd : (0 : ℕ) < 3 := by norm_num
  have hcast : Real.sqrt ((3 : ℕ) : ℝ) * (2 * L / 2) = Real.sqrt 3 * L := by
    rw [show 2 * L / 2 = L by ring]; norm_num
  have hNTU := isMetricNonTrappingOn_openCube_of_near_flat hG hR hd hG0 hG1 hδ
    (L := 2 * L) (by rw [hcast]; exact hLR) (by rw [hcast]; exact hδL)
  rw [hcast] at hNTU
  have hUb : openCube 3 (2 * L) ⊆ closedBall 0 R := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_of_mem_openCube hd hz
    rw [hcast] at this
    exact this.trans hLR
  refine metricNoConjugatePointsOn_of_near_flat_of_nonTrapping hG hR hG0 hG1 hG2 hδ hUb hNTU ?_
  have : 1 + (8 * (Real.sqrt 3 * L) + 1) = 8 * (Real.sqrt 3 * L) + 2 := by ring
  rw [this]; exact hk

lemma norm_fderiv_fderiv_apply_le_of_iteratedFDeriv {δ : ℝ}
    (h : ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) (x a e w : E3) :
    ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖ := by
  set F : E3 → E3 →L[ℝ] E3 := fun y => G y - ContinuousLinearMap.id ℝ E3
  have hF : fderiv ℝ F = fderiv ℝ G := by
    funext y; exact fderiv_sub_const _
  have h2 : fderiv ℝ (fderiv ℝ G) x a e = iteratedFDeriv ℝ 2 F x ![a, e] := by
    rw [iteratedFDeriv_two_apply, hF]; rfl
  have hm := (iteratedFDeriv ℝ 2 F x).le_opNorm ![a, e]
  rw [Fin.prod_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hδ := h 2 (by norm_num) x
  calc ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ ‖fderiv ℝ (fderiv ℝ G) x a e‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 F x ![a, e]‖ * ‖w‖ := by rw [h2]
    _ ≤ (‖iteratedFDeriv ℝ 2 F x‖ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
    _ ≤ (δ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
    _ = δ * ‖a‖ * ‖e‖ * ‖w‖ := by ring

include hG hR in
/-- **`SimpleCubeHyps` for a near-flat metric, explicit constants, no named input.**
`G = id` off a closed `K ⊆ Q_L`, `‖G - id‖, ‖DG‖, ‖D²G‖ ≤ δ ≤ 1/2`, `δ √3 L ≤ 1/2`,
`8 δ (8 √3 L + 2)² ≤ 1`, `6 L ≤ R`. -/
theorem simpleCubeHyps_of_near_flat_explicit {L : ℝ} (hL : 0 < L) (hLR : 6 * L ≤ R)
    {g : AnisoMatR 3} (hgc : Continuous g) (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    {K : Set E3} (hK : IsClosed K) (hKQ : K ⊆ openCube 3 L)
    (hGK : ∀ z ∉ K, G z = ContinuousLinearMap.id ℝ E3) {δ : ℝ}
    (hG0 : ∀ x, ‖G x - ContinuousLinearMap.id ℝ E3‖ ≤ δ) (hG1 : ∀ x, ‖fderiv ℝ G x‖ ≤ δ)
    (hG2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ G) x a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖)
    (hδ : δ ≤ 1 / 2)
    (hδL : δ * (Real.sqrt 3 * L) ≤ 1 / 2) (hk : 8 * δ * (8 * (Real.sqrt 3 * L) + 2) ^ 2 ≤ 1) :
    SimpleCubeHyps hG hR g L := by
  have h3 := sqrt_three_le_two
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hLR' : Real.sqrt 3 * L ≤ R := by nlinarith
  exact simpleCubeHyps_of_noConjugatePoints hG hR hL hLR hgc hg hK hKQ hGK hG0 hG1 hδ hδL
    (metricNoConjugatePointsOn_of_near_flat hG hR hG0 hG1 hG2 hδ hLR' hδL hk)

/-- **`SimpleCubeHyps` for every `C²`-near-flat metric** (rung S3, the target of BR1's
simplicity bundle): for `0 < L`, `6 L ≤ R` there is `δ₁ > 0` such that every cometric `G`
equal to `id` off a closed `K ⊆ Q_L` with `‖D^k (G - id)‖ ≤ δ₁` (`k ≤ 2`) gives
`SimpleCubeHyps hG hR g L` for its inverse `g`. -/
theorem simpleCubeHyps_of_nearFlat {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hLR : 6 * L ≤ R) :
    ∃ δ₁ > 0, ∀ {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {g : AnisoMatR 3},
      Continuous g → (∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) →
      ∀ {K : Set E3}, IsClosed K → K ⊆ openCube 3 L →
      (∀ z ∉ K, G z = ContinuousLinearMap.id ℝ E3) →
      (∀ k : ℕ, k ≤ 2 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ₁) →
      SimpleCubeHyps hG hR g L := by
  set a := Real.sqrt 3 * L with ha
  have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg 3) hL.le
  set δ₁ := min (1 / 2) (min (1 / (2 * (a + 1))) (1 / (8 * (8 * a + 2) ^ 2))) with hδ₁
  have hpos1 : 0 < 1 / (2 * (a + 1)) := by positivity
  have hpos2 : 0 < 1 / (8 * (8 * a + 2) ^ 2) := by positivity
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) (lt_min hpos1 hpos2)
  have hδ₁h : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁a : δ₁ ≤ 1 / (2 * (a + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁k : δ₁ ≤ 1 / (8 * (8 * a + 2) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₁, hδ₁0, fun {G} hG {g} hgc hg {K} hK hKQ hGK h => ?_⟩
  have hδL : δ₁ * a ≤ 1 / 2 := by
    have h1 : δ₁ * (2 * (a + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hδ₁a; exact hδ₁a
    nlinarith
  have hk : 8 * δ₁ * (8 * a + 2) ^ 2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hδ₁k; linarith
  exact simpleCubeHyps_of_near_flat_explicit hG hR hL hLR hgc hg hK hKQ hGK
    (norm_sub_id_le_of_iteratedFDeriv h) (norm_fderiv_le_of_iteratedFDeriv h)
    (norm_fderiv_fderiv_apply_le_of_iteratedFDeriv h) hδ₁h hδL hk

end Cube

end MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D
