/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
public import MathlibExt.Analysis.Scattering.MetricCrokeVolume3D

/-!
# Santaló transport and Croke's volume corollary from tangential boundary data (G5b piece C2)

`volume_eq_of_travelTime_eq` (G5a) and `volume_eq_of_unitTravelTime_eq` (G5-unit) assume that the
two cometrics agree on all of `∂Q_L`. Boundary distances cannot give that (they are invariant
under diffeomorphisms fixing `∂Q`; see `MetricBoundaryDetermination3D`): they give only the
**tangential block** of `g = G⁻¹` on each open face. This file shows that the tangential block is
enough for the volume corollary. No gauge is used.

The Santaló boundary measure of face `(i, s)` is `|(G(y) ξ)_i| dy dξ` on inflow data with energy in
`[a, b]`. It depends on more than the tangential block, but it is **transported** to the other
metric's measure by an explicit map `faceTransport` that keeps the base point `y` and the
tangential covector `ξ_j` (`j ≠ i`), and moves the normal component `ξ_i` to the root of the other
metric's energy equation on the inflow branch.

* C2-1 `lintegral_qbranch_transport`: for `H = ½ (A x² + 2 B x + C)` the inflow branch
  `σ (A x + B) < 0` maps onto `(min H, ∞)`; two quadratics with the same minimum have
  corresponding measures `|H'| dx` (one-dimensional change of variables).
* C2-2 `qmin_eq_of_tangential`: along the normal line through `ξ`, the minimum of the energy is
  `½ ⟨ξ⁰, u⟩` with `u = G ξ*` tangent; `g u` is fixed on tangent directions, so the minimum is
  a function of the tangential block of `g` alone.
* C2-3 `lintegral_inflowFibre_transport`: fibre transport, by Fubini along coordinate lines.
* C2-4 `lintegral_santaloFace_transport`: face transport of the Santaló measure.
* C2-5 `volume_eq_of_travelTime_eq_tangential` (band data) and
  `volume_eq_of_unitTravelTime_eq_tangential` (unit data): two metrics with the same tangential
  blocks on the open faces and `τ₂ ∘ faceTransport = τ₁` on inflow data give `Q_L` the same
  Riemannian volume.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricSantaloTransport3D

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

/-- The quadratic `½ (A x² + 2 B x + C)`. -/
noncomputable def qh (A B C x : ℝ) : ℝ := 1 / 2 * (A * x ^ 2 + 2 * B * x + C)
/-- Its minimum `½ (C - B² / A)`. -/
noncomputable def qmin (A B C : ℝ) : ℝ := 1 / 2 * (C - B ^ 2 / A)
/-- Inverse on the branch `σ (A x + B) < 0`. -/
noncomputable def qinv (σ A B C E : ℝ) : ℝ := (-B - σ * Real.sqrt (A * (2 * E - C) + B ^ 2)) / A
/-- Inflow branch with energy in `[a, b]`. -/
def qbranch (σ A B C a b : ℝ) : Set ℝ := {x | σ * (A * x + B) < 0 ∧ qh A B C x ∈ Icc a b}

variable {σ A B C : ℝ}

lemma qh_disc (A B C x : ℝ) (_hA : A ≠ 0) : A * (2 * qh A B C x - C) + B ^ 2 = (A * x + B) ^ 2 := by
  unfold qh; ring

lemma qinv_qh (hσ : σ ^ 2 = 1) (hA : 0 < A) {x : ℝ} (hx : σ * (A * x + B) < 0) :
    qinv σ A B C (qh A B C x) = x := by
  unfold qinv
  rw [qh_disc A B C x hA.ne', Real.sqrt_sq_eq_abs]
  have hσ' : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have habs : |A * x + B| = -σ * (A * x + B) := by
    rcases hσ' with h | h <;> subst h
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [habs]
  have : -B - σ * (-σ * (A * x + B)) = A * x := by linear_combination (A * x + B) * hσ
  rw [this]; field_simp

lemma qmin_lt_qh (hA : 0 < A) {x : ℝ} (hx : A * x + B ≠ 0) : qmin A B C < qh A B C x := by
  unfold qmin qh
  have : 0 < (A * x + B) ^ 2 := by positivity
  have e : 1 / 2 * (A * x ^ 2 + 2 * B * x + C) - 1 / 2 * (C - B ^ 2 / A) =
      (A * x + B) ^ 2 / (2 * A) := by
    field_simp; ring
  have : 0 < (A * x + B) ^ 2 / (2 * A) := by positivity
  linarith

lemma qinv_spec (hσ : σ ^ 2 = 1) (hA : 0 < A) {E : ℝ} (hE : qmin A B C < E) :
    σ * (A * qinv σ A B C E + B) < 0 ∧ qh A B C (qinv σ A B C E) = E := by
  have hD : 0 < A * (2 * E - C) + B ^ 2 := by
    unfold qmin at hE
    have h1 : -(B ^ 2 / A) < 2 * E - C := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hA
    rw [mul_neg, mul_div_cancel₀ _ hA.ne'] at h2
    linarith
  have hlin : A * qinv σ A B C E + B = -σ * Real.sqrt (A * (2 * E - C) + B ^ 2) := by
    unfold qinv; field_simp; ring
  have hs := Real.sq_sqrt hD.le
  have hsp := Real.sqrt_pos.2 hD
  refine ⟨?_, ?_⟩
  · rw [hlin]; nlinarith
  · have h2 : 2 * A * qh A B C (qinv σ A B C E) = (A * qinv σ A B C E + B) ^ 2 + A * C - B ^ 2 := by
      unfold qh; ring
    rw [hlin, mul_pow, neg_sq, hσ, one_mul, hs] at h2
    have : 2 * A * qh A B C (qinv σ A B C E) = 2 * A * E := by rw [h2]; ring
    exact mul_left_cancel₀ (by positivity) this

lemma image_qbranch (hσ : σ ^ 2 = 1) (hA : 0 < A) (a b : ℝ) :
    qh A B C '' qbranch σ A B C a b = Ioi (qmin A B C) ∩ Icc a b := by
  ext E; constructor
  · rintro ⟨x, ⟨hx, hab⟩, rfl⟩
    exact ⟨qmin_lt_qh hA (fun h => by rw [h, mul_zero] at hx; exact lt_irrefl _ hx), hab⟩
  · rintro ⟨hm, hab⟩
    obtain ⟨h1, h2⟩ := qinv_spec (B := B) (C := C) hσ hA hm
    exact ⟨qinv σ A B C E, ⟨h1, by rw [h2]; exact hab⟩, h2⟩

lemma measurableSet_qbranch (σ A B C a b : ℝ) : MeasurableSet (qbranch σ A B C a b) := by
  have hc : Continuous (qh A B C) := by unfold qh; fun_prop
  exact (measurableSet_lt (measurable_const.mul ((measurable_const.mul measurable_id).add
    measurable_const)) measurable_const).inter
    (measurableSet_Icc.preimage hc.measurable)

lemma lintegral_qbranch (hσ : σ ^ 2 = 1) (hA : 0 < A) (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ E in Ioi (qmin A B C) ∩ Icc a b, g E =
      ∫⁻ x in qbranch σ A B C a b, ENNReal.ofReal |A * x + B| * g (qh A B C x) := by
  rw [← image_qbranch hσ hA a b]
  refine lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_qbranch σ A B C a b)
    (fun x _ => ?_) ?_ g
  · have : HasDerivAt (qh A B C) (A * x + B) x := by
      unfold qh
      have := (((hasDerivAt_pow 2 x).const_mul A).add
        ((hasDerivAt_id x).const_mul (2 * B))).add_const C
      convert this.const_mul (1 / 2 : ℝ) using 1
      · simp
      · ring
    exact this.hasDerivWithinAt
  · intro x hx y hy hxy
    rw [← qinv_qh (C := C) hσ hA hx.1, ← qinv_qh (C := C) hσ hA hy.1, hxy]

/-- **1D Santaló transport.** Two quadratics with the same minimum: the inflow-branch measures
`|h_k'| dx` correspond under `x ↦ ψ₂(h₁ x)`. -/
theorem lintegral_qbranch_transport (hσ : σ ^ 2 = 1) {A₁ B₁ C₁ A₂ B₂ C₂ : ℝ} (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hm : qmin A₁ B₁ C₁ = qmin A₂ B₂ C₂) (a b : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in qbranch σ A₂ B₂ C₂ a b, ENNReal.ofReal |A₂ * x + B₂| * F x =
      ∫⁻ x in qbranch σ A₁ B₁ C₁ a b,
        ENNReal.ofReal |A₁ * x + B₁| * F (qinv σ A₂ B₂ C₂ (qh A₁ B₁ C₁ x)) := by
  rw [← lintegral_qbranch hσ hA₁ a b (fun E => F (qinv σ A₂ B₂ C₂ E)), hm,
    lintegral_qbranch hσ hA₂ a b]
  refine setLIntegral_congr_fun (measurableSet_qbranch σ A₂ B₂ C₂ a b) fun x hx => ?_
  rw [qinv_qh hσ hA₂ hx.1]


variable {d : ℕ}

/-- `ξ` with its `i`-th coordinate replaced by `t`. -/
noncomputable def coordUpd (ξ : Ed d) (i : Fin d) (t : ℝ) : Ed d :=
  WithLp.toLp 2 (Function.update ξ.ofLp i t)

lemma coordUpd_apply (ξ : Ed d) (i j : Fin d) (t : ℝ) :
    coordUpd ξ i t j = if j = i then t else ξ j := by
  simp [coordUpd, Function.update_apply]

lemma coordUpd_eq (ξ : Ed d) (i : Fin d) (t : ℝ) :
    coordUpd ξ i t = coordUpd ξ i 0 + t • EuclideanSpace.single i 1 := by
  ext j; by_cases h : j = i <;> simp [coordUpd_apply, h]

lemma coordUpd_coordUpd (ξ : Ed d) (i : Fin d) (t t' : ℝ) :
    coordUpd (coordUpd ξ i t) i t' = coordUpd ξ i t' := by
  ext j; by_cases h : j = i <;> simp [coordUpd_apply, h]

lemma coordUpd_self (ξ : Ed d) (i : Fin d) : coordUpd ξ i (ξ i) = ξ := by
  ext j; by_cases h : j = i <;> simp [coordUpd_apply, h]

/-- Coefficients of `t ↦ ½ ⟨ξ(t), M ξ(t)⟩` along the `i`-th coordinate line through `ξ`. -/
noncomputable def cA (M : Ed d →L[ℝ] Ed d) (i : Fin d) : ℝ :=
  ⟪EuclideanSpace.single i 1, M (EuclideanSpace.single i 1)⟫
noncomputable def cB (M : Ed d →L[ℝ] Ed d) (i : Fin d) (ξ : Ed d) : ℝ :=
  ⟪EuclideanSpace.single i 1, M (coordUpd ξ i 0)⟫
noncomputable def cC (M : Ed d →L[ℝ] Ed d) (i : Fin d) (ξ : Ed d) : ℝ :=
  ⟪coordUpd ξ i 0, M (coordUpd ξ i 0)⟫

lemma cB_coordUpd (M : Ed d →L[ℝ] Ed d) (i : Fin d) (ξ : Ed d) (t : ℝ) :
    cB M i (coordUpd ξ i t) = cB M i ξ := by simp [cB, coordUpd_coordUpd]
lemma cC_coordUpd (M : Ed d →L[ℝ] Ed d) (i : Fin d) (ξ : Ed d) (t : ℝ) :
    cC M i (coordUpd ξ i t) = cC M i ξ := by simp [cC, coordUpd_coordUpd]

variable {M : Ed d →L[ℝ] Ed d}

lemma apply_coordUpd_i (i : Fin d) (ξ : Ed d) (t : ℝ) :
    (M (coordUpd ξ i t)) i = cA M i * t + cB M i ξ := by
  have h : ∀ w : Ed d, w i = ⟪EuclideanSpace.single i (1 : ℝ), w⟫ := fun w => by
    simp [EuclideanSpace.inner_single_left]
  rw [h, coordUpd_eq, map_add, map_smul, inner_add_right, inner_smul_right]
  simp only [cA, cB]; ring

lemma ham_coordUpd (hs : ∀ u w, ⟪M u, w⟫ = ⟪u, M w⟫) (i : Fin d) (ξ : Ed d) (t : ℝ) :
    1 / 2 * ⟪coordUpd ξ i t, M (coordUpd ξ i t)⟫ = qh (cA M i) (cB M i ξ) (cC M i ξ) t := by
  rw [coordUpd_eq ξ i t]
  set u := coordUpd ξ i 0
  set e : Ed d := EuclideanSpace.single i 1
  have h1 : ⟪u, M e⟫ = ⟪e, M u⟫ := by rw [← hs, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, qh, cA, cB, cC, h1, conj_trivial]
  ring

lemma cA_pos {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (y : Ed d) (i : Fin d) :
    0 < cA (G y) i := by
  have := hG.pos y (EuclideanSpace.single i 1) (by simp)
  rw [cA]; exact this

lemma qh_neg_div (A B C : ℝ) (hA : A ≠ 0) : qh A B C (-B / A) = qmin A B C := by
  unfold qh qmin; field_simp; ring

/-- Twice the tangential minimum is `⟨ξ⁰, u⟩` with `u = M ξ*`, `ξ* = coordUpd ξ i (-B/A)`. -/
lemma two_qmin_eq {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (y : Ed d) (i : Fin d)
    (ξ : Ed d) :
    2 * qmin (cA (G y) i) (cB (G y) i ξ) (cC (G y) i ξ) =
      ⟪coordUpd ξ i 0, G y (coordUpd ξ i (-cB (G y) i ξ / cA (G y) i))⟫ ∧
    (G y (coordUpd ξ i (-cB (G y) i ξ / cA (G y) i))) i = 0 := by
  have hA := (cA_pos hG y i).ne'
  set t := -cB (G y) i ξ / cA (G y) i
  have hs : ∀ u w, ⟪G y u, w⟫ = ⟪u, G y w⟫ := hG.symm y
  have hui : (G y (coordUpd ξ i t)) i = 0 := by
    rw [apply_coordUpd_i]; simp only [t]; field_simp; ring
  refine ⟨?_, hui⟩
  rw [← qh_neg_div _ _ _ hA, ← ham_coordUpd hs]
  have h0 : ⟪(EuclideanSpace.single i 1 : Ed d), G y (coordUpd ξ i t)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [hui]
  have hdec : ⟪coordUpd ξ i t, G y (coordUpd ξ i t)⟫ = ⟪coordUpd ξ i 0, G y (coordUpd ξ i t)⟫ := by
    nth_rewrite 1 [coordUpd_eq ξ i t]
    rw [inner_add_left, inner_smul_left, h0]; simp
  rw [hdec]; ring

/-- **C2-2: equal tangential blocks give equal tangential minima.** -/
theorem qmin_eq_of_tangential {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp) {y : Ed d} {i : Fin d}
    (htan : ∀ j k, j ≠ i → k ≠ i → g₁ y j k = g₂ y j k) (ξ : Ed d) :
    qmin (cA (G₁ y) i) (cB (G₁ y) i ξ) (cC (G₁ y) i ξ) =
      qmin (cA (G₂ y) i) (cB (G₂ y) i ξ) (cC (G₂ y) i ξ) := by
  obtain ⟨e₁, hu₁⟩ := two_qmin_eq hG₁ y i ξ
  obtain ⟨e₂, hu₂⟩ := two_qmin_eq hG₂ y i ξ
  set t₁ := -cB (G₁ y) i ξ / cA (G₁ y) i
  set t₂ := -cB (G₂ y) i ξ / cA (G₂ y) i
  set u₁ := G₁ y (coordUpd ξ i t₁)
  set u₂ := G₂ y (coordUpd ξ i t₂)
  -- the tangential block acts the same on tangent vectors
  have hsame : ∀ u : Ed d, u i = 0 → ∀ j, j ≠ i →
      (g₁ y).mulVec u.ofLp j = (g₂ y).mulVec u.ofLp j := by
    intro u hu j hj
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst hl; simp [hu]
    · rw [htan j l hj hl]
  have hg1 := hg₁ y (coordUpd ξ i t₁)
  have hg2 := hg₂ y (coordUpd ξ i t₂)
  set w : Ed d := u₁ - u₂
  have hwi : w i = 0 := by simp [w, hu₁, hu₂]
  have hgw : ∀ j, j ≠ i → (g₁ y).mulVec w.ofLp j = 0 := by
    intro j hj
    have h1 := congrFun hg1 j
    have h2 := congrFun hg2 j
    have h3 := hsame u₂ hu₂ j hj
    simp only [w, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [h1, h3, h2]
    simp [coordUpd_apply, hj]
  have hq : quadF g₁ y w = 0 := by
    simp only [quadF, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hwi]
    · rw [hgw j hj, mul_zero]
  have hw0 : w = 0 := by
    by_contra hne
    exact (quadF_pos_of_cometric hG₁ hg₁ y w hne).ne' hq
  have hu : u₁ = u₂ := sub_eq_zero.1 hw0
  have : 2 * qmin (cA (G₁ y) i) (cB (G₁ y) i ξ) (cC (G₁ y) i ξ) =
      2 * qmin (cA (G₂ y) i) (cB (G₂ y) i ξ) (cC (G₂ y) i ξ) := by
    rw [e₁, e₂]; exact congrArg _ hu
  linarith

lemma coordUpd_eq_add (ξ : Ed d) (i : Fin d) (t : ℝ) :
    coordUpd ξ i t = ξ + (t - ξ i) • EuclideanSpace.single i 1 := by
  ext j; by_cases h : j = i <;> simp [coordUpd_apply, h]

lemma continuous_coordUpd (i : Fin d) :
    Continuous (fun p : Ed d × ℝ => coordUpd p.1 i p.2) := by
  simp only [coordUpd_eq_add]
  have hc : Continuous (fun p : Ed d × ℝ => p.1 i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  exact continuous_fst.add ((continuous_snd.sub hc).smul continuous_const)

/-- **Coordinate-line Fubini on `ℝ^d`.** -/
lemma lintegral_eq_of_coordLine {f₁ f₂ : Ed d → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (i : Fin d) (h : ∀ ξ, ∫⁻ t, f₁ (coordUpd ξ i t) = ∫⁻ t, f₂ (coordUpd ξ i t)) :
    ∫⁻ ξ, f₁ ξ = ∫⁻ ξ, f₂ ξ := by
  have hp := PiLp.volume_preserving_toLp (ι := Fin d)
  rw [← hp.lintegral_comp hf₁, ← hp.lintegral_comp hf₂]
  have hm₁ : Measurable (f₁ ∘ WithLp.toLp 2) := hf₁.comp (PiLp.continuous_toLp 2 _).measurable
  have hm₂ : Measurable (f₂ ∘ WithLp.toLp 2) := hf₂.comp (PiLp.continuous_toLp 2 _).measurable
  rw [volume_pi]
  refine lintegral_eq_of_lmarginal_eq {i} hm₁ hm₂ ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext x
  have := h (WithLp.toLp 2 x)
  simpa [coordUpd] using this

/-- Inflow data of the face with normal index `i` and sign `σ`, energy in `[a, b]`, at a base
point with cometric `M`. -/
def inflowFibre (M : Ed d →L[ℝ] Ed d) (i : Fin d) (σ a b : ℝ) : Set (Ed d) :=
  {ξ | σ * (M ξ) i < 0 ∧ 1 / 2 * ⟪ξ, M ξ⟫ ∈ Icc a b}

/-- The fibre transport `ξ ↦ ξ` with `ξ_i` replaced by the `M₂`-inflow root of the `M₁`-energy. -/
noncomputable def fibreTransport (M₁ M₂ : Ed d →L[ℝ] Ed d) (i : Fin d) (σ : ℝ) (ξ : Ed d) :
    Ed d :=
  coordUpd ξ i (qinv σ (cA M₂ i) (cB M₂ i ξ) (cC M₂ i ξ) (1 / 2 * ⟪ξ, M₁ ξ⟫))

lemma continuous_cB (M : Ed d →L[ℝ] Ed d) (i : Fin d) : Continuous (cB M i) := by
  unfold cB
  exact continuous_const.inner (M.continuous.comp ((continuous_coordUpd i).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))))

lemma continuous_cC (M : Ed d →L[ℝ] Ed d) (i : Fin d) : Continuous (cC M i) := by
  unfold cC
  have h : Continuous (fun ξ : Ed d => coordUpd ξ i 0) :=
    (continuous_coordUpd (d := d) i).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  exact h.inner (M.continuous.comp h)

lemma continuous_fibreTransport (M₁ M₂ : Ed d →L[ℝ] Ed d) (i : Fin d) (σ : ℝ) :
    Continuous (fibreTransport M₁ M₂ i σ) := by
  unfold fibreTransport qinv
  refine (continuous_coordUpd i).comp (continuous_id.prodMk ?_)
  have hB := continuous_cB M₂ i
  have hC := continuous_cC M₂ i
  have hE : Continuous (fun ξ : Ed d => 1 / 2 * ⟪ξ, M₁ ξ⟫) :=
    continuous_const.mul (continuous_id.inner M₁.continuous)
  exact ((hB.neg.sub (continuous_const.mul ((continuous_const.mul ((continuous_const.mul hE).sub
    hC)).add (hB.pow 2)).sqrt)).div_const _)

lemma measurableSet_inflowFibre (M : Ed d →L[ℝ] Ed d) (i : Fin d) (σ a b : ℝ) :
    MeasurableSet (inflowFibre M i σ a b) := by
  have h1 : Continuous (fun ξ : Ed d => σ * (M ξ) i) :=
    continuous_const.mul ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp M.continuous))
  have h2 : Continuous (fun ξ : Ed d => 1 / 2 * ⟪ξ, M ξ⟫) :=
    continuous_const.mul (continuous_id.inner M.continuous)
  exact (measurableSet_lt h1.measurable measurable_const).inter
    (measurableSet_Icc.preimage h2.measurable)

lemma indicator_inflowFibre_coordUpd {M : Ed d →L[ℝ] Ed d} (hs : ∀ u w, ⟪M u, w⟫ = ⟪u, M w⟫)
    (i : Fin d) (σ a b : ℝ) (ξ : Ed d) (Φ : Ed d → ℝ≥0∞) (t : ℝ) :
    (inflowFibre M i σ a b).indicator (fun ξ => ENNReal.ofReal |(M ξ) i| * Φ ξ) (coordUpd ξ i t) =
      (qbranch σ (cA M i) (cB M i ξ) (cC M i ξ) a b).indicator
        (fun t => ENNReal.ofReal |cA M i * t + cB M i ξ| * Φ (coordUpd ξ i t)) t := by
  have hmem : coordUpd ξ i t ∈ inflowFibre M i σ a b ↔
      t ∈ qbranch σ (cA M i) (cB M i ξ) (cC M i ξ) a b := by
    simp only [inflowFibre, qbranch, mem_ofPred_eq, apply_coordUpd_i, ham_coordUpd hs]
  by_cases ht : t ∈ qbranch σ (cA M i) (cB M i ξ) (cC M i ξ) a b
  · rw [indicator_of_mem (hmem.2 ht), indicator_of_mem ht, apply_coordUpd_i]
  · rw [indicator_of_notMem (fun h => ht (hmem.1 h)), indicator_of_notMem ht]

/-- **C2-3: fibre transport.** Two symmetric positive cometrics at a face point with equal
tangential minima: the inflow measures `|(M_k ξ)_i| dξ` on energy `[a, b]` correspond under
`fibreTransport`. -/
theorem lintegral_inflowFibre_transport {M₁ M₂ : Ed d →L[ℝ] Ed d}
    (hs₁ : ∀ u w, ⟪M₁ u, w⟫ = ⟪u, M₁ w⟫) (hs₂ : ∀ u w, ⟪M₂ u, w⟫ = ⟪u, M₂ w⟫) {i : Fin d}
    (hA₁ : 0 < cA M₁ i) (hA₂ : 0 < cA M₂ i) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hm : ∀ ξ, qmin (cA M₁ i) (cB M₁ i ξ) (cC M₁ i ξ) = qmin (cA M₂ i) (cB M₂ i ξ) (cC M₂ i ξ))
    (a b : ℝ) {F : Ed d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, (inflowFibre M₂ i σ a b).indicator (fun ξ => ENNReal.ofReal |(M₂ ξ) i| * F ξ) ξ =
      ∫⁻ ξ, (inflowFibre M₁ i σ a b).indicator
        (fun ξ => ENNReal.ofReal |(M₁ ξ) i| * F (fibreTransport M₁ M₂ i σ ξ)) ξ := by
  have hci : ∀ M : Ed d →L[ℝ] Ed d, Continuous (fun ξ : Ed d => (M ξ) i) := fun M =>
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp M.continuous)
  refine lintegral_eq_of_coordLine (Measurable.indicator ?_ (measurableSet_inflowFibre _ _ _ _ _))
    (Measurable.indicator ?_ (measurableSet_inflowFibre _ _ _ _ _)) i fun ξ => ?_
  · exact ((hci M₂).abs.measurable.ennreal_ofReal).mul hF
  · exact ((hci M₁).abs.measurable.ennreal_ofReal).mul
      (hF.comp (continuous_fibreTransport M₁ M₂ i σ).measurable)
  simp only [indicator_inflowFibre_coordUpd hs₁, indicator_inflowFibre_coordUpd hs₂]
  rw [lintegral_indicator (measurableSet_qbranch _ _ _ _ _ _),
    lintegral_indicator (measurableSet_qbranch _ _ _ _ _ _)]
  have := lintegral_qbranch_transport hσ hA₁ hA₂ (hm ξ) a b (fun t => F (coordUpd ξ i t))
  rw [this]
  refine setLIntegral_congr_fun (measurableSet_qbranch _ _ _ _ _ _) fun t _ => ?_
  simp only [fibreTransport, cB_coordUpd, cC_coordUpd, coordUpd_coordUpd, ham_coordUpd hs₁]

/-! ## Face transport of the Santaló measure -/

/-- Face transport on phase space: keep the base point, move `ξ` by `fibreTransport`. -/
noncomputable def faceTransport (G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d) (i : Fin d) (s : Bool)
    (q : Phase d) : Phase d :=
  (q.1, fibreTransport (G₁ q.1) (G₂ q.1) i (faceSign s) q.2)

lemma continuous_faceTransport {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) (i : Fin d) (s : Bool) : Continuous (faceTransport G₁ G₂ i s) := by
  have c₁ := hG₁.smooth.continuous
  have c₂ := hG₂.smooth.continuous
  have hU : Continuous (fun q : Phase d => coordUpd q.2 i 0) :=
    (continuous_coordUpd i).comp (continuous_snd.prodMk (continuous_const (y := (0 : ℝ))))
  have hA : Continuous (fun q : Phase d => cA (G₂ q.1) i) := by
    unfold cA; exact continuous_const.inner ((c₂.comp continuous_fst).clm_apply continuous_const)
  have hB : Continuous (fun q : Phase d => cB (G₂ q.1) i q.2) := by
    unfold cB; exact continuous_const.inner ((c₂.comp continuous_fst).clm_apply hU)
  have hC : Continuous (fun q : Phase d => cC (G₂ q.1) i q.2) := by
    unfold cC; exact hU.inner ((c₂.comp continuous_fst).clm_apply hU)
  have hE : Continuous (fun q : Phase d => 1 / 2 * ⟪q.2, G₁ q.1 q.2⟫) :=
    continuous_const.mul (continuous_snd.inner ((c₁.comp continuous_fst).clm_apply continuous_snd))
  have hq : Continuous (fun q : Phase d => qinv (faceSign s) (cA (G₂ q.1) i) (cB (G₂ q.1) i q.2)
      (cC (G₂ q.1) i q.2) (1 / 2 * ⟪q.2, G₁ q.1 q.2⟫)) := by
    unfold qinv
    exact (hB.neg.sub (continuous_const.mul ((hA.mul ((continuous_const.mul hE).sub hC)).add
      (hB.pow 2)).sqrt)).div hA fun q => (cA_pos hG₂ q.1 i).ne'
  exact continuous_fst.prodMk ((continuous_coordUpd i).comp (continuous_snd.prodMk hq))

lemma faceSign_sq (s : Bool) : faceSign s ^ 2 = 1 := by
  cases s <;> simp [faceSign]

/-- The `(i, s)` face piece of `santaloMeasureH`. -/
noncomputable def santaloFace (H : Phase d → ℝ) (L a b : ℝ) (i : Fin d) (s : Bool) :
    Measure (Phase d) :=
  ((volume.restrict (faceSlabH H L a b i s)).withDensity
      (fun p : Phase d => ENNReal.ofReal |momGrad H (faceBase L i s p) i|)).map
    (fun p : Phase d => faceBase L i s p)

lemma santaloMeasureH_eq_sum (H : Phase d → ℝ) (L a b : ℝ) :
    santaloMeasureH H L a b = ∑ i : Fin d, ∑ s : Bool, santaloFace H L a b i s := rfl

/-- Base points of the `(i, s)` flow box. -/
def faceZ (L : ℝ) (i : Fin d) (s : Bool) : Set (Ed d) :=
  {z | facePoint L i s z ∈ openFace L i s ∧ faceTime L i s z ∈ Ioo 0 1}

lemma measurableSet_faceZ (L : ℝ) (i : Fin d) (s : Bool) :
    MeasurableSet (faceZ (d := d) L i s) := by
  have h1 : Continuous (facePoint (d := d) L i s) := by unfold facePoint; fun_prop
  have h2 : Continuous (faceTime (d := d) L i s) := by unfold faceTime; fun_prop
  exact ((measurableSet_openFace L i s).preimage h1.measurable).inter
    (measurableSet_Ioo.preimage h2.measurable)

/-- The face piece of the Santaló measure, written fibre by fibre over the flow-box base. -/
lemma lintegral_santaloFace {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (L a b : ℝ)
    (i : Fin d) (s : Bool) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(santaloFace (metricHam G) L a b i s) =
      ∫⁻ z, (faceZ L i s).indicator (fun z => ∫⁻ ξ,
        (inflowFibre (G (facePoint L i s z)) i (faceSign s) a b).indicator
          (fun ξ => ENNReal.ofReal |(G (facePoint L i s z) ξ) i| * F (facePoint L i s z, ξ)) ξ)
        z := by
  have hfb : Measurable (fun p : Phase d => faceBase L i s p) :=
    (continuous_faceBase L i s).measurable
  have hw : Measurable
      (fun p : Phase d => ENNReal.ofReal |momGrad (metricHam G) (faceBase L i s p) i|) :=
    (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_momGrad (contDiff_metricHam hG.smooth)).comp (continuous_faceBase L i s)))).abs
      ).measurable.ennreal_ofReal
  have hFb : Measurable (fun p : Phase d => F (faceBase L i s p)) := hF.comp hfb
  have hS := measurableSet_faceSlabH (contDiff_metricHam hG.smooth) L a b i s
  rw [santaloFace, lintegral_map hF hfb, lintegral_withDensity_eq_lintegral_mul _ hw hFb,
    ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ ((hw.mul hFb).indicator hS).aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ faceZ L i s
  · rw [indicator_of_mem hz]
    refine lintegral_congr fun ξ => ?_
    by_cases hξ : ξ ∈ inflowFibre (G (facePoint L i s z)) i (faceSign s) a b
    · have hm : (z, ξ) ∈ faceSlabH (metricHam G) L a b i s :=
        ⟨hz.1, by simpa [momGrad_metricHam hG] using hξ.1, by simpa [metricHam] using hξ.2, hz.2⟩
      rw [indicator_of_mem hm, indicator_of_mem hξ]
      simp [momGrad_metricHam hG, faceBase]
    · have hm : (z, ξ) ∉ faceSlabH (metricHam G) L a b i s := fun h =>
        hξ ⟨by simpa [momGrad_metricHam hG] using h.2.1, by simpa [metricHam] using h.2.2.1⟩
      rw [indicator_of_notMem hm, indicator_of_notMem hξ]
  · rw [indicator_of_notMem hz]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ξ => ?_) |>.trans rfl
    have hm : (z, ξ) ∉ faceSlabH (metricHam G) L a b i s := fun h => hz ⟨h.1, h.2.2.2⟩
    simp [indicator_of_notMem hm]

/-- **C2-4: face transport.** If the tangential blocks of `g₁ = G₁⁻¹`, `g₂ = G₂⁻¹` agree on the
open face `(i, s)`, the face pieces of the Santaló measures correspond under `faceTransport`:
for measurable `F₁, F₂` with `F₂ ∘ T = F₁` on the face's inflow data, `∫ F₂ dσ₂ = ∫ F₁ dσ₁`. -/
theorem lintegral_santaloFace_transport {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp) (L a b : ℝ) {i : Fin d} {s : Bool}
    (htan : ∀ y ∈ openFace L i s, ∀ j k, j ≠ i → k ≠ i → g₁ y j k = g₂ y j k)
    {F₁ F₂ : Phase d → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hF : ∀ q : Phase d, q.1 ∈ openFace L i s → faceSign s * (G₁ q.1 q.2) i < 0 →
      1 / 2 * ⟪q.2, G₁ q.1 q.2⟫ ∈ Icc a b → F₂ (faceTransport G₁ G₂ i s q) = F₁ q) :
    ∫⁻ q, F₂ q ∂(santaloFace (metricHam G₂) L a b i s) =
      ∫⁻ q, F₁ q ∂(santaloFace (metricHam G₁) L a b i s) := by
  rw [lintegral_santaloFace hG₂ L a b i s hF₂, lintegral_santaloFace hG₁ L a b i s hF₁]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ faceZ L i s
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    set y := facePoint L i s z
    have hF₂y : Measurable (fun ξ => F₂ (y, ξ)) := hF₂.comp measurable_prodMk_left
    rw [lintegral_inflowFibre_transport (hG₁.symm y) (hG₂.symm y) (cA_pos hG₁ y i)
      (cA_pos hG₂ y i) (faceSign_sq s) (qmin_eq_of_tangential hG₁ hG₂ hg₁ hg₂ (htan y hz.1))
      a b hF₂y]
    refine lintegral_congr fun ξ => ?_
    by_cases hξ : ξ ∈ inflowFibre (G₁ y) i (faceSign s) a b
    · rw [indicator_of_mem hξ, indicator_of_mem hξ]
      have := hF (y, ξ) hz.1 hξ.1 hξ.2
      simp only [faceTransport] at this
      rw [this]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

/-! ## C2-5: Croke's volume corollary from tangential boundary data -/

lemma fibreTransport_spec {M₁ M₂ : Ed d →L[ℝ] Ed d}
    (hs₁ : ∀ u w, ⟪M₁ u, w⟫ = ⟪u, M₁ w⟫) (hs₂ : ∀ u w, ⟪M₂ u, w⟫ = ⟪u, M₂ w⟫) {i : Fin d}
    (hA₁ : 0 < cA M₁ i) (hA₂ : 0 < cA M₂ i) {σ : ℝ} (hσ : σ ^ 2 = 1) {ξ : Ed d}
    (hm : qmin (cA M₁ i) (cB M₁ i ξ) (cC M₁ i ξ) = qmin (cA M₂ i) (cB M₂ i ξ) (cC M₂ i ξ))
    (hξ : σ * (M₁ ξ) i < 0) :
    σ * (M₂ (fibreTransport M₁ M₂ i σ ξ)) i < 0 ∧
      1 / 2 * ⟪fibreTransport M₁ M₂ i σ ξ, M₂ (fibreTransport M₁ M₂ i σ ξ)⟫ =
        1 / 2 * ⟪ξ, M₁ ξ⟫ := by
  have hE : 1 / 2 * ⟪ξ, M₁ ξ⟫ = qh (cA M₁ i) (cB M₁ i ξ) (cC M₁ i ξ) (ξ i) := by
    rw [← ham_coordUpd hs₁, coordUpd_self]
  have hlin : (M₁ ξ) i = cA M₁ i * ξ i + cB M₁ i ξ := by
    rw [← apply_coordUpd_i, coordUpd_self]
  have hne : cA M₁ i * ξ i + cB M₁ i ξ ≠ 0 := fun h => by
    rw [hlin, h, mul_zero] at hξ; exact lt_irrefl _ hξ
  have hlt := qmin_lt_qh (C := cC M₁ i ξ) hA₁ hne
  rw [← hE, hm] at hlt
  obtain ⟨h1, h2⟩ := qinv_spec (B := cB M₂ i ξ) (C := cC M₂ i ξ) hσ hA₂ hlt
  unfold fibreTransport
  rw [apply_coordUpd_i, ham_coordUpd hs₂]
  exact ⟨h1, h2⟩

/-- Measure of the inside times of a trajectory: a measurable stand-in for the travel time. -/
noncomputable def insideVol {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    (L : ℝ) (q : Phase d) : ℝ≥0∞ :=
  volume (insideTimesH (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) L q)

lemma measurable_insideVol {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) (L : ℝ) : Measurable (insideVol hG hR L) :=
  measurable_measure_prodMk_left
    (measurableSet_insideGraphH (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) L)

lemma insideVol_eq {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    {L a b : ℝ} (hNT : IsNonTrappingBandMetric hG hR L a b) {q : Phase d}
    (hE : metricHam G q ∈ Icc a b) :
    insideVol hG hR L q = ∫⁻ _ in Ioo 0 (metricTravelTime hG hR L q), (1 : ℝ≥0∞) := by
  rw [setLIntegral_one, insideVol, insideTimesH_eq_Ioo _ hR _ hNT hE]

/-- **C2-5: Croke's volume corollary without the boundary gauge (band data).** Two smooth
metrics `g₁ = G₁⁻¹`, `g₂ = G₂⁻¹` on `ℝ^d` whose *tangential* blocks agree on every open face of
`Q_L`, non-trapping in an energy band `[a, b] ⊆ [3/8, 5/8]` (`a < b`), with
`τ₂ (T q) = τ₁ q` for every inward band datum `q` of `g₁` on a face, where `T = faceTransport`
keeps the base point and the tangential covector, give `Q_L` the same Riemannian volume. -/
theorem volume_eq_of_travelTime_eq_tangential (hd : 0 < d) {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp) {R : ℝ} (hR : 0 < R) {L a b : ℝ}
    (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R) (ha : 3 / 8 ≤ a) (hab : a < b) (hb : b ≤ 5 / 8)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L a b) (hNT₂ : IsNonTrappingBandMetric hG₂ hR L a b)
    (htan : ∀ i s, ∀ y ∈ openFace L i s, ∀ j k, j ≠ i → k ≠ i → g₁ y j k = g₂ y j k)
    (hτ : ∀ i s (q : Phase d), q.1 ∈ openFace L i s → faceSign s * (G₁ q.1 q.2) i < 0 →
      metricHam G₁ q ∈ Icc a b →
      metricTravelTime hG₂ hR L (faceTransport G₁ G₂ i s q) = metricTravelTime hG₁ hR L q) :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  have h₁ := santalo_volume_metric hG₁ hR hL hRL ha hb hNT₁ (f := fun _ => 1) measurable_const
  have h₂ := santalo_volume_metric hG₂ hR hL hRL ha hb hNT₂ (f := fun _ => 1) measurable_const
  have hk : ∀ {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G),
      IsNonTrappingBandMetric hG hR L a b →
      ∫⁻ q, (∫⁻ _ in Ioo 0 (metricTravelTime hG hR L q), (1 : ℝ≥0∞))
        ∂(santaloMeasureH (metricHam G) L a b) =
      ∫⁻ q, insideVol hG hR L q ∂(santaloMeasureH (metricHam G) L a b) := fun hG hNT =>
    lintegral_congr_ae ((ae_mem_inflowSetH (contDiff_metricHam hG.smooth) L a b).mono
      fun q hq => (insideVol_eq hG hR hNT hq.2).symm)
  have hkey : ∫⁻ q, insideVol hG₂ hR L q ∂(santaloMeasureH (metricHam G₂) L a b) =
      ∫⁻ q, insideVol hG₁ hR L q ∂(santaloMeasureH (metricHam G₁) L a b) := by
    rw [santaloMeasureH_eq_sum, santaloMeasureH_eq_sum, lintegral_finsetSum_measure,
      lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum_measure, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine lintegral_santaloFace_transport hG₁ hG₂ hg₁ hg₂ L a b (htan i s)
      (measurable_insideVol hG₁ hR L) (measurable_insideVol hG₂ hR L) fun q hq hin hE => ?_
    obtain ⟨h1, h2⟩ := fibreTransport_spec (hG₁.symm q.1) (hG₂.symm q.1) (cA_pos hG₁ q.1 i)
      (cA_pos hG₂ q.1 i) (faceSign_sq s) (qmin_eq_of_tangential hG₁ hG₂ hg₁ hg₂
        (htan i s q.1 hq) q.2) hin
    have hE₂ : metricHam G₂ (faceTransport G₁ G₂ i s q) ∈ Icc a b := by
      simp only [metricHam, faceTransport]; rw [h2]; exact hE
    rw [insideVol_eq hG₂ hR hNT₂ hE₂, insideVol_eq hG₁ hR hNT₁ hE, hτ i s q hq hin hE]
  simp only [one_mul] at h₁ h₂
  rw [hk hG₁ hNT₁] at h₁
  rw [hk hG₂ hNT₂, hkey, h₁] at h₂
  obtain ⟨hne, htop⟩ := santaloConst_ne_zero (d := d) (by linarith : (0 : ℝ) ≤ 2 * a)
    (by linarith : 2 * a < 2 * b) hd
  exact (ENNReal.mul_right_inj hne htop).1 h₂

lemma coordUpd_smul (ξ : Ed d) (i : Fin d) (r t : ℝ) :
    coordUpd (r • ξ) i (r * t) = r • coordUpd ξ i t := by
  ext j; by_cases h : j = i <;> simp [coordUpd_apply, h]

lemma fibreTransport_smul (M₁ M₂ : Ed d →L[ℝ] Ed d) (i : Fin d) (σ : ℝ) (ξ : Ed d) {r : ℝ}
    (hr : 0 < r) :
    fibreTransport M₁ M₂ i σ (r • ξ) = r • fibreTransport M₁ M₂ i σ ξ := by
  have hu : coordUpd (r • ξ) i 0 = r • coordUpd ξ i 0 := by
    rw [← coordUpd_smul, mul_zero]
  have hB : cB M₂ i (r • ξ) = r * cB M₂ i ξ := by
    simp only [cB, hu, map_smul, inner_smul_right]
  have hC : cC M₂ i (r • ξ) = r ^ 2 * cC M₂ i ξ := by
    simp only [cC, hu, map_smul, inner_smul_right, real_inner_smul_left]; ring
  have hE : ⟪r • ξ, M₁ (r • ξ)⟫ = r ^ 2 * ⟪ξ, M₁ ξ⟫ := by
    simp only [map_smul, inner_smul_right, real_inner_smul_left]; ring
  unfold fibreTransport
  rw [hB, hC, hE, ← coordUpd_smul]
  congr 1
  unfold qinv
  have hA := cA M₂ i
  have : cA M₂ i * (2 * (1 / 2 * (r ^ 2 * ⟪ξ, M₁ ξ⟫)) - r ^ 2 * cC M₂ i ξ) +
      (r * cB M₂ i ξ) ^ 2 = r ^ 2 * (cA M₂ i * (2 * (1 / 2 * ⟪ξ, M₁ ξ⟫) - cC M₂ i ξ) +
      cB M₂ i ξ ^ 2) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  ring

lemma faceTransport_mem {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁)
    (hG₂ : IsCometric G₂) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp) {L a b : ℝ} {i : Fin d} {s : Bool}
    {q : Phase d} (hq : q.1 ∈ openFace L i s)
    (htan : ∀ j k, j ≠ i → k ≠ i → g₁ q.1 j k = g₂ q.1 j k)
    (hin : faceSign s * (G₁ q.1 q.2) i < 0) (hE : metricHam G₁ q ∈ Icc a b) :
    faceTransport G₁ G₂ i s q ∈ inflowSetH (metricHam G₂) L a b ∧
      metricHam G₂ (faceTransport G₁ G₂ i s q) = metricHam G₁ q := by
  obtain ⟨h1, h2⟩ := fibreTransport_spec (hG₁.symm q.1) (hG₂.symm q.1) (cA_pos hG₁ q.1 i)
    (cA_pos hG₂ q.1 i) (faceSign_sq s) (qmin_eq_of_tangential hG₁ hG₂ hg₁ hg₂ htan q.2) hin
  have hH : metricHam G₂ (faceTransport G₁ G₂ i s q) = metricHam G₁ q := by
    simp only [metricHam, faceTransport]; exact h2
  refine ⟨⟨⟨i, s, hq, ?_⟩, hH ▸ hE⟩, hH⟩
  rw [momGrad_metricHam hG₂]; exact h1

/-- **C2-5: Croke's volume corollary without the boundary gauge (unit data).** Two smooth
metrics `g₁ = G₁⁻¹`, `g₂ = G₂⁻¹` on `ℝ^d` (`d ≥ 1`) whose tangential blocks agree on every open
face of `Q_L`, non-trapping on the unit shell, with `τ₂ (T q) = τ₁ q` at every inward unit datum
`q` of `g₁` on a face (`T = faceTransport`: same base point and tangential covector, unit
`g₂`-speed, inward), give `Q_L` the same Riemannian volume. -/
theorem volume_eq_of_unitTravelTime_eq_tangential (hd : 0 < d)
    {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂)
    {g₁ g₂ : AnisoMatR d} (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hL : 0 < L) (hRL : Real.sqrt d * L / 2 ≤ R)
    (hNT₁ : IsNonTrappingBandMetric hG₁ hR L (1 / 2) (1 / 2))
    (hNT₂ : IsNonTrappingBandMetric hG₂ hR L (1 / 2) (1 / 2))
    (htan : ∀ i s, ∀ y ∈ openFace L i s, ∀ j k, j ≠ i → k ≠ i → g₁ y j k = g₂ y j k)
    (hτ : ∀ i s (q : Phase d), q.1 ∈ openFace L i s → faceSign s * (G₁ q.1 q.2) i < 0 →
      metricHam G₁ q = 1 / 2 →
      metricTravelTime hG₂ hR L (faceTransport G₁ G₂ i s q) = metricTravelTime hG₁ hR L q) :
    ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₁ x).det)⁻¹ =
      ∫⁻ x in openCube d L, ENNReal.ofReal (Real.sqrt (G₂ x).det)⁻¹ := by
  have hB₁ := isNonTrappingBandMetric_of_unit hG₁ hR hd hRL hNT₁
  have hB₂ := isNonTrappingBandMetric_of_unit hG₂ hR hd hRL hNT₂
  refine volume_eq_of_travelTime_eq_tangential hd hG₁ hG₂ hg₁ hg₂ hR hL hRL le_rfl
    (by norm_num) le_rfl hB₁ hB₂ htan fun i s q hq hin hE => ?_
  set e := metricHam G₁ q
  set r := Real.sqrt (2 * e)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith [hE.1])
  have hr2 : r ^ 2 = 2 * e := Real.sq_sqrt (by linarith [hE.1])
  have hri : 0 < r⁻¹ := inv_pos.2 hr
  have hE₁ : r⁻¹ ^ 2 * e = 1 / 2 := by
    rw [inv_pow, hr2]; field_simp [show e ≠ 0 by linarith [hE.1]]
  set q₁ : Phase d := (q.1, r⁻¹ • q.2)
  have hq₁q : ((q₁.1, r • q₁.2) : Phase d) = q := by
    simp [q₁, smul_smul, mul_inv_cancel₀ hr.ne']
  have hEq₁ : metricHam G₁ q₁ = 1 / 2 := by rw [metricHam_smul]; exact hE₁
  have hin₁ : faceSign s * (G₁ q₁.1 q₁.2) i < 0 := by
    simp only [q₁, map_smul, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hmem : ∀ {x : Phase d}, x.1 ∈ openFace L i s → faceSign s * (G₁ x.1 x.2) i < 0 →
      metricHam G₁ x ∈ Icc (3 / 8 : ℝ) (5 / 8) → x ∈ inflowSetH (metricHam G₁) L (3 / 8) (5 / 8) :=
    fun hx hxi hxE => ⟨⟨i, s, hx, by rw [momGrad_metricHam hG₁]; exact hxi⟩, hxE⟩
  have hband₁ : q₁ ∈ inflowSetH (metricHam G₁) L (3 / 8) (5 / 8) :=
    hmem hq hin₁ (by rw [hEq₁]; norm_num)
  have hrE₁ : ((q₁.1, r • q₁.2) : Phase d) ∈ inflowSetH (metricHam G₁) L (3 / 8) (5 / 8) :=
    hq₁q ▸ hmem hq hin hE
  have htq := htan i s q.1 hq
  obtain ⟨hT₁, -⟩ := faceTransport_mem hG₁ hG₂ hg₁ hg₂ (L := L) (a := 3 / 8) (b := 5 / 8)
    (q := q₁) hq htq hin₁ (by rw [hEq₁]; norm_num)
  obtain ⟨hT, -⟩ := faceTransport_mem hG₁ hG₂ hg₁ hg₂ (L := L) hq htq hin hE
  have hTq : faceTransport G₁ G₂ i s q =
      ((faceTransport G₁ G₂ i s q₁).1, r • (faceTransport G₁ G₂ i s q₁).2) := by
    simp only [faceTransport, q₁, fibreTransport_smul _ _ _ _ _ hri]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h₁ := metricTravelTime_smul hG₁ hR hd hL hRL hB₁ hband₁ hr hrE₁
  rw [hq₁q] at h₁
  have h₂ := metricTravelTime_smul hG₂ hR hd hL hRL hB₂ hT₁ hr (hTq ▸ hT)
  rw [← hTq] at h₂
  rw [h₁, h₂, hτ i s q₁ hq hin₁ hEq₁]

end MathlibExt.Analysis.Scattering.MetricSantaloTransport3D
