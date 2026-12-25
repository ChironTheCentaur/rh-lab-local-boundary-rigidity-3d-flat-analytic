/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyModes3D

/-!
# Mode-by-mode Pestov identity for `e^{2μ}δ` on a convex domain in `ℝ³` (AH84, rung 5, E0)

Paternain–Salo–Uhlmann (Math. Ann. 2015, arXiv:1404.7009, Prop. 3.4) localise the Pestov
identity to one fibre spherical harmonic `u ∈ Ω_m`. For `n = 3` and `u = 0` on `∂SM`:
`(2m + 2) ‖X₊ u‖² − 2m ‖X₋ u‖² = ‖∇ₕ u‖² + (R ∇ᵥ u, ∇ᵥ u)`.
(Equivalently, via the decomposition of `∇ₕ u`,
`m(2m+3)/(m+1) ‖X₊u‖² − (m+1)(2m−1)/m ‖X₋u‖² = ‖Z u‖² + (R∇ᵥu,∇ᵥu)`.)

We prove it in the cone coordinates of `CurvedPestovTensorTomography3D` (phase space
`ℝ³ × ℝ³`, Liouville weight `e^{3μ}`). "Being a mode of degree `k`" enters only through the
**pointwise vertical eigen-relation** `divᵥ ∇ᵥ f = −k(k+1)|ξ|² f` (`IsVertEigen`): on each sphere
`|ξ| = r` this is `Δ_{S²} f = −k(k+1) f`, which every function `ρ(|ξ|) Y_k(ξ/|ξ|)` with `Y_k` a
degree-`k` spherical harmonic satisfies.

## Main results
* `comm_lapV_geoX`: `divᵥ∇ᵥ (X w) − X (divᵥ∇ᵥ w) = 2 divᵥ(∇ₕ w) + 2|ξ|² X w` (third order,
  `w ∈ C³`; the cone form of PSU's `[X, Δ] = 2 divᵥ∇ₕ + (n−1) X`).
* `pestov_mode`: for `w ∈ C³` with compact support, `w = 0` on `∂Ω × ℝ³`, `w` a vertical
  eigenfunction of degree `k`, and `X w = A + B` with `A, B ∈ C²` compactly supported vertical
  eigenfunctions of degrees `k + 1`, `k − 1`:
  `∫_{Ω×ℝ³} e^{3μ} ((2k+2)|ξ|²A² − 2k|ξ|²B² − |∇ₕw|² + curvForm(∇ᵥw)) = 0`.
* `integral_mode_orthogonal`: vertical eigenfunctions with different eigenvalues are orthogonal
  in the `e^{3μ}|ξ|²`-weighted `L²(Ω × ℝ³)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory Set

/-- `f` is a vertical eigenfunction with eigenvalue `λ`: `divᵥ ∇ᵥ f = −λ |ξ|² f` everywhere.
On every sphere `|ξ| = r` this says `Δ_{S²} f = −λ f` (the cone `∇ᵥ` is `r` times the unit-sphere
gradient). Modes of degree `k` have `λ = k(k+1)`. -/
def IsVertEigen (lam : ℝ) (f : Phase 3 → ℝ) : Prop :=
  ∀ p : Phase 3, divV (vgrad f) p = -lam * nsq p.2 * f p

set_option maxHeartbeats 20000000 in
-- third-order identity: after unfolding, `ring` closes a polynomial in ~100 derivative atoms
/-- **Commutator of the vertical Laplacian with `X`** (cone form of PSU Lemma 2.1 / (3.3),
`n = 3`): `divᵥ∇ᵥ(X w) − X(divᵥ∇ᵥ w) = 2 divᵥ(∇ₕ w) + 2|ξ|² X w`. -/
theorem comm_lapV_geoX {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {w : Phase 3 → ℝ}
    (hw : ContDiff ℝ 3 w) (q : Phase 3) :
    divV (vgrad (geoX μ w)) q - geoX μ (divV (vgrad w)) q =
      2 * divV (hgrad μ w) q + 2 * nsq q.2 * geoX μ w q := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hdu : ∀ e, ContDiff ℝ 2 (dd e w) := fun e =>
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hw.fderiv_right (m := 2) (by norm_num))
  have hdu1 : ∀ e, Differentiable ℝ (fun p => dd e w p) := fun e =>
    (hdu e).differentiable (by norm_num)
  have hdu2 : ∀ e e', Differentiable ℝ (fun p => dd e' (dd e w) p) := fun e e' =>
    dd_differentiable_of_contDiff (hdu e) e'
  have hfoldd : ∀ (a b : Phase 3) (p : Phase 3), fderiv ℝ (dd a w) p b = dd b (dd a w) p :=
    fun _ _ _ => rfl
  have hA1 : ∀ e p, DifferentiableAt ℝ (fun p => dd e w p) p := fun e p => hdu1 e p
  have hA2 : ∀ e e' p, DifferentiableAt ℝ (fun p => dd e' (dd e w) p) p := fun e e' p => hdu2 e e' p
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := dμ_differentiable_of_contDiff hμ
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ1.comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have hfold : ∀ (e : Phase 3) (p : Phase 3), fderiv ℝ w p e = dd e w p := fun _ _ => rfl
  have hfd2 : ∀ (a b : Phase 3) (p : Phase 3), fderiv ℝ (fun p => dd a w p) p b = dd b (dd a w) p :=
    fun _ _ _ => rfl
  have hfd3 : ∀ (a b c : Phase 3),
      fderiv ℝ (fun p => dd b (dd a w) p) q c = dd c (dd b (dd a w)) q :=
    fun _ _ _ => rfl
  have hdp : ∀ j p, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) p := fun j p => hd j p
  have hmp : ∀ p, DifferentiableAt ℝ (fun p : Phase 3 => μ p.1) p := fun p => hm p
  have hμd : ∀ p : Phase 3, fderiv ℝ (fun p : Phase 3 => μ p.1) p = (fderiv ℝ μ p.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) := fun p =>
    ((hμ1 p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  unfold divV hgrad vgrad projM geoX sprayZ nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, fderiv_fun_neg, add_apply, sub_apply,
    smul_apply, neg_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), fderiv_exp,
    smul_apply, hfoldd, hfd3, eξ_fst, eξ_snd, ex_snd, map_zero, PiLp.zero_apply, hμd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    PiLp.single_apply, mul_zero, add_zero, zero_add, sub_zero, neg_zero,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Fin.isValue, Fin.reduceEq,
    ite_true, ite_false, fderiv_fun_const, Pi.zero_apply,
    zero_apply, mul_one]
  have s1 : ∀ a b, dd (ex a) (dd (eξ b) w) = dd (eξ b) (dd (ex a) w) :=
    fun a b => funext fun p => dd_comm hw2 _ _ p
  have s2 : ∀ a b c, dd (ex a) (dd (eξ b) (dd c w)) = dd (eξ b) (dd (ex a) (dd c w)) :=
    fun a b c => funext fun p => dd_comm (hdu c) _ _ p
  have t1 : ∀ a b, dd (eξ a) (dd (eξ b) w) = dd (eξ b) (dd (eξ a) w) :=
    fun a b => funext fun p => dd_comm hw2 _ _ p
  have t2 : ∀ a b c, dd (eξ a) (dd (eξ b) (dd c w)) = dd (eξ b) (dd (eξ a) (dd c w)) :=
    fun a b c => funext fun p => dd_comm (hdu c) _ _ p
  simp only [s1, s2, t1 1 0, t1 2 0, t1 2 1, t2 1 0, t2 2 0, t2 2 1]
  ring

/-- `X` commutes with multiplication by `c |ξ|²` (`X |ξ|² = 0` on the cone). -/
lemma geoX_const_nsq_mul {μ : Ed 3 → ℝ} (c : ℝ) {w : Phase 3 → ℝ} {q : Phase 3}
    (hw : DifferentiableAt ℝ w q) :
    geoX μ (fun p => c * nsq p.2 * w p) q = c * nsq q.2 * geoX μ w q := by
  have hn : DifferentiableAt ℝ (fun p : Phase 3 => c * nsq p.2) q := by
    simp only [nsq, Fin.sum_univ_three]; fun_prop
  rw [geoX_mul hn hw]
  have h0 : geoX μ (fun p : Phase 3 => c * nsq p.2) q = 0 := by
    have hd : ∀ e, dd e (fun p : Phase 3 => c * nsq p.2) q =
        c * (2 * q.2 0 * e.2 0 + 2 * q.2 1 * e.2 1 + 2 * q.2 2 * e.2 2) := fun e => by
      unfold dd nsq
      simp only [Fin.sum_univ_three]
      simp (disch := fun_prop) only [fderiv_const_mul, fderiv_fun_add, fderiv_fun_pow,
        smul_apply, add_apply, smul_eq_mul, fderiv_snd_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simp only [geoX, sprayZ, hd]
    simp only [Fin.sum_univ_three, ex_snd, eξ_snd, PiLp.zero_apply, nsq, dotμ,
      EuclideanSpace.single, PiLp.single_apply]
    simp
    ring
  rw [h0]; ring

lemma vgrad_add {A B : Phase 3 → ℝ} {q : Phase 3} (hA : DifferentiableAt ℝ A q)
    (hB : DifferentiableAt ℝ B q) (i : Fin 3) :
    vgrad (fun p => A p + B p) q i = vgrad A q i + vgrad B q i := by
  simp only [vgrad, dd_add' hA hB, Fin.sum_univ_three]; ring

lemma divV_vgrad_add {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (q : Phase 3) :
    divV (vgrad (fun p => A p + B p)) q = divV (vgrad A) q + divV (vgrad B) q := by
  have hA1 : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hB1 : Differentiable ℝ B := hB.differentiable (by norm_num)
  have hf : vgrad (fun p => A p + B p) = fun p i => vgrad A p i + vgrad B p i :=
    funext fun p => funext fun i => vgrad_add (hA1 p) (hB1 p) i
  have hP : ∀ k, (fun p : Phase 3 => projM p.2 (fun i => vgrad A p i + vgrad B p i) k) =
      fun p => projM p.2 (vgrad A p) k + projM p.2 (vgrad B p) k := fun k => by
    funext p; simp only [projM, Fin.sum_univ_three]; ring
  rw [hf]
  simp only [divV, hP]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => dd_add' ?_ ?_ _
  · exact differentiableAt_projM (fun i => differentiable_vgrad hA i q) k
  · exact differentiableAt_projM (fun i => differentiable_vgrad hB i q) k

/-- Vertical integration by parts, pointwise: `e^{3μ}(⟨∇ᵥf, Y⟩ + f divᵥ Y)` is a `ξ`-divergence. -/
theorem weighted_vflux {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) {f : Phase 3 → ℝ}
    {Y : Phase 3 → Fin 3 → ℝ} {q : Phase 3} (hf : DifferentiableAt ℝ f q)
    (hY : ∀ k, DifferentiableAt ℝ (fun p => projM p.2 (Y p) k) q) :
    ∑ k, dd (eξ k) (fun p => Real.exp (3 * μ p.1) * (f p * projM p.2 (Y p) k)) q =
      Real.exp (3 * μ q.1) * (∑ i, vgrad f q i * Y q i + f q * divV Y q) := by
  have h : ∀ k, dd (eξ k) (fun p => Real.exp (3 * μ p.1) * (f p * projM p.2 (Y p) k)) q =
      Real.exp (3 * μ q.1) * (dd (eξ k) f q * projM q.2 (Y q) k +
        f q * dd (eξ k) (fun p => projM p.2 (Y p) k) q) := fun k => by
    have hfY : DifferentiableAt ℝ (fun p => f p * projM p.2 (Y p) k) q := hf.mul (hY k)
    rw [dd_mul' (differentiableAt_exp_mul_fst hμ 3 q) hfY,
      (dd_exp_mul_fst hμ 3 q k).2, dd_mul' hf (hY k)]
    ring
  rw [Finset.sum_congr rfl fun k _ => h k]
  simp only [divV, vgrad, projM, nsq, Fin.sum_univ_three]
  ring

lemma contDiff_projM {Y : Phase 3 → Fin 3 → ℝ} (hY : ∀ i, ContDiff ℝ 1 (fun p => Y p i))
    (k : Fin 3) : ContDiff ℝ 1 (fun p => projM p.2 (Y p) k) := by
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2
  simp only [projM, nsq, Fin.sum_univ_three]; fun_prop

/-- Integrated vertical integration by parts over `Ω × ℝ³` (any `Ω`). -/
theorem setIntegral_vflux (Ω : Set (Ed 3)) {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {f : Phase 3 → ℝ} {Y : Phase 3 → Fin 3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hY : ∀ i, ContDiff ℝ 1 (fun p => Y p i)) (hc : HasCompactSupport f) :
    Integrable (fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad f p i * Y p i + f p * divV Y p))
        (volume.restrict (Ω ×ˢ univ)) ∧
      ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (∑ i, vgrad f p i * Y p i + f p * divV Y p) = 0 := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have cE : ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
    ContDiff.exp (contDiff_const.mul (contDiff_mu_fst hμ))
  have hpt : (fun p => Real.exp (3 * μ p.1) * (∑ i, vgrad f p i * Y p i + f p * divV Y p)) =
      fun p => ∑ k, dd (eξ k) (fun p => Real.exp (3 * μ p.1) * (f p * projM p.2 (Y p) k)) p :=
    funext fun p => (weighted_vflux hμ1 ((hf.differentiable one_ne_zero) p)
      (fun k => ((contDiff_projM hY k).differentiable one_ne_zero) p)).symm
  rw [hpt]
  exact setIntegral_sum_dd_eξ Ω (fun k => cE.mul (hf.mul (contDiff_projM hY k)))
    (fun k => (hc.mul_right).mul_left)

/-- **Orthogonality of vertical modes.** Compactly supported `C²` vertical eigenfunctions with
different eigenvalues are orthogonal in `L²(Ω × ℝ³, e^{3μ}|ξ|²)`. -/
theorem integral_mode_orthogonal (Ω : Set (Ed 3)) {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {A B : Phase 3 → ℝ} {a b : ℝ} (hab : a ≠ b) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen a A) (hBe : IsVertEigen b B) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (nsq p.2 * (A p * B p)) = 0 := by
  have I1 := setIntegral_vflux Ω hμ (hA.of_le (by norm_num)) (contDiff_vgrad hB) hAc
  have I2 := setIntegral_vflux Ω hμ (hB.of_le (by norm_num)) (contDiff_vgrad hA) hBc
  have hpt : ∀ p, Real.exp (3 * μ p.1) * (∑ i, vgrad A p i * vgrad B p i + A p * divV (vgrad B) p) -
      Real.exp (3 * μ p.1) * (∑ i, vgrad B p i * vgrad A p i + B p * divV (vgrad A) p) =
      (a - b) * (Real.exp (3 * μ p.1) * (nsq p.2 * (A p * B p))) := fun p => by
    rw [hAe p, hBe p]; simp only [Fin.sum_univ_three]; ring
  have h := integral_sub I1.1 I2.1
  rw [I1.2, I2.2, sub_zero] at h
  simp only [hpt] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

/-- On a degree-`k` vertical eigenfunction `w` with `X w = A + B` split into degree `k + 1` and
`k − 1` eigenfunctions, `divᵥ ∇ₕ w = |ξ|² (−(k+2) A + (k−1) B)` (cone form of PSU Lemma 3.5). -/
theorem divV_hgrad_mode {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {w : Phase 3 → ℝ}
    (hw : ContDiff ℝ 3 w) (k : ℕ) (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) (p : Phase 3) :
    divV (hgrad μ w) p = nsq p.2 * (-((k : ℝ) + 2) * A p + ((k : ℝ) - 1) * B p) := by
  have hc0 := comm_lapV_geoX hμ hw p
  have hXfun : geoX μ w = fun p => A p + B p := funext hsplit
  have e1 : divV (vgrad (geoX μ w)) p =
      -(((k : ℝ) + 1) * (k + 2)) * nsq p.2 * A p + -(((k : ℝ) - 1) * k) * nsq p.2 * B p := by
    rw [hXfun, divV_vgrad_add hA hB, hAe p, hBe p]
  have e2 : geoX μ (divV (vgrad w)) p = -((k : ℝ) * (k + 1)) * nsq p.2 * (A p + B p) := by
    rw [show divV (vgrad w) = fun p => -((k : ℝ) * (k + 1)) * nsq p.2 * w p from funext hwe,
      geoX_const_nsq_mul _ ((hw.differentiable (by norm_num)) p), hsplit]
  rw [e1, e2, hsplit] at hc0
  linear_combination (-1 / 2 : ℝ) * hc0

/-- **Mode-by-mode Pestov identity** (PSU 2015 Prop. 3.4 for `n = 3`, boundary form, cone
coordinates). Let `Ω ⊆ ℝ³` be open and convex, `μ ∈ C²`, and `w ∈ C³` compactly supported with
`w = 0` on `∂Ω × ℝ³` and `w` a vertical eigenfunction of degree `k` (`divᵥ∇ᵥ w = −k(k+1)|ξ|² w`).
If `X w = A + B` with `A, B ∈ C²` compactly supported vertical eigenfunctions of degrees `k + 1`
and `k − 1` (`A = X₊ w`, `B = X₋ w`), then
`∫_{Ω×ℝ³} e^{3μ} ((2k+2)|ξ|²A² − 2k|ξ|²B² − |∇ₕ w|² + curvForm(∇ᵥ w)) = 0`,
i.e. `(2k+2)‖X₊w‖² − 2k‖X₋w‖² = ‖∇ₕw‖² − ∫ curvForm(∇ᵥw)` (the `|ξ|²` weight is the cone form of
the unit-sphere norm; `curvForm ≤ 0` is `K ≤ 0`). -/
theorem pestov_mode {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {w : Phase 3 → ℝ} (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, w (x, ξ) = 0) (k : ℕ) (hwe : IsVertEigen ((k : ℝ) * (k + 1)) w)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hAc : HasCompactSupport A) (hBc : HasCompactSupport B)
    (hAe : IsVertEigen (((k : ℝ) + 1) * (k + 2)) A) (hBe : IsVertEigen (((k : ℝ) - 1) * k) B)
    (hsplit : ∀ p, geoX μ w p = A p + B p) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) *
      ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
        ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)) = 0 := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ := dμ_differentiable_of_contDiff hμ
  have hP := pestov_integrated_convex hμ hΩo hΩc hw2 hc hb
  have hXc : HasCompactSupport (geoX μ w) :=
    hasCompactSupport_of_vanish hc fun p hp => (geoX_vgrad_hgrad_eq_zero (μ := μ) hp).1
  have I1 := setIntegral_vflux Ω hμ (contDiff_geoX hμ hw2) (contDiff_hgrad hμ hw2) hXc
  have I2 := setIntegral_vflux Ω hμ (hA.of_le (by norm_num)) (contDiff_vgrad hB) hAc
  have I3 := setIntegral_vflux Ω hμ (hB.of_le (by norm_num)) (contDiff_vgrad hA) hBc
  set T : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
      ((2 * k + 2) * nsq p.2 * A p ^ 2 - 2 * k * nsq p.2 * B p ^ 2 -
        ∑ i, hgrad μ w p i ^ 2 + curvForm μ p.1 p.2 (vgrad w p)) with hT
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  set D1 : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
    (∑ i, vgrad (geoX μ w) p i * hgrad μ w p i + geoX μ w p * divV (hgrad μ w) p) with hD1
  set D2 : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
    (∑ i, vgrad A p i * vgrad B p i + A p * divV (vgrad B) p) with hD2
  set D3 : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) *
    (∑ i, vgrad B p i * vgrad A p i + B p * divV (vgrad A) p) with hD3
  have hpt : ∀ p, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ w) p i ^ 2 -
        ∑ i, covX μ (vgrad w) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad w p) - 2 * nsq p.2 * geoX μ w p ^ 2) =
      T p + 2 * D1 p + (D2 p - D3 p) / (2 * k + 1) := fun p => by
    simp only [hD1, hD2, hD3]
    have hcov : ∀ i, covX μ (vgrad w) p i = vgrad (geoX μ w) p i - hgrad μ w p i := fun i => by
      linarith [comm_vgrad_geoX hμ1 hdμ hw2 p i]
    rw [divV_hgrad_mode hμ hw k hwe hA hB hAe hBe hsplit p, hAe p, hBe p, hsplit p]
    simp only [hcov, hT, Fin.sum_univ_three]
    field_simp
    ring
  have hTi : Integrable T (volume.restrict (Ω ×ˢ univ)) := by
    have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
    have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
      fun j => (contDiff_dμ_fst hμ j).continuous
    have hd2 : ∀ i j, Continuous (fun p : Phase 3 => d2μ μ i j p.1) := fun i j =>
      ((((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).comp continuous_fst
    have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
      fun i => (contDiff_snd_apply' i (n := 0)).continuous
    have hV : ∀ i, Continuous (fun p => vgrad w p i) := fun i => (contDiff_vgrad hw2 i).continuous
    have hH : ∀ i, Continuous (fun p => hgrad μ w p i) :=
      fun i => (contDiff_hgrad hμ hw2 i).continuous
    have hAc' : Continuous A := hA.continuous
    have hBc' : Continuous B := hB.continuous
    have hE : Continuous (fun p : Phase 3 => Real.exp (3 * μ p.1)) :=
      Real.continuous_exp.comp (continuous_const.mul h3)
    have hEm : Continuous (fun p : Phase 3 => Real.exp (-μ p.1)) :=
      Real.continuous_exp.comp h3.neg
    have hTc : Continuous T := by
      simp only [hT, curvForm, nsq, dotμ, Fin.sum_univ_three]
      exact hE.mul (by fun_prop)
    have hK : IsCompact (tsupport w ∪ tsupport A ∪ tsupport B) :=
      (hc.isCompact.union hAc.isCompact).union hBc.isCompact
    have hTs : HasCompactSupport T := HasCompactSupport.intro hK fun p hp => by
      simp only [mem_union, not_or] at hp
      obtain ⟨⟨hpw, hpA⟩, hpB⟩ := hp
      obtain ⟨-, hv, hh⟩ := geoX_vgrad_hgrad_eq_zero (μ := μ) hpw
      have hv' : vgrad w p = 0 := funext hv
      simp [hT, image_eq_zero_of_notMem_tsupport hpA, image_eq_zero_of_notMem_tsupport hpB, hh,
        hv', curvForm]
    exact (hTc.integrable_of_hasCompactSupport hTs).integrableOn
  simp only [hpt] at hP
  rw [integral_add (f := fun p => T p + 2 * D1 p) (g := fun p => (D2 p - D3 p) / (2 * k + 1))
      (hTi.add (I1.1.const_mul 2)) ((I2.1.sub I3.1).div_const _),
    integral_add (f := T) (g := fun p => 2 * D1 p) hTi (I1.1.const_mul 2),
    integral_const_mul, integral_div, integral_sub (f := D2) (g := D3) I2.1 I3.1,
    I1.2, I2.2, I3.2] at hP
  simpa using hP

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
