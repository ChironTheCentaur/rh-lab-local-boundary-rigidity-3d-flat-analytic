/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.HadamardDivision
public import MathlibExt.Analysis.ODE.RescaledJetStep
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The geodesic field of a metric in boundary normal form

A metric in boundary normal coordinates `(x', x₃) ∈ V × ℝ` is `g = dx₃² + ⟪H(x', x₃) ·, ·⟫`, with
`H` a field of symmetric positive definite operators on the inner product space `V`
(`IsBncMetric`; `V = ℝ²` is the 3D case). Its geodesic equations are the Euler–Lagrange equations
of the energy `½ (ẋ₃² + ⟪H(x) ẋ', ẋ'⟫)`:

* normal: `ẍ₃ = P := ½ ⟪∂ₓ₃H(x) ẋ', ẋ'⟫`;
* tangential: for all `z ∈ V`,
  `⟪H(x) ẍ', z⟫ = ½ ⟪∂_z H(x) ẋ', ẋ'⟫ - ⟪∂_{ẋ'} H(x) ẋ', z⟫ - ẋ₃ ⟪∂ₓ₃H(x) ẋ', z⟫`,
  i.e. `ẍ' = A := H(x)⁻¹ (rhs)` (`geoA_spec`, `eq_geoA_iff`).

The cross terms `g₃ⱼ` vanish and `g₃₃ = 1`, so the `x₃`-equation has no `ẋ₃` terms and `ẋ₃`
enters `A` only through `ẋ₃ ∂ₓ₃H`.

`A` and `P` are `C^∞` (`contDiff_geoA`, `contDiff_geoP`). If `Ĥ = H + x₃^k R` with `R` smooth and
`k ≥ 1`, the fields differ by `x₃^{k-1}` times continuous fields, the form the abstract jet step
`RescaledJetStep.forcing_eq_zero_of_common_zero` takes (`geoA_add_pow`, `geoP_add_pow`), and the
normal forcing at the boundary is `Q(y, 0, w, 0) = (k/2) ⟪R(y, 0) w, w⟫` (`geoQ_zero`).

Piece J3e-2 of the boundary jet determination (BR2 rung J).
-/

@[expose] public section

open Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.ODE.BncGeodesicField

open MathlibExt.Analysis.Calculus.HadamardDivision MathlibExt.Analysis.ODE.RescaledJetStep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uncurried form of a field `H : V → ℝ → W`. -/
def unc2 {W : Type*} (H : V → ℝ → W) (p : V × ℝ) : W := H p.1 p.2

/-- The tangential block `H` of a metric `dx₃² + ⟪H(x', x₃)·, ·⟫` in boundary normal form on
`V × ℝ`: smooth, symmetric and positive definite at every point. -/
structure IsBncMetric (H : V → ℝ → (V →L[ℝ] V)) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) (unc2 H)
  symm : ∀ a x u v, ⟪H a x u, v⟫ = ⟪u, H a x v⟫
  pos : ∀ a x u, u ≠ 0 → 0 < ⟪H a x u, u⟫

/-- Tangential derivative `z ↦ ∂_z H(a, x)`. -/
noncomputable def dTan (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) : V →L[ℝ] V →L[ℝ] V :=
  (fderiv ℝ (unc2 H) (a, x)).comp (inl ℝ V ℝ)

/-- Normal derivative `∂ₓ₃ H(a, x)`. -/
noncomputable def dNor (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) : V →L[ℝ] V :=
  normalDeriv (unc2 H) (a, x)

/-- The gradient `∇_z ⟪Dt(z) b, b⟫`, through the standard orthonormal basis. -/
noncomputable def gradT (Dt : V →L[ℝ] V →L[ℝ] V) (b : V) : V :=
  ∑ i, ⟪Dt (stdOrthonormalBasis ℝ V i) b, b⟫ • stdOrthonormalBasis ℝ V i

theorem inner_gradT (Dt : V →L[ℝ] V →L[ℝ] V) (b z : V) : ⟪gradT Dt b, z⟫ = ⟪Dt z b, b⟫ := by
  set e := stdOrthonormalBasis ℝ V
  have hz : z = ∑ i, ⟪e i, z⟫ • e i := (e.sum_repr' z).symm
  conv_rhs => rw [hz]
  simp only [gradT, sum_inner, inner_smul_left, map_sum, map_smul, sum_apply, smul_apply,
    inner_smul_left, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

/-- The Euler–Lagrange right side, linear in the derivative data `(Dt, Dn)`:
`½ ∇_z ⟪Dt(z) b, b⟫ - Dt(b) b - v Dn b`. -/
noncomputable def rhsL (Dt : V →L[ℝ] V →L[ℝ] V) (Dn : V →L[ℝ] V) (b : V) (v : ℝ) : V :=
  (1 / 2 : ℝ) • gradT Dt b - Dt b b - v • Dn b

/-- Tangential geodesic acceleration `ẍ' = A(x', x₃, ẋ', ẋ₃)` of `dx₃² + ⟪H ·, ·⟫`. -/
noncomputable def geoA (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) (b : V) (v : ℝ) : V :=
  Ring.inverse (H a x) (rhsL (dTan H a x) (dNor H a x) b v)

/-- Normal geodesic acceleration `ẍ₃ = P = ½ ⟪∂ₓ₃H ẋ', ẋ'⟫`. -/
noncomputable def geoP (H : V → ℝ → (V →L[ℝ] V)) (a : V) (x : ℝ) (b : V) (_v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪dNor H a x b, b⟫

theorem inner_rhsL (Dt : V →L[ℝ] V →L[ℝ] V) (Dn : V →L[ℝ] V) (b : V) (v : ℝ) (z : V) :
    ⟪rhsL Dt Dn b v, z⟫ = (1 / 2 : ℝ) * ⟪Dt z b, b⟫ - ⟪Dt b b, z⟫ - v * ⟪Dn b, z⟫ := by
  simp [rhsL, inner_sub_left, inner_smul_left, inner_gradT]

theorem rhsL_add_smul (Dt Dt' : V →L[ℝ] V →L[ℝ] V) (Dn Dn' : V →L[ℝ] V) (c : ℝ) (b : V) (v : ℝ) :
    rhsL (Dt + c • Dt') (Dn + c • Dn') b v = rhsL Dt Dn b v + c • rhsL Dt' Dn' b v := by
  have hg : gradT (Dt + c • Dt') b = gradT Dt b + c • gradT Dt' b := by
    simp only [gradT, add_apply, smul_apply, inner_add_left, inner_smul_left, conj_trivial,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  simp only [rhsL, hg, add_apply, smul_apply]
  module

/-- A positive definite operator on a finite-dimensional space is a unit. -/
theorem isUnit_of_pos {T : V →L[ℝ] V} (hT : ∀ u, u ≠ 0 → 0 < ⟪T u, u⟫) : IsUnit T := by
  have hinj : Function.Injective T := by
    intro u w huw
    by_contra hne
    have hpos := hT (u - w) (sub_ne_zero.mpr hne)
    rw [map_sub, huw, sub_self, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective (f := (T : V →ₗ[ℝ] V)).mp hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩

theorem IsBncMetric.isUnit {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (a : V) (x : ℝ) :
    IsUnit (H a x) :=
  isUnit_of_pos (hH.pos a x)

omit [FiniteDimensional ℝ V] in
theorem inverse_apply_self {T : V →L[ℝ] V} (hT : IsUnit T) (u : V) : T (Ring.inverse T u) = u := by
  change (T * Ring.inverse T) u = u
  rw [Ring.mul_inverse_cancel T hT]; rfl

omit [FiniteDimensional ℝ V] in
theorem inverse_self_apply {T : V →L[ℝ] V} (hT : IsUnit T) (u : V) : Ring.inverse T (T u) = u := by
  change (Ring.inverse T * T) u = u
  rw [Ring.inverse_mul_cancel T hT]; rfl

/-- **Euler–Lagrange form.** `ẍ' = geoA H x ẋ` is the tangential geodesic equation: for all
`z ∈ V`, `⟪H(x) ẍ', z⟫ = ½ ⟪∂_z H(x) ẋ', ẋ'⟫ - ⟪∂_{ẋ'} H(x) ẋ', z⟫ - ẋ₃ ⟪∂ₓ₃H(x) ẋ', z⟫`. -/
theorem geoA_spec {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (a : V) (x : ℝ) (b : V)
    (v : ℝ) (z : V) :
    ⟪H a x (geoA H a x b v), z⟫ =
      (1 / 2 : ℝ) * ⟪dTan H a x z b, b⟫ - ⟪dTan H a x b b, z⟫ - v * ⟪dNor H a x b, z⟫ := by
  rw [geoA, inverse_apply_self (hH.isUnit a x), inner_rhsL]

/-- The geodesic acceleration is the unique solution of the Euler–Lagrange equation. -/
theorem eq_geoA_iff {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (a : V) (x : ℝ) (b : V)
    (v : ℝ) (c : V) :
    c = geoA H a x b v ↔ ∀ z, ⟪H a x c, z⟫ =
      (1 / 2 : ℝ) * ⟪dTan H a x z b, b⟫ - ⟪dTan H a x b b, z⟫ - v * ⟪dNor H a x b, z⟫ := by
  constructor
  · rintro rfl z; exact geoA_spec hH a x b v z
  · intro hc
    have : H a x c = rhsL (dTan H a x) (dNor H a x) b v := by
      refine ext_inner_right ℝ fun z => ?_
      rw [hc z, inner_rhsL]
    rw [geoA, ← this, inverse_self_apply (hH.isUnit a x)]

omit [FiniteDimensional ℝ V] in
theorem contDiff_fderiv_unc2 {H : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ => fderiv ℝ (unc2 H) p) :=
  hH.fderiv_right (m := (⊤ : ℕ∞)) (by exact_mod_cast le_rfl)

omit [FiniteDimensional ℝ V] in
theorem contDiff_dTan {H : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ => dTan H p.1 p.2) := by
  unfold dTan
  exact (contDiff_fderiv_unc2 hH).clm_comp contDiff_const

omit [FiniteDimensional ℝ V] in
theorem contDiff_dNor {H : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ => dNor H p.1 p.2) := by
  unfold dNor normalDeriv
  exact (contDiff_fderiv_unc2 hH).clm_apply contDiff_const

theorem contDiff_inverse {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ => Ring.inverse (H p.1 p.2)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨u, hu⟩ := hH.isUnit p.1 p.2
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) Ring.inverse (unc2 H p) := by
    rw [unc2, ← hu]; exact contDiffAt_ringInverse ℝ u
  exact h1.comp p hH.smooth.contDiffAt

theorem contDiff_rhsL {n : WithTop ℕ∞} {Dt : V × ℝ × V × ℝ → V →L[ℝ] V →L[ℝ] V}
    {Dn : V × ℝ × V × ℝ → V →L[ℝ] V} (hDt : ContDiff ℝ n Dt) (hDn : ContDiff ℝ n Dn) :
    ContDiff ℝ n (fun p : V × ℝ × V × ℝ => rhsL (Dt p) (Dn p) p.2.2.1 p.2.2.2) := by
  have hb : ContDiff ℝ n (fun p : V × ℝ × V × ℝ => p.2.2.1) := by fun_prop
  have hv : ContDiff ℝ n (fun p : V × ℝ × V × ℝ => p.2.2.2) := by fun_prop
  have hg : ContDiff ℝ n (fun p : V × ℝ × V × ℝ => gradT (Dt p) p.2.2.1) := by
    unfold gradT
    refine ContDiff.sum fun i _ => ?_
    exact (ContDiff.inner ℝ ((hDt.clm_apply contDiff_const).clm_apply hb) hb).smul contDiff_const
  unfold rhsL
  exact ((contDiff_const.smul hg).sub ((hDt.clm_apply hb).clm_apply hb)).sub
    (hv.smul (hDn.clm_apply hb))

/-- The tangential geodesic acceleration is `C^∞`. -/
theorem contDiff_geoA {H : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) :
    ContDiff ℝ (⊤ : ℕ∞) (unc4 (geoA H)) := by
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => Ring.inverse (H p.1 p.2.1)) :=
    (contDiff_inverse hH).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hDt : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => dTan H p.1 p.2.1) :=
    (contDiff_dTan hH.smooth).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hDn : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => dNor H p.1 p.2.1) :=
    (contDiff_dNor hH.smooth).comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact hi.clm_apply (contDiff_rhsL hDt hDn)

omit [FiniteDimensional ℝ V] in
/-- The normal geodesic acceleration is `C^∞`. -/
theorem contDiff_geoP {H : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H)) :
    ContDiff ℝ (⊤ : ℕ∞) (unc4 (geoP H)) := by
  have hDn : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => dNor H p.1 p.2.1) :=
    (contDiff_dNor hH).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.2.1) := by fun_prop
  unfold unc4 geoP
  exact contDiff_const.mul (ContDiff.inner ℝ (hDn.clm_apply hb) hb)

/-! ## Perturbation `Ĥ = H + x₃^k R` -/

theorem rhsL_of_eq {Dt Dt1 Dt' : V →L[ℝ] V →L[ℝ] V} {Dn Dn1 Dn' R0 : V →L[ℝ] V} {c d : ℝ}
    (h1 : ∀ z, Dt1 z = Dt z + c • Dt' z) (h2 : Dn1 = Dn + c • Dn' + d • R0) (b : V) (v : ℝ) :
    rhsL Dt1 Dn1 b v = rhsL Dt Dn b v + c • rhsL Dt' Dn' b v - (v * d) • R0 b := by
  have hg : gradT Dt1 b = gradT Dt b + c • gradT Dt' b := by
    simp only [gradT, h1, add_apply, smul_apply, inner_add_left, inner_smul_left, conj_trivial,
      add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  simp only [rhsL, hg, h1, h2, add_apply, smul_apply]
  module

/-- The field `B` of `Â = A + x₃^{k-1} B`. -/
noncomputable def geoB (H Hh R : V → ℝ → (V →L[ℝ] V)) (k : ℕ) (a : V) (x : ℝ) (b : V) (v : ℝ) :
    V :=
  Ring.inverse (Hh a x) (x • rhsL (dTan R a x) (dNor R a x) b v - (v * k) • R a x b) -
    x • Ring.inverse (Hh a x) (R a x (geoA H a x b v))

/-- The field `Q` of `P̂ = P + x₃^{k-1} Q`: `Q = ½ ⟪(x₃ ∂ₓ₃R + k R) ẋ', ẋ'⟫`. -/
noncomputable def geoQ (R : V → ℝ → (V →L[ℝ] V)) (k : ℕ) (a : V) (x : ℝ) (b : V) (_v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x * ⟪dNor R a x b, b⟫ + k * ⟪R a x b, b⟫)

set_option maxRecDepth 4000 in
omit [FiniteDimensional ℝ V] in
theorem dTan_dNor_add_pow {H Hh R : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H))
    (hR : ContDiff ℝ (⊤ : ℕ∞) (unc2 R)) (k : ℕ)
    (heq : ∀ a x, Hh a x = H a x + x ^ k • R a x) (a : V) (x : ℝ) :
    (∀ z, dTan Hh a x z = dTan H a x z + x ^ k • dTan R a x z) ∧
      dNor Hh a x = dNor H a x + x ^ k • dNor R a x + ((k : ℝ) * x ^ (k - 1)) • R a x := by
  have hfun : unc2 Hh = fun q : V × ℝ => H q.1 q.2 + q.2 ^ k • R q.1 q.2 := by
    funext q; exact heq q.1 q.2
  set p : V × ℝ := (a, x)
  have h1 : HasFDerivAt (unc2 H) (fderiv ℝ (unc2 H) p) p :=
    (hH.differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (unc2 R) (fderiv ℝ (unc2 R) p) p :=
    (hR.differentiable (by simp) p).hasFDerivAt
  have hs : HasFDerivAt (Prod.snd : V × ℝ → ℝ) (snd ℝ V ℝ) p := hasFDerivAt_snd
  have hc := (hasDerivAt_pow k p.2).comp_hasFDerivAt p hs
  have hall := h1.add (hc.smul h2)
  have hfun' : unc2 H + ((fun x : ℝ => x ^ k) ∘ (Prod.snd : V × ℝ → ℝ)) • unc2 R = unc2 Hh := by
    funext q; simp [unc2, heq]
  rw [hfun'] at hall
  have hd := hall.fderiv
  constructor
  · intro z
    have := congrArg (fun L => L ((z, 0) : V × ℝ)) hd
    simpa [dTan, p, unc2] using this
  · have := congrArg (fun L => L ((0, 1) : V × ℝ)) hd
    simp only [dNor, normalDeriv] at this ⊢
    rw [this]
    simp [p, unc2, add_assoc]

/-- **Tangential difference.** `geoA Ĥ = geoA H + x₃^{k-1} • geoB`. -/
theorem geoA_add_pow {H Hh R : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    (hR : ContDiff ℝ (⊤ : ℕ∞) (unc2 R)) {k : ℕ} (hk : 1 ≤ k)
    (heq : ∀ a x, Hh a x = H a x + x ^ k • R a x) (a : V) (x : ℝ) (b : V) (v : ℝ) :
    geoA Hh a x b v = geoA H a x b v + x ^ (k - 1) • geoB H Hh R k a x b v := by
  obtain ⟨hT, hN⟩ := dTan_dNor_add_pow hH.smooth hR k heq a x
  have hpow : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ]; congr 1; omega
  rw [geoB]
  set u := geoA H a x b v
  have hu : H a x u = rhsL (dTan H a x) (dNor H a x) b v := inverse_apply_self (hH.isUnit a x) _
  have hI : Ring.inverse (Hh a x) (H a x u) = u - x ^ k • Ring.inverse (Hh a x) (R a x u) := by
    have : H a x u = Hh a x u - x ^ k • R a x u := by rw [heq]; simp
    rw [this, map_sub, map_smul, inverse_self_apply (hHh.isUnit a x)]
  have hr := rhsL_of_eq hT hN b v
  rw [geoA, hr, map_sub, map_add, ← hu, hI]
  simp only [map_sub, map_smul, hpow]
  module

omit [FiniteDimensional ℝ V] in
/-- **Normal difference.** `geoP Ĥ = geoP H + x₃^{k-1} geoQ`. -/
theorem geoP_add_pow {H Hh R : V → ℝ → (V →L[ℝ] V)} (hH : ContDiff ℝ (⊤ : ℕ∞) (unc2 H))
    (hR : ContDiff ℝ (⊤ : ℕ∞) (unc2 R)) {k : ℕ} (hk : 1 ≤ k)
    (heq : ∀ a x, Hh a x = H a x + x ^ k • R a x) (a : V) (x : ℝ) (b : V) (v : ℝ) :
    geoP Hh a x b v = geoP H a x b v + x ^ (k - 1) * geoQ R k a x b v := by
  obtain ⟨-, hN⟩ := dTan_dNor_add_pow hH hR k heq a x
  have hpow : x ^ k = x ^ (k - 1) * x := by
    rw [← pow_succ]; congr 1; omega
  simp only [geoP, geoQ, hN, add_apply, smul_apply, inner_add_left, inner_smul_left, conj_trivial,
    hpow]
  ring

omit [FiniteDimensional ℝ V] in
/-- At the boundary, `Q(y, 0, w, 0) = (k/2) ⟪R(y, 0) w, w⟫`. -/
theorem geoQ_zero (R : V → ℝ → (V →L[ℝ] V)) (k : ℕ) (y w : V) :
    geoQ R k y 0 w 0 = (k / 2 : ℝ) * ⟪R y 0 w, w⟫ := by
  simp only [geoQ]; ring

theorem continuous_geoB {H Hh R : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    (hR : ContDiff ℝ (⊤ : ℕ∞) (unc2 R)) (k : ℕ) : Continuous (unc4 (geoB H Hh R k)) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => (p.1, p.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.1) := contDiff_snd.fst
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.2.1) := by fun_prop
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.2.2 * (k : ℝ)) := by fun_prop
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => Ring.inverse (Hh p.1 p.2.1)) :=
    (contDiff_inverse hHh).comp hp
  have hRc : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => R p.1 p.2.1) := hR.comp hp
  have hr := contDiff_rhsL ((contDiff_dTan hR).comp hp) ((contDiff_dNor hR).comp hp)
  have hA := contDiff_geoA hH
  have h1 := hi.clm_apply ((hx.smul hr).sub (hv.smul (hRc.clm_apply hb)))
  have h2 := hx.smul (hi.clm_apply (hRc.clm_apply hA))
  exact (h1.sub h2).continuous

omit [FiniteDimensional ℝ V] in
theorem contDiff_geoQ {R : V → ℝ → (V →L[ℝ] V)} (hR : ContDiff ℝ (⊤ : ℕ∞) (unc2 R)) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (unc4 (geoQ R k)) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => (p.1, p.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.1) := contDiff_snd.fst
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : V × ℝ × V × ℝ => p.2.2.1) := by fun_prop
  have h1 := ContDiff.inner ℝ (((contDiff_dNor hR).comp hp).clm_apply hb) hb
  have h2 := ContDiff.inner ℝ ((hR.comp hp).clm_apply hb) hb
  unfold unc4 geoQ
  exact contDiff_const.mul ((hx.mul h1).add (contDiff_const.mul h2))

end MathlibExt.Analysis.ODE.BncGeodesicField
