/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Convex.Basic

/-!
# Curved 3D Pestov calculus on the unit sphere bundle of `e^{2μ} δ` (AH84, rungs 1-3, PARTIAL)

Operator layer for the Pestov identity of Paternain–Salo–Uhlmann (Math. Ann. 2015,
arXiv:1404.7009, Prop. 2.2 and Lemma 2.1) for the conformally Euclidean metric
`g = e^{2μ(x)} δ` on `ℝ³`, in cone coordinates `(x, ξ) ∈ ℝ³ × ℝ³` (`Phase 3`).
The unit sphere bundle is `|ξ| = 1` with `v = e^{-μ} ξ`, and every operator below is tangent
to the spheres `|ξ| = r`, so it restricts to `SM`.

* `geoX μ u = e^{-μ} (ξ·∂ₓu + (|ξ|²∇μ − ⟨ξ,∇μ⟩ξ)·∂_ξ u)`: the geodesic vector field `X`.
  `geoX_eq_conformalSpray_pushforward`: `X` is the pushforward of the shared geodesic spray
  `conformalSpray` (AH66G, #1005, copied verbatim) under `sphereLift (x, θ) = (x, e^{-μ}θ)`,
  at every point (on the shell `|θ| = 1` this is the unit-speed geodesic flow).
* `vgrad u = |ξ|²∂_ξu − ⟨ξ,∂_ξu⟩ξ` (vertical gradient `∇ᵥ`, scaled by `|ξ|`),
  `hgrad μ u = e^{-μ}(M(ξ)∂ₓu − ⟨ξ,∇μ⟩ vgrad u)` (horizontal gradient `∇ₕ`),
  `covX μ Y = X Y + e^{-μ}⟨Y,∇μ⟩ξ` (Levi-Civita derivative along the flow on `{v}^⊥`),
  `curvForm μ x ξ Y` (the term `⟨R(Y,v)v, Y⟩` for `g = e^{2μ}δ`, from the
  Kulkarni–Nomizu formula `K(a,b) = −e^{-2μ}(T(a,a)+T(b,b))`, `T = D²μ − dμ⊗dμ + ½|dμ|²δ`),
  `divV`, `divH` (the formal adjoints, with the Liouville weight `e^{3μ}`).

## Proved (standard axioms only)
* `comm_vgrad_geoX`: `∇ᵥ X u − 𝐗 ∇ᵥ u = ∇ₕ u` (PSU Lemma 2.1, first formula).
* `comm_divV_divH`: `divᵥ ∇ₕ u − divₕ ∇ᵥ u = −2 |ξ|² X u` (PSU Lemma 2.1, third formula,
  `n − 1 = 2`, sign from the adjoint convention used here).
* `sum_xi_vgrad`, `sum_xi_hgrad`: `∇ᵥ u, ∇ₕ u ⊥ ξ`.
* `geoX_eq_conformalSpray_pushforward`.
* `comm_covX_hgrad`: `⟨𝐗 ∇ₕ u − ∇ₕ X u, ∇ᵥ u⟩ = curvForm (∇ᵥ u)` (PSU Lemma 2.1, second).

* `geoX_inner`, `divV_smul`, `divH_smul`: Leibniz rules for `X`/`𝐗`, `divᵥ`, `divₕ`.
* `pestov_pointwise` (rung 2): `|∇ᵥXu|² − |𝐗∇ᵥu|² + curvForm(∇ᵥu) − 2|ξ|²(Xu)²
  = X⟨∇ₕu,∇ᵥu⟩ − divₕ(Xu ∇ᵥu) + divᵥ(Xu ∇ₕu)` for `μ, u ∈ C²`.
* `weighted_geoX`, `weighted_divH`, `weighted_divV`: after multiplying by the Liouville weight
  `e^{3μ}`, each right-hand term is a Euclidean divergence on `ℝ³ × ℝ³` with explicit fluxes.
* `pestov_integrated` (rung 2): for `μ, u ∈ C²` and `u` compactly supported on `ℝ³ × ℝ³`,
  `∫ e^{3μ}(|∇ᵥXu|² − |𝐗∇ᵥu|² + curvForm(∇ᵥu) − 2|ξ|²(Xu)²) = 0`
  (PSU Prop. 2.2 on the cone; no boundary terms).
* `geoX_eq_zero_of_pestov` (`m = 0` model): if `curvForm ≤ 0` on orthogonal pairs (`K ≤ 0`),
  `u ∈ C²` is compactly supported and `X u` is constant along the vertical fibres, then `X u = 0`.
* `curvForm_coord0_nonpos`: the non-flat metric `e^{2x₀}δ` satisfies that curvature hypothesis.
* `pestov_integrated_convex` (rung 3, boundary form, PSU Remark 2.3): for `Ω ⊆ ℝ³` open and
  convex and `u ∈ C²` compactly supported with `u = 0` on `∂Ω × ℝ³`,
  `∫_{Ω×ℝ³} e^{3μ}(|∇ᵥXu|² − |𝐗∇ᵥu|² + curvForm(∇ᵥu) − 2|ξ|²(Xu)²) = 0`.
  Engine: `setIntegral_fderiv_single_eq_zero` (`∫_Ω ∂ₖ g = 0` for `g ∈ C¹_c` vanishing on `∂Ω`,
  `Ω` open convex, line-by-line FTC), `setIntegral_dd_ex_eq_zero`, `setIntegral_dd_eξ_eq_zero`.
* `geoX_eq_zero_of_pestov_convex`: the `m = 0` theorem on a convex domain with `u = 0` on the
  boundary: `K ≤ 0` and `∇ᵥ X u = 0` over `Ω` give `X u = 0` on `Ω × ℝ³`.

## NOT YET DONE (PARTIAL; plan in the AH84 handoff)
* `SM` form via polar coordinates (bridge to #1028's `sphereBundleMeasure`);
* the boundary form assumes `u` is the restriction of a global compactly supported `C²` function;
  existence and regularity of `u^f` on a strictly convex domain (rung 4) are not attacked;
* `curvForm` is defined by formula; a bridge to a coordinate Riemann tensor is not attacked;
* solenoidal injectivity for symmetric 2-tensors under `K ≤ 0` on simple domains: not attacked.
  (For general simple metrics in dimension `≥ 3` this is open; PSU 2015, open questions.)
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) : Type := Ed d × Ed d

def ex (i : Fin 3) : Phase 3 := (EuclideanSpace.single i 1, 0)
def eξ (i : Fin 3) : Phase 3 := (0, EuclideanSpace.single i 1)
def dd (e : Phase 3) (f : Phase 3 → ℝ) (q : Phase 3) : ℝ := fderiv ℝ f q e
def dμ (μ : Ed 3 → ℝ) (i : Fin 3) (x : Ed 3) : ℝ := fderiv ℝ μ x (EuclideanSpace.single i 1)

@[fun_prop] lemma differentiableAt_snd_apply (i : Fin 3) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => p.2 i) q :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3))).differentiableAt
@[fun_prop] lemma differentiableAt_fst_apply (i : Fin 3) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => p.1 i) q :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))).differentiableAt

@[simp] lemma fderiv_snd_apply (i : Fin 3) (q e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => p.2 i) q e = e.2 i := by
  have h : (fun p : Phase 3 => p.2 i) = ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3)) : Phase 3 →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]; rfl

@[simp] lemma fderiv_fst_apply (i : Fin 3) (q e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => p.1 i) q e = e.1 i := by
  have h : (fun p : Phase 3 => p.1 i) = ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) : Phase 3 →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]; rfl


example (q : Phase 3) :
    dd (eξ 1) (fun p => p.2 1 * p.2 1 + p.1 0) q = 2 * q.2 1 := by
  unfold dd
  rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_fun_mul (by fun_prop) (by fun_prop)]
  simp [eξ]; ring

def nsq (ξ : Ed 3) : ℝ := ∑ i, ξ i ^ 2
def dotμ (μ : Ed 3 → ℝ) (x ξ : Ed 3) : ℝ := ∑ i, ξ i * dμ μ i x

def sprayZ (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ i, q.2 i * dd (ex i) u q +
    ∑ j, (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) * dd (eξ j) u q

def geoX (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) : ℝ :=
  Real.exp (-μ q.1) * sprayZ μ u q

def vgrad (u : Phase 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  nsq q.2 * dd (eξ i) u q - (∑ j, q.2 j * dd (eξ j) u q) * q.2 i

def hgrad (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  Real.exp (-μ q.1) * ((nsq q.2 * dd (ex i) u q - (∑ j, q.2 j * dd (ex j) u q) * q.2 i) -
    dotμ μ q.1 q.2 * vgrad u q i)

def covX (μ : Ed 3 → ℝ) (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  geoX μ (fun p => Y p i) q + Real.exp (-μ q.1) * (∑ j, Y q j * dμ μ j q.1) * q.2 i

lemma fderiv_dd (e e' : Phase 3) (u : Phase 3 → ℝ) (q : Phase 3) :
    fderiv ℝ (dd e u) q e' = dd e' (dd e u) q := rfl

lemma fderiv_comp_fst_eξ {g : Ed 3 → ℝ} {q : Phase 3} (hg : DifferentiableAt ℝ g q.1) (k : Fin 3) :
    fderiv ℝ (fun p : Phase 3 => g p.1) q (eξ k) = 0 := by
  have : HasFDerivAt (fun p : Phase 3 => g p.1)
      ((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))) q :=
    hg.hasFDerivAt.comp q (hasFDerivAt_fst)
  rw [this.fderiv]; simp [eξ]

lemma dd_comm {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (e e' q : Phase 3) :
    dd e (dd e' u) q = dd e' (dd e u) q := by
  have hsym := (hu.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero q
  have hcomp : ∀ k : Phase 3, fderiv ℝ (fun y => fderiv ℝ u y k) q =
      (ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ u) q) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv
  unfold dd
  rw [hcomp e', hcomp e]
  exact hsym.eq e e'


lemma fderiv_comp_fst {g : Ed 3 → ℝ} {q : Phase 3} (hg : DifferentiableAt ℝ g q.1) (e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => g p.1) q e = fderiv ℝ g q.1 e.1 := by
  have : HasFDerivAt (fun p : Phase 3 => g p.1)
      ((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))) q :=
    hg.hasFDerivAt.comp q (hasFDerivAt_fst)
  rw [this.fderiv]; simp

lemma dd_sprayZ {μ : Ed 3 → ℝ} (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (e q : Phase 3) :
    dd e (sprayZ μ u) q =
      ∑ i, (e.2 i * dd (ex i) u q + q.2 i * dd e (dd (ex i) u) q) +
      ∑ j, (((∑ i, 2 * q.2 i * e.2 i) * dμ μ j q.1 + nsq q.2 * fderiv ℝ (dμ μ j) q.1 e.1 -
            (∑ i, (e.2 i * dμ μ i q.1 + q.2 i * fderiv ℝ (dμ μ i) q.1 e.1)) * q.2 j -
            dotμ μ q.1 q.2 * e.2 j) * dd (eξ j) u q +
          (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) * dd e (dd (eξ j) u) q) := by
  have hd : ∀ j, ∀ p : Phase 3, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) p :=
    fun j p => ((hdμ j) p.1).comp p differentiableAt_fst
  have hu' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => (hu e) p
  change fderiv ℝ (sprayZ μ u) q e = _
  unfold sprayZ nsq dotμ
  simp only [Fin.sum_univ_three]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, add_apply, sub_apply,
    smul_apply, smul_eq_mul, fderiv_snd_apply,
    fderiv_comp_fst ((hdμ _) _)]
  simp only [fderiv_dd]
  ring

lemma differentiable_sprayZ {μ : Ed 3 → ℝ} (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) :
    Differentiable ℝ (sprayZ μ u) := by
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have hu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hu
  intro p
  unfold sprayZ nsq dotμ
  simp only [Fin.sum_univ_three]
  fun_prop

lemma dd_geoX {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (e q : Phase 3) :
    dd e (geoX μ u) q = -(fderiv ℝ μ q.1 e.1) * geoX μ u q +
      Real.exp (-μ q.1) * dd e (sprayZ μ u) q := by
  have hs := differentiable_sprayZ hdμ hu
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ.comp differentiable_fst
  change fderiv ℝ (fun p => Real.exp (-μ p.1) * sprayZ μ u p) q e = _
  rw [fderiv_fun_mul (by fun_prop) (hs q)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show fderiv ℝ (fun p : Phase 3 => Real.exp (-μ p.1)) q e =
      Real.exp (-μ q.1) * (-(fderiv ℝ μ q.1 e.1)) by
    rw [fderiv_exp (by fun_prop)]
    simp only [smul_apply, smul_eq_mul]
    simp only [fderiv_fun_neg, neg_apply, fderiv_comp_fst (hμ _)]]
  unfold geoX dd; ring

lemma dd_vgrad {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (i : Fin 3)
    (e q : Phase 3) :
    dd e (fun p => vgrad u p i) q =
      (∑ j, 2 * q.2 j * e.2 j) * dd (eξ i) u q + nsq q.2 * dd e (dd (eξ i) u) q -
        ((∑ j, (e.2 j * dd (eξ j) u q + q.2 j * dd e (dd (eξ j) u) q)) * q.2 i +
          (∑ j, q.2 j * dd (eξ j) u q) * e.2 i) := by
  have hu' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => (hu e) p
  change fderiv ℝ (fun p => vgrad u p i) q e = _
  unfold vgrad nsq
  simp only [Fin.sum_univ_three]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, add_apply, sub_apply,
    smul_apply, smul_eq_mul, fderiv_snd_apply]
  simp only [fderiv_dd]
  ring

@[simp] lemma ex_fst (i : Fin 3) : (ex i).1 = EuclideanSpace.single i 1 := rfl
@[simp] lemma ex_snd (i : Fin 3) : (ex i).2 = 0 := rfl
@[simp] lemma eξ_fst (i : Fin 3) : (eξ i).1 = 0 := rfl
@[simp] lemma eξ_snd (i : Fin 3) : (eξ i).2 = EuclideanSpace.single i 1 := rfl

theorem comm_vgrad_geoX {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ)
    (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (q : Phase 3) (i : Fin 3) :
    vgrad (geoX μ u) q i - covX μ (vgrad u) q i = hgrad μ u q i := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hX : ∀ k, dd (eξ k) (geoX μ u) q = _ := fun k => dd_geoX hμ hdμ hdu (eξ k) q
  have hV : ∀ k j, dd (ex k) (fun p => vgrad u p j) q = _ := fun k j => dd_vgrad hdu j (ex k) q
  have hV' : ∀ k j, dd (eξ k) (fun p => vgrad u p j) q = _ := fun k j => dd_vgrad hdu j (eξ k) q
  have hS : ∀ k, dd (eξ k) (sprayZ μ u) q = _ := fun k => dd_sprayZ hdμ hdu (eξ k) q
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  rw [vgrad]
  simp only [hX]
  simp only [hS]
  simp only [covX, geoX, sprayZ]
  simp only [hV, hV']
  fin_cases i <;>
  · simp only [hgrad, vgrad, nsq, dotμ, Fin.sum_univ_three, ex_snd, eξ_fst, eξ_snd,
      map_zero, PiLp.zero_apply, EuclideanSpace.single,
      Fin.isValue, Fin.reduceFinMk]
    simp only [c1, c2 1 0, c2 2 0, c2 2 1]
    simp
    ring

/-- verbatim copy of `ConformalGeodesicFlow3D.conformalSpray` (#1005). -/
def conformalSpray {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.2, (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1)

def sphereLift (μ : Ed 3 → ℝ) (q : Phase 3) : Phase 3 := (q.1, Real.exp (-μ q.1) • q.2)

lemma fderiv_apply_eq_sum_dμ (μ : Ed 3 → ℝ) (x v : Ed 3) :
    fderiv ℝ μ x v = ∑ i, v i * dμ μ i x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, dμ]

lemma gradient_apply_eq_dμ (μ : Ed 3 → ℝ) (x : Ed 3) (i : Fin 3) :
    gradient μ x i = dμ μ i x := by
  have h : inner ℝ (gradient μ x) (EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ μ x
      (EuclideanSpace.single i 1) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right] at h
  simpa [dμ] using h

lemma sprayZ_eq_fderiv (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) :
    sprayZ μ u q = fderiv ℝ u q
      (∑ i, q.2 i • ex i + ∑ j, (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) • eξ j) := by
  simp [sprayZ, dd, map_add, map_sum, map_smul]

lemma fderiv_comp_sphereLift {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) {U : Phase 3 → ℝ}
    (hU : Differentiable ℝ U) (q e : Phase 3) :
    fderiv ℝ (fun p => U (sphereLift μ p)) q e = fderiv ℝ U (sphereLift μ q)
      (e.1, Real.exp (-μ q.1) • e.2 - (Real.exp (-μ q.1) * fderiv ℝ μ q.1 e.1) • q.2) := by
  have hf : HasFDerivAt (fun p : Phase 3 => Real.exp (-μ p.1))
      (Real.exp (-μ q.1) • (-(fderiv ℝ μ q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)))) q :=
    (((hμ q.1).hasFDerivAt.comp q hasFDerivAt_fst).neg).exp
  have hL : HasFDerivAt (sphereLift μ) ((ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)).prod
      ((Real.exp (-μ q.1)) • (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3)) +
        ((Real.exp (-μ q.1) • (-(fderiv ℝ μ q.1).comp
          (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)))).smulRight q.2))) q :=
    hasFDerivAt_fst.prodMk (hf.smul hasFDerivAt_snd)
  rw [show (fun p => U (sphereLift μ p)) = U ∘ sphereLift μ from rfl,
    ((hU _).hasFDerivAt.comp q hL).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    neg_apply, smul_eq_mul]
  congr 2
  rw [sub_eq_add_neg, ← neg_smul]; ring_nf

theorem geoX_eq_conformalSpray_pushforward {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ)
    {U : Phase 3 → ℝ} (hU : Differentiable ℝ U) (q : Phase 3) :
    geoX μ (fun p => U (sphereLift μ p)) q =
      fderiv ℝ U (sphereLift μ q) (conformalSpray μ (sphereLift μ q)) := by
  rw [geoX, sprayZ_eq_fderiv, fderiv_comp_sphereLift hμ hU, ← smul_eq_mul, ← map_smul]
  congr 1
  have hn : ‖Real.exp (-μ q.1) • q.2‖ ^ 2 = Real.exp (-μ q.1) ^ 2 * nsq q.2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [nsq, Fin.sum_univ_three, mul_pow]; ring
  simp only [conformalSpray, sphereLift, hn, fderiv_apply_eq_sum_dμ]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, ex, eξ, gradient_apply_eq_dμ, nsq, dotμ]
  all_goals ring


def d2μ (μ : Ed 3 → ℝ) (i j : Fin 3) (x : Ed 3) : ℝ :=
  fderiv ℝ (dμ μ j) x (EuclideanSpace.single i 1)

/-- `curvForm μ x ξ Y = K(ξ,Y)·(|ξ|²|Y|² - ⟨ξ,Y⟩²)` for Euclidean-orthogonal `ξ, Y`. -/
def curvForm (μ : Ed 3 → ℝ) (x ξ : Ed 3) (Y : Fin 3 → ℝ) : ℝ :=
  -(Real.exp (-μ x)) ^ 2 *
    ((∑ i, Y i ^ 2) * ((∑ i, ∑ j, ξ i * ξ j * d2μ μ i j x) - dotμ μ x ξ ^ 2) +
      nsq ξ * ((∑ i, ∑ j, Y i * Y j * d2μ μ i j x) - (∑ i, Y i * dμ μ i x) ^ 2) +
      nsq ξ * (∑ i, Y i ^ 2) * (∑ i, dμ μ i x ^ 2))

/-- `M(ξ) Y = |ξ|² Y - ⟨ξ, Y⟩ ξ`. -/
def projM (ξ : Ed 3) (Y : Fin 3 → ℝ) (k : Fin 3) : ℝ := nsq ξ * Y k - (∑ j, ξ j * Y j) * ξ k


/-- Vertical divergence `div_v Y = ∑ₖ ∂_{ξₖ} (M(ξ) Y)ₖ` on the cone. -/
def divV (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ k, dd (eξ k) (fun p => projM p.2 (Y p) k) q

/-- Horizontal divergence, Liouville-weighted (the `3 ∂ₖμ` term is `e^{-3μ} ∂ₖ e^{3μ}`). -/
def divH (μ : Ed 3 → ℝ) (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ k, (dd (ex k) (fun p => Real.exp (-μ p.1) * projM p.2 (Y p) k) q +
      3 * dμ μ k q.1 * (Real.exp (-μ q.1) * projM q.2 (Y q) k)) -
    ∑ k, dd (eξ k) (fun p => Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) q

section Pestov
variable {μ : Ed 3 → ℝ} {u : Phase 3 → ℝ}

lemma sum_xi_vgrad (u : Phase 3 → ℝ) (q : Phase 3) : ∑ i, q.2 i * vgrad u q i = 0 := by
  simp only [vgrad, nsq, Fin.sum_univ_three]; ring

lemma sum_xi_hgrad (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) :
    ∑ i, q.2 i * hgrad μ u q i = 0 := by
  simp only [hgrad, vgrad, nsq, dotμ, Fin.sum_univ_three]; ring

set_option maxHeartbeats 8000000 in
-- the polynomial identity after unfolding has several hundred monomials for `ring`
theorem comm_divV_divH (hμ : ContDiff ℝ 2 μ) (hu : ContDiff ℝ 2 u) (q : Phase 3) :
    divV (hgrad μ u) q - divH μ (vgrad u) q = -2 * nsq q.2 * geoX μ u q := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hdu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hdu
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ1.comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  have hfd2 : ∀ (a b : Phase 3), fderiv ℝ (fun p => dd a u p) q b = dd b (dd a u) q :=
    fun _ _ => rfl
  have hμ2 : ∀ (i j : Fin 3), fderiv ℝ (dμ μ j) q.1 (EuclideanSpace.single i 1) = d2μ μ i j q.1 :=
    fun _ _ => rfl
  have hμd : fderiv ℝ (fun p : Phase 3 => μ p.1) q = (fderiv ℝ μ q.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) :=
    ((hμ1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  have hfold : ∀ (e : Phase 3) (p : Phase 3), fderiv ℝ u p e = dd e u p := fun _ _ => rfl
  unfold divV divH hgrad vgrad projM geoX sprayZ nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, fderiv_fun_neg, add_apply, sub_apply,
    smul_apply, neg_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), fderiv_exp,
    smul_apply]
  simp only [hfd2, ex_fst, ex_snd, eξ_fst, eξ_snd, map_zero, hμd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst', hμe,
    PiLp.zero_apply, EuclideanSpace.single, Fin.isValue]
  simp only [c1, c2 1 0, c2 2 0, c2 2 1]
  simp only [PiLp.single_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, add_zero, zero_add]
  ring

lemma d2μ_comm (hμ : ContDiff ℝ 2 μ) (i j : Fin 3) (x : Ed 3) : d2μ μ i j x = d2μ μ j i x := by
  have hsym := (hμ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ μ) x :=
    (hμ.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hcomp : ∀ k : Ed 3, fderiv ℝ (fun y => fderiv ℝ μ y k) x =
      (ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ μ) x) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  unfold d2μ dμ
  rw [hcomp, hcomp]
  exact hsym.eq _ _

set_option maxHeartbeats 8000000 in
-- the polynomial identity after unfolding has several hundred monomials for `ring`
theorem comm_covX_hgrad (hμ : ContDiff ℝ 2 μ) (hu : ContDiff ℝ 2 u) (q : Phase 3) :
    ∑ i, (covX μ (hgrad μ u) q i - hgrad μ (geoX μ u) q i) * vgrad u q i =
      curvForm μ q.1 q.2 (vgrad u q) := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hdu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hdu
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ1.comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  have hfd2 : ∀ (a b : Phase 3), fderiv ℝ (fun p => dd a u p) q b = dd b (dd a u) q :=
    fun _ _ => rfl
  have hμ2 : ∀ (i j : Fin 3), fderiv ℝ (dμ μ j) q.1 (EuclideanSpace.single i 1) = d2μ μ i j q.1 :=
    fun _ _ => rfl
  have hμd : fderiv ℝ (fun p : Phase 3 => μ p.1) q = (fderiv ℝ μ q.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) :=
    ((hμ1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  have hfold : ∀ (e : Phase 3) (p : Phase 3), fderiv ℝ u p e = dd e u p := fun _ _ => rfl
  have c3 : ∀ a b, dd (ex a) (dd (ex b) u) q = dd (ex b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c4 : ∀ a b, d2μ μ a b q.1 = d2μ μ b a q.1 := fun a b => d2μ_comm hμ a b q.1
  unfold covX hgrad geoX sprayZ vgrad curvForm nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, fderiv_fun_neg, add_apply, sub_apply,
    smul_apply, neg_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), fderiv_exp,
    smul_apply]
  simp only [hfd2, ex_fst, ex_snd, eξ_fst, eξ_snd, map_zero, hμd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst', hμe, hμ2,
    PiLp.zero_apply, EuclideanSpace.single, Fin.isValue]
  simp only [c1, c2 1 0, c2 2 0, c2 2 1, c3 1 0, c3 2 0, c3 2 1, c4 1 0, c4 2 0, c4 2 1]
  simp only [PiLp.single_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, add_zero, zero_add]
  ring

end Pestov

section PestovIdentity

open MeasureTheory

lemma dd_mul' {f g : Phase 3 → ℝ} {q : Phase 3} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (e : Phase 3) :
    dd e (fun p => f p * g p) q = dd e f q * g q + f q * dd e g q := by
  unfold dd; rw [fderiv_fun_mul hf hg]; simp [smul_eq_mul]; ring

lemma dd_add' {f g : Phase 3 → ℝ} {q : Phase 3} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (e : Phase 3) :
    dd e (fun p => f p + g p) q = dd e f q + dd e g q := by
  unfold dd; rw [fderiv_fun_add hf hg]; simp

lemma geoX_mul {μ : Ed 3 → ℝ} {f g : Phase 3 → ℝ} {q : Phase 3} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) :
    geoX μ (fun p => f p * g p) q = geoX μ f q * g q + f q * geoX μ g q := by
  simp only [geoX, sprayZ, Fin.sum_univ_three, dd_mul' hf hg]; ring

lemma geoX_add {μ : Ed 3 → ℝ} {f g : Phase 3 → ℝ} {q : Phase 3} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) :
    geoX μ (fun p => f p + g p) q = geoX μ f q + geoX μ g q := by
  simp only [geoX, sprayZ, Fin.sum_univ_three, dd_add' hf hg]; ring

/-- Leibniz rule for `X` and `𝐗` on fields orthogonal to `ξ`. -/
theorem geoX_inner {μ : Ed 3 → ℝ} {A B : Phase 3 → Fin 3 → ℝ} {q : Phase 3}
    (hA : ∀ i, DifferentiableAt ℝ (fun p => A p i) q)
    (hB : ∀ i, DifferentiableAt ℝ (fun p => B p i) q)
    (hAξ : ∑ i, q.2 i * A q i = 0) (hBξ : ∑ i, q.2 i * B q i = 0) :
    geoX μ (fun p => ∑ i, A p i * B p i) q =
      ∑ i, covX μ A q i * B q i + ∑ i, A q i * covX μ B q i := by
  have hAB : ∀ i, DifferentiableAt ℝ (fun p => A p i * B p i) q := fun i => (hA i).mul (hB i)
  simp only [Fin.sum_univ_three] at hAξ hBξ ⊢
  rw [geoX_add (f := fun p => A p 0 * B p 0 + A p 1 * B p 1) (g := fun p => A p 2 * B p 2)
      ((hAB 0).add (hAB 1)) (hAB 2),
    geoX_add (f := fun p => A p 0 * B p 0) (g := fun p => A p 1 * B p 1) (hAB 0) (hAB 1),
    geoX_mul (hA 0) (hB 0), geoX_mul (hA 1) (hB 1), geoX_mul (hA 2) (hB 2)]
  simp only [covX, Fin.sum_univ_three]
  linear_combination (-(Real.exp (-μ q.1) * (A q 0 * dμ μ 0 q.1 + A q 1 * dμ μ 1 q.1 +
    A q 2 * dμ μ 2 q.1))) * hBξ - (Real.exp (-μ q.1) * (B q 0 * dμ μ 0 q.1 + B q 1 * dμ μ 1 q.1 +
    B q 2 * dμ μ 2 q.1)) * hAξ


lemma projM_smul (ξ : Ed 3) (b : ℝ) (Y : Fin 3 → ℝ) (k : Fin 3) :
    projM ξ (fun i => b * Y i) k = b * projM ξ Y k := by
  simp only [projM, Fin.sum_univ_three]; ring

lemma differentiableAt_projM {Y : Phase 3 → Fin 3 → ℝ} {q : Phase 3}
    (hY : ∀ i, DifferentiableAt ℝ (fun p => Y p i) q) (k : Fin 3) :
    DifferentiableAt ℝ (fun p => projM p.2 (Y p) k) q := by
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2
  simp only [projM, nsq, Fin.sum_univ_three]
  fun_prop

/-- Leibniz rule for the vertical divergence. -/
theorem divV_smul {b : Phase 3 → ℝ} {Y : Phase 3 → Fin 3 → ℝ} {q : Phase 3}
    (hb : DifferentiableAt ℝ b q) (hY : ∀ i, DifferentiableAt ℝ (fun p => Y p i) q) :
    divV (fun p i => b p * Y p i) q = b q * divV Y q + ∑ i, vgrad b q i * Y q i := by
  have hP := differentiableAt_projM hY
  simp only [divV, projM_smul, dd_mul' hb (hP _)]
  simp only [vgrad, projM, nsq, Fin.sum_univ_three]; ring

/-- Leibniz rule for the (Liouville-weighted) horizontal divergence. -/
theorem divH_smul {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ)
    (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {b : Phase 3 → ℝ} {Y : Phase 3 → Fin 3 → ℝ} {q : Phase 3}
    (hb : DifferentiableAt ℝ b q) (hY : ∀ i, DifferentiableAt ℝ (fun p => Y p i) q) :
    divH μ (fun p i => b p * Y p i) q = b q * divH μ Y q + ∑ i, hgrad μ b q i * Y q i := by
  have hP := differentiableAt_projM hY
  have hm : DifferentiableAt ℝ (fun p : Phase 3 => μ p.1) q := (hμ q.1).comp q differentiableAt_fst
  have hE : ∀ k, DifferentiableAt ℝ (fun p : Phase 3 => Real.exp (-μ p.1) * projM p.2 (Y p) k) q :=
    fun k => (hm.neg.exp).mul (hP k)
  have hd : ∀ j, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) q :=
    fun j => ((hdμ j) q.1).comp q differentiableAt_fst
  have hD : DifferentiableAt ℝ (fun p : Phase 3 => dotμ μ p.1 p.2) q := by
    simp only [dotμ, Fin.sum_univ_three]; fun_prop
  have hF : ∀ k, DifferentiableAt ℝ (fun p : Phase 3 =>
      Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) q :=
    fun k => ((hm.neg.exp).mul hD).mul (hP k)
  have e1 : ∀ k, (fun p : Phase 3 => Real.exp (-μ p.1) * projM p.2 (fun i => b p * Y p i) k) =
      fun p => b p * (Real.exp (-μ p.1) * projM p.2 (Y p) k) := fun k => by
    funext p; rw [projM_smul]; ring
  have e2 : ∀ k, (fun p : Phase 3 =>
      Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (fun i => b p * Y p i) k) =
      fun p => b p * (Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) := fun k => by
    funext p; rw [projM_smul]; ring
  simp only [divH, e1, e2]
  simp only [dd_mul' hb (hE _), dd_mul' hb (hF _), projM_smul]
  simp only [hgrad, vgrad, projM, nsq, dotμ, Fin.sum_univ_three]; ring

lemma dd_differentiable_of_contDiff {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (e : Phase 3) :
    Differentiable ℝ (dd e u) :=
  ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero

lemma dμ_differentiable_of_contDiff {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (j : Fin 3) :
    Differentiable ℝ (dμ μ j) :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero

lemma differentiable_geoX {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) : Differentiable ℝ (geoX μ u) := by
  have hs := differentiable_sprayZ (dμ_differentiable_of_contDiff hμ)
    (dd_differentiable_of_contDiff hu)
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) :=
    (hμ.differentiable (by norm_num)).comp differentiable_fst
  exact (hm.neg.exp).mul hs

lemma differentiable_vgrad {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    Differentiable ℝ (fun p => vgrad u p i) := by
  have h := dd_differentiable_of_contDiff hu
  have h' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => h e p
  intro p
  simp only [vgrad, nsq, Fin.sum_univ_three]; fun_prop

lemma differentiable_hgrad {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    Differentiable ℝ (fun p => hgrad μ u p i) := by
  have h := dd_differentiable_of_contDiff hu
  have h' : ∀ e, Differentiable ℝ (fun p => dd e u p) := h
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) :=
    (hμ.differentiable (by norm_num)).comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (dμ_differentiable_of_contDiff hμ j).comp differentiable_fst
  have hE : Differentiable ℝ (fun p : Phase 3 => Real.exp (-μ p.1)) := hm.neg.exp
  have hd' : ∀ j, ∀ p, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) p := fun j p => hd j p
  have h'' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => h e p
  intro p
  simp only [hgrad, vgrad, nsq, dotμ, Fin.sum_univ_three]
  exact (hE p).mul (by fun_prop)

/-- **Pointwise Pestov identity** for `g = e^{2μ}δ` on `ℝ³` (PSU 2015 Prop. 2.2 before
integration, `n - 1 = 2`):
`|∇ᵥXu|² − |𝐗∇ᵥu|² + ⟨R(∇ᵥu,v)v,∇ᵥu⟩ − 2|ξ|²(Xu)²
  = X⟨∇ₕu,∇ᵥu⟩ − divₕ(Xu ∇ᵥu) + divᵥ(Xu ∇ₕu)`. -/
theorem pestov_pointwise {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) (q : Phase 3) :
    ∑ i, vgrad (geoX μ u) q i ^ 2 - ∑ i, covX μ (vgrad u) q i ^ 2 +
        curvForm μ q.1 q.2 (vgrad u q) - 2 * nsq q.2 * geoX μ u q ^ 2 =
      geoX μ (fun p => ∑ i, hgrad μ u p i * vgrad u p i) q -
        divH μ (fun p i => geoX μ u p * vgrad u p i) q +
        divV (fun p i => geoX μ u p * hgrad μ u p i) q := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ := dμ_differentiable_of_contDiff hμ
  have hX := differentiable_geoX hμ hu q
  have hV : ∀ i, DifferentiableAt ℝ (fun p => vgrad u p i) q := fun i => differentiable_vgrad hu i q
  have hH : ∀ i, DifferentiableAt ℝ (fun p => hgrad μ u p i) q :=
    fun i => differentiable_hgrad hμ hu i q
  rw [geoX_inner hH hV (sum_xi_hgrad μ u q) (sum_xi_vgrad u q), divH_smul hμ1 hdμ hX hV,
    divV_smul hX hH]
  have E1 : ∀ i, vgrad (geoX μ u) q i - covX μ (vgrad u) q i = hgrad μ u q i :=
    comm_vgrad_geoX hμ1 hdμ hu q
  have E2 := comm_covX_hgrad hμ hu q
  have E3 := comm_divV_divH hμ hu q
  simp only [Fin.sum_univ_three] at E2 ⊢
  linear_combination (vgrad (geoX μ u) q 0 + covX μ (vgrad u) q 0) * E1 0 +
    (vgrad (geoX μ u) q 1 + covX μ (vgrad u) q 1) * E1 1 +
    (vgrad (geoX μ u) q 2 + covX μ (vgrad u) q 2) * E1 2 - E2 - geoX μ u q * E3

instance : (volume : Measure (Phase 3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

theorem integral_dd_eq_zero {F : Phase 3 → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (e : Phase 3) : ∫ p, dd e F p = 0 := by
  have hcont : Continuous (fun p => dd e F p) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : Integrable (fun p => dd e F p) :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) e)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Phase 3 => (1 : ℝ)) (g := F) (v := e) (by simp)
    (by simpa [dd] using hI) (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hF.differentiable one_ne_zero) x)
  simpa [dd] using h


lemma exp_mul_fst_fderiv {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) (c : ℝ) (q e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => Real.exp (c * μ p.1)) q e =
      c * fderiv ℝ μ q.1 e.1 * Real.exp (c * μ q.1) := by
  have h : HasFDerivAt (fun p : Phase 3 => μ p.1) ((fderiv ℝ μ q.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))) q := (hμ q.1).hasFDerivAt.comp q hasFDerivAt_fst
  rw [((h.const_mul c).exp).fderiv]; simp; ring

/-- Lemma A: `e^{3μ} X a` is a Euclidean divergence on `ℝ³ × ℝ³`. -/
theorem weighted_geoX {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {a : Phase 3 → ℝ} {q : Phase 3}
    (ha : DifferentiableAt ℝ a q) :
    Real.exp (3 * μ q.1) * geoX μ a q =
      ∑ k, dd (ex k) (fun p => Real.exp (2 * μ p.1) * p.2 k * a p) q +
      ∑ k, dd (eξ k) (fun p => Real.exp (2 * μ p.1) *
        (nsq p.2 * dμ μ k p.1 - dotμ μ p.1 p.2 * p.2 k) * a p) q := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hd : ∀ j, ∀ p, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) p :=
    fun j p => ((hdμ j) p.1).comp p differentiableAt_fst
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  have hE : Real.exp (3 * μ q.1) * Real.exp (-μ q.1) = Real.exp (2 * μ q.1) := by
    rw [← Real.exp_add]; ring_nf
  have hfold : ∀ (e : Phase 3), fderiv ℝ a q e = dd e a q := fun _ => rfl
  set D := q.2 0 * dμ μ 0 q.1 + q.2 1 * dμ μ 1 q.1 + q.2 2 * dμ μ 2 q.1 with hD
  unfold geoX sprayZ nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, add_apply, sub_apply, smul_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), exp_mul_fst_fderiv hμ1, hfold]
  simp only [ex_fst, ex_snd, eξ_fst, eξ_snd, map_zero, hμe,
    PiLp.zero_apply, EuclideanSpace.single, Fin.isValue]
  simp only [PiLp.single_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, add_zero, zero_add]
  linear_combination (q.2 0 * dd (ex 0) a q + q.2 1 * dd (ex 1) a q + q.2 2 * dd (ex 2) a q +
    ((q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) * dμ μ 0 q.1 - D * q.2 0) * dd (eξ 0) a q +
    ((q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) * dμ μ 1 q.1 - D * q.2 1) * dd (eξ 1) a q +
    ((q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2) * dμ μ 2 q.1 - D * q.2 2) * dd (eξ 2) a q) * hE

lemma dd_exp_mul_fst {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) (c : ℝ) (q : Phase 3) (k : Fin 3) :
    dd (ex k) (fun p : Phase 3 => Real.exp (c * μ p.1)) q = c * dμ μ k q.1 * Real.exp (c * μ q.1) ∧
    dd (eξ k) (fun p : Phase 3 => Real.exp (c * μ p.1)) q = 0 := by
  unfold dd; rw [exp_mul_fst_fderiv hμ, exp_mul_fst_fderiv hμ]; simp [dμ]

lemma differentiableAt_exp_mul_fst {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) (c : ℝ) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => Real.exp (c * μ p.1)) q := by
  have : DifferentiableAt ℝ (fun p : Phase 3 => μ p.1) q := (hμ q.1).comp q differentiableAt_fst
  fun_prop

/-- `e^{3μ} divᵥ Y` is a Euclidean `ξ`-divergence. -/
theorem weighted_divV {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) {Y : Phase 3 → Fin 3 → ℝ}
    {q : Phase 3} (hY : ∀ k, DifferentiableAt ℝ (fun p => projM p.2 (Y p) k) q) :
    Real.exp (3 * μ q.1) * divV Y q =
      ∑ k, dd (eξ k) (fun p => Real.exp (3 * μ p.1) * projM p.2 (Y p) k) q := by
  simp only [divV, Finset.mul_sum, dd_mul' (differentiableAt_exp_mul_fst hμ 3 q) (hY _),
    (dd_exp_mul_fst hμ 3 q _).2]
  simp

/-- `e^{3μ} divₕ Y` is a Euclidean divergence on `ℝ³ × ℝ³`. -/
theorem weighted_divH {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) {Y : Phase 3 → Fin 3 → ℝ}
    {q : Phase 3} (hY : ∀ k, DifferentiableAt ℝ (fun p => Real.exp (-μ p.1) * projM p.2 (Y p) k) q)
    (hY' : ∀ k, DifferentiableAt ℝ
      (fun p => Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) q) :
    Real.exp (3 * μ q.1) * divH μ Y q =
      ∑ k, dd (ex k) (fun p => Real.exp (2 * μ p.1) * projM p.2 (Y p) k) q -
      ∑ k, dd (eξ k) (fun p => Real.exp (2 * μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) q := by
  have hE : ∀ x : Ed 3, Real.exp (2 * μ x) = Real.exp (3 * μ x) * Real.exp (-μ x) := fun x => by
    rw [← Real.exp_add]; ring_nf
  have e1 : ∀ k, (fun p : Phase 3 => Real.exp (2 * μ p.1) * projM p.2 (Y p) k) =
      fun p => Real.exp (3 * μ p.1) * (Real.exp (-μ p.1) * projM p.2 (Y p) k) := fun k => by
    funext p; rw [hE]; ring
  have e2 : ∀ k, (fun p : Phase 3 => Real.exp (2 * μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) =
      fun p => Real.exp (3 * μ p.1) * (Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) :=
    fun k => by funext p; rw [hE]; ring
  simp only [e1, e2]
  simp only [dd_mul' (differentiableAt_exp_mul_fst hμ 3 q) (hY _),
    dd_mul' (differentiableAt_exp_mul_fst hμ 3 q) (hY' _),
    (dd_exp_mul_fst hμ 3 q _).1, (dd_exp_mul_fst hμ 3 q _).2, divH]
  simp only [Fin.sum_univ_three]; ring


@[fun_prop] lemma contDiff_snd_apply' (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : Phase 3 => p.2 i) :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3))).contDiff

lemma contDiff_dd {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (e : Phase 3) :
    ContDiff ℝ 1 (fun p => dd e u p) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma contDiff_dμ_fst {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (j : Fin 3) :
    ContDiff ℝ 1 (fun p : Phase 3 => dμ μ j p.1) :=
  ((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).comp contDiff_fst

lemma contDiff_mu_fst {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) :
    ContDiff ℝ 1 (fun p : Phase 3 => μ p.1) :=
  (hμ.of_le (by norm_num)).comp contDiff_fst

lemma contDiff_geoX {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (geoX μ u) := by
  have h1 := contDiff_dd hu; have h2 := contDiff_dμ_fst hμ; have h3 := contDiff_mu_fst hμ
  unfold geoX sprayZ nsq dotμ; simp only [Fin.sum_univ_three]
  exact (ContDiff.exp h3.neg).mul (by fun_prop)

lemma contDiff_vgrad {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 3) :
    ContDiff ℝ 1 (fun p => vgrad u p i) := by
  have h1 := contDiff_dd hu
  unfold vgrad nsq; simp only [Fin.sum_univ_three]; fun_prop

lemma contDiff_hgrad {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin 3) : ContDiff ℝ 1 (fun p => hgrad μ u p i) := by
  have h1 := contDiff_dd hu; have h2 := contDiff_dμ_fst hμ; have h3 := contDiff_mu_fst hμ
  unfold hgrad vgrad nsq dotμ; simp only [Fin.sum_univ_three]
  exact (ContDiff.exp h3.neg).mul (by fun_prop)


lemma dd_eq_zero_of_notMem_tsupport {u : Phase 3 → ℝ} {p : Phase 3} (hp : p ∉ tsupport u)
    (e : Phase 3) : dd e u p = 0 := by
  have : fderiv ℝ u p = 0 := by
    by_contra h; exact hp (support_fderiv_subset (𝕜 := ℝ) h)
  simp [dd, this]

lemma integrable_and_integral_sum_dd {F : Fin 3 → Phase 3 → ℝ} (e : Fin 3 → Phase 3)
    (hF : ∀ k, ContDiff ℝ 1 (F k)) (hc : ∀ k, HasCompactSupport (F k)) :
    Integrable (fun p => ∑ k, dd (e k) (F k) p) ∧ ∫ p, ∑ k, dd (e k) (F k) p = 0 := by
  have hI : ∀ k, Integrable (fun p => dd (e k) (F k) p) := fun k =>
    ((hF k).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((hc k).fderiv_apply (𝕜 := ℝ) (e k))
  simp only [Fin.sum_univ_three]
  refine ⟨((hI 0).add (hI 1)).add (hI 2), ?_⟩
  rw [integral_add (f := fun p => dd (e 0) (F 0) p + dd (e 1) (F 1) p) ((hI 0).add (hI 1)) (hI 2),
    integral_add (hI 0) (hI 1),
    integral_dd_eq_zero (hF 0) (hc 0), integral_dd_eq_zero (hF 1) (hc 1),
    integral_dd_eq_zero (hF 2) (hc 2)]
  norm_num


lemma geoX_vgrad_hgrad_eq_zero {μ : Ed 3 → ℝ} {u : Phase 3 → ℝ} {p : Phase 3}
    (hp : p ∉ tsupport u) :
    geoX μ u p = 0 ∧ (∀ i, vgrad u p i = 0) ∧ (∀ i, hgrad μ u p i = 0) := by
  have h := dd_eq_zero_of_notMem_tsupport hp
  refine ⟨by simp [geoX, sprayZ, h], fun i => by simp [vgrad, h],
    fun i => by simp [hgrad, vgrad, h]⟩

lemma hasCompactSupport_of_vanish {u F : Phase 3 → ℝ} (hc : HasCompactSupport u)
    (hF : ∀ p, p ∉ tsupport u → F p = 0) : HasCompactSupport F :=
  hc.mono' (fun p hp => by_contra fun h => hp (hF p h))

/-- **Integrated Pestov identity** on `ℝ³ × ℝ³` for `g = e^{2μ}δ` and compactly supported `u`
(Liouville weight `e^{3μ}`; PSU 2015 Prop. 2.2, with `n − 1 = 2`). -/
theorem pestov_integrated {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    ∫ p, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 - ∑ i, covX μ (vgrad u) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX μ u p ^ 2) = 0 := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have cX := contDiff_geoX hμ hu
  have cV := contDiff_vgrad hu
  have cH := contDiff_hgrad hμ hu
  have c2 := contDiff_dμ_fst hμ
  have c3 := contDiff_mu_fst hμ
  have cE : ∀ c : ℝ, ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (c * μ p.1)) :=
    fun c => ContDiff.exp (contDiff_const.mul c3)
  have cEm : ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (-μ p.1)) := ContDiff.exp c3.neg
  set a : Phase 3 → ℝ := fun p => ∑ i, hgrad μ u p i * vgrad u p i with ha_def
  set Y1 : Phase 3 → Fin 3 → ℝ := fun p i => geoX μ u p * vgrad u p i with hY1
  set Y2 : Phase 3 → Fin 3 → ℝ := fun p i => geoX μ u p * hgrad μ u p i with hY2
  have ca : ContDiff ℝ 1 a := by simp only [ha_def, Fin.sum_univ_three]; fun_prop
  have cP1 : ∀ k, ContDiff ℝ 1 (fun p => projM p.2 (Y1 p) k) := fun k => by
    simp only [hY1, projM, nsq, Fin.sum_univ_three]; fun_prop
  have cP2 : ∀ k, ContDiff ℝ 1 (fun p => projM p.2 (Y2 p) k) := fun k => by
    simp only [hY2, projM, nsq, Fin.sum_univ_three]; fun_prop
  have cD : ContDiff ℝ 1 (fun p : Phase 3 => dotμ μ p.1 p.2) := by
    simp only [dotμ, Fin.sum_univ_three]; fun_prop
  let A1 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) * p.2 k * a p
  let A2 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) *
    (nsq p.2 * dμ μ k p.1 - dotμ μ p.1 p.2 * p.2 k) * a p
  let B1 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) * projM p.2 (Y1 p) k
  let B2 : Fin 3 → Phase 3 → ℝ := fun k p =>
    Real.exp (2 * μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y1 p) k
  let C : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (3 * μ p.1) * projM p.2 (Y2 p) k
  have hpt : ∀ p, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
      ∑ i, covX μ (vgrad u) p i ^ 2 + curvForm μ p.1 p.2 (vgrad u p) -
      2 * nsq p.2 * geoX μ u p ^ 2) =
      ((∑ k, dd (ex k) (A1 k) p + ∑ k, dd (eξ k) (A2 k) p) -
        (∑ k, dd (ex k) (B1 k) p - ∑ k, dd (eξ k) (B2 k) p)) + ∑ k, dd (eξ k) (C k) p := by
    intro p
    rw [pestov_pointwise hμ hu p, mul_add, mul_sub,
      weighted_geoX hμ ((ca.differentiable one_ne_zero) p),
      weighted_divH hμ1 (fun k => ((cEm.mul (cP1 k)).differentiable one_ne_zero) p)
        (fun k => (((cEm.mul cD).mul (cP1 k)).differentiable one_ne_zero) p),
      weighted_divV hμ1 (fun k => ((cP2 k).differentiable one_ne_zero) p)]
  have van := fun p (hp : p ∉ tsupport u) => geoX_vgrad_hgrad_eq_zero (μ := μ) hp
  have vA1 : ∀ k, HasCompactSupport (A1 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [A1, ha_def, (van p hp).2.1, (van p hp).2.2])
  have vA2 : ∀ k, HasCompactSupport (A2 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [A2, ha_def, (van p hp).2.1, (van p hp).2.2])
  have vB1 : ∀ k, HasCompactSupport (B1 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [B1, hY1, projM, (van p hp).1])
  have vB2 : ∀ k, HasCompactSupport (B2 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [B2, hY1, projM, (van p hp).1])
  have vC : ∀ k, HasCompactSupport (C k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [C, hY2, projM, (van p hp).1])
  have IA1 := integrable_and_integral_sum_dd ex (fun k => by simp only [A1]; fun_prop) vA1
  have IA2 := integrable_and_integral_sum_dd eξ
    (fun k => by simp only [A2, nsq, dotμ, Fin.sum_univ_three]; fun_prop) vA2
  have IB1 := integrable_and_integral_sum_dd ex (fun k => (cE 2).mul (cP1 k)) vB1
  have IB2 := integrable_and_integral_sum_dd eξ (fun k => ((cE 2).mul cD).mul (cP1 k)) vB2
  have IC := integrable_and_integral_sum_dd eξ (fun k => (cE 3).mul (cP2 k)) vC
  simp only [hpt]
  set S1 := fun p => ∑ k, dd (ex k) (A1 k) p
  set S2 := fun p => ∑ k, dd (eξ k) (A2 k) p
  set S3 := fun p => ∑ k, dd (ex k) (B1 k) p
  set S4 := fun p => ∑ k, dd (eξ k) (B2 k) p
  set S5 := fun p => ∑ k, dd (eξ k) (C k) p
  change ∫ p, S1 p + S2 p - (S3 p - S4 p) + S5 p = 0
  rw [integral_add (f := fun p => S1 p + S2 p - (S3 p - S4 p))
      ((IA1.1.add IA2.1).sub (IB1.1.sub IB2.1)) IC.1,
    integral_sub (f := fun p => S1 p + S2 p) (g := fun p => S3 p - S4 p)
      (IA1.1.add IA2.1) (IB1.1.sub IB2.1),
    integral_add (f := S1) (g := S2) IA1.1 IA2.1, integral_sub (f := S3) (g := S4) IB1.1 IB2.1,
    IA1.2, IA2.2, IB1.2, IB2.2, IC.2]
  norm_num


lemma continuous_dd {g : Phase 3 → ℝ} (hg : ContDiff ℝ 1 g) (e : Phase 3) :
    Continuous (fun p => dd e g p) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_geoX_of_C1 {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {g : Phase 3 → ℝ}
    (hg : ContDiff ℝ 1 g) : Continuous (geoX μ g) := by
  have h1 := continuous_dd hg
  have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (contDiff_dμ_fst hμ j).continuous
  have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
  have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
    fun i => (contDiff_snd_apply' i (n := 0)).continuous
  unfold geoX sprayZ nsq dotμ; simp only [Fin.sum_univ_three]
  exact (Real.continuous_exp.comp h3.neg).mul (by fun_prop)

/-- **`m = 0` injectivity from the Pestov identity** (model case on `ℝ³ × ℝ³`, compact support):
if `g = e^{2μ}δ` has non-positive sectional curvature (`curvForm ≤ 0` on orthogonal pairs),
`u ∈ C²` is compactly supported, and `X u = f` with `f` constant along the vertical fibres
(`∇ᵥ f = 0`, e.g. `f(x, ξ) = f₀(x) ρ(|ξ|)`), then `X u = 0`, so `f = 0`. -/
theorem geoX_eq_zero_of_pestov {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hf : ∀ q i, vgrad (geoX μ u) q i = 0) : ∀ q, geoX μ u q = 0 := by
  have hI := pestov_integrated hμ hu hc
  simp only [hf, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_sub] at hI
  set G : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * (∑ i, covX μ (vgrad u) p i ^ 2 -
    curvForm μ p.1 p.2 (vgrad u p) + 2 * nsq p.2 * geoX μ u p ^ 2) with hG
  have hIG : ∫ p, G p = 0 := by
    have : (fun p => G p) = fun p => -(Real.exp (3 * μ p.1) * (-∑ i, covX μ (vgrad u) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX μ u p ^ 2)) := by
      funext p; simp only [hG]; ring
    rw [this, integral_neg, hI, neg_zero]
  have hGnn : ∀ p, 0 ≤ G p := fun p => by
    have hk := hK p.1 p.2 (vgrad u p) (sum_xi_vgrad u p)
    have hn : 0 ≤ nsq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : 0 ≤ ∑ i, covX μ (vgrad u) p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (geoX μ u p)])
  have hGc : Continuous G := by
    have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
    have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
      fun j => (contDiff_dμ_fst hμ j).continuous
    have hd2 : ∀ i j, Continuous (fun p : Phase 3 => d2μ μ i j p.1) := fun i j =>
      ((((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).comp continuous_fst
    have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
      fun i => (contDiff_snd_apply' i (n := 0)).continuous
    have hV : ∀ i, Continuous (fun p => vgrad u p i) := fun i => (contDiff_vgrad hu i).continuous
    have hXV : ∀ i, Continuous (geoX μ (fun p => vgrad u p i)) :=
      fun i => continuous_geoX_of_C1 hμ (contDiff_vgrad hu i)
    have hX : Continuous (geoX μ u) := (contDiff_geoX hμ hu).continuous
    have hE : ∀ c : ℝ, Continuous (fun p : Phase 3 => Real.exp (c * μ p.1)) :=
      fun c => Real.continuous_exp.comp (continuous_const.mul h3)
    have hEm : Continuous (fun p : Phase 3 => Real.exp (-μ p.1)) :=
      Real.continuous_exp.comp h3.neg
    have hEm2 : Continuous (fun p : Phase 3 => (Real.exp (-μ p.1)) ^ 2) := hEm.pow 2
    simp only [hG, covX, curvForm, nsq, dotμ, Fin.sum_univ_three]
    exact (hE 3).mul (by fun_prop)
  have hGs : HasCompactSupport G := by
    refine hasCompactSupport_of_vanish hc (fun p hp => ?_)
    obtain ⟨h1, h2, _⟩ := geoX_vgrad_hgrad_eq_zero (μ := μ) hp
    have hts : ∀ i, p ∉ tsupport (fun q => vgrad u q i) := fun i h => by
      have hsub : Function.support (fun q => vgrad u q i) ⊆ tsupport u := fun q hq =>
        by_contra fun hq' => (Function.mem_support.mp hq)
          ((geoX_vgrad_hgrad_eq_zero (μ := μ) hq').2.1 i)
      exact hp (closure_minimal hsub (isClosed_tsupport u) h)
    have h3 : ∀ i, geoX μ (fun q => vgrad u q i) p = 0 := fun i => by
      simp [geoX, sprayZ, dd_eq_zero_of_notMem_tsupport (hts i)]
    simp [hG, covX, curvForm, nsq, h1, h2, h3]
  have hG0 : ∀ p, G p = 0 := fun p => by
    by_contra h
    have := hGc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) hGs
      (fun p => hGnn p) h
    linarith
  intro q
  have hq := hG0 q
  have hk := hK q.1 q.2 (vgrad u q) (sum_xi_vgrad u q)
  have hn : 0 ≤ nsq q.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc2 : 0 ≤ ∑ i, covX μ (vgrad u) q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : nsq q.2 * geoX μ u q ^ 2 = 0 := by
    have h3 := (mul_eq_zero.mp hq).resolve_left (Real.exp_pos _).ne'
    nlinarith [mul_nonneg hn (sq_nonneg (geoX μ u q))]
  rcases mul_eq_zero.mp hz with h | h
  · have h0 : ∀ i, q.2 i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (q.2 i))).mp h i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [geoX, sprayZ, dotμ, h, h0]
  · exact pow_eq_zero_iff two_ne_zero |>.mp h


/-- The first coordinate `x ↦ x₀`, so that `e^{2μ}δ = e^{2x₀}δ` (a non-flat witness, `K ≤ 0`). -/
def coord0 (x : Ed 3) : ℝ := x 0

lemma coord0_eq_clm : coord0 = ⇑(EuclideanSpace.proj (0 : Fin 3) : Ed 3 →L[ℝ] ℝ) := rfl

lemma contDiff_coord0 : ContDiff ℝ 2 coord0 := by
  rw [coord0_eq_clm]; exact ContinuousLinearMap.contDiff _

lemma dμ_coord0 (i : Fin 3) (x : Ed 3) : dμ coord0 i x = if i = 0 then 1 else 0 := by
  simp only [dμ, coord0_eq_clm, ContinuousLinearMap.fderiv]
  by_cases h : i = 0 <;> simp [h, EuclideanSpace.single]

lemma d2μ_coord0 (i j : Fin 3) (x : Ed 3) : d2μ coord0 i j x = 0 := by
  have : dμ coord0 j = fun _ => if j = 0 then 1 else 0 := funext (dμ_coord0 j)
  simp [d2μ, this]

/-- `e^{2x₀}δ` has non-positive sectional curvature: `curvForm ≤ 0` on orthogonal pairs. -/
theorem curvForm_coord0_nonpos (x ξ : Ed 3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    curvForm coord0 x ξ Y ≤ 0 := by
  simp only [curvForm, dotμ, nsq, d2μ_coord0, dμ_coord0, Fin.sum_univ_three] at hξY ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, mul_one,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hb : ξ 0 ^ 2 * Y 0 ^ 2 ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2) := by
    have : ξ 0 * Y 0 = -(ξ 1 * Y 1 + ξ 2 * Y 2) := by linarith
    rw [show ξ 0 ^ 2 * Y 0 ^ 2 = (ξ 0 * Y 0) ^ 2 by ring, this]
    nlinarith [sq_nonneg (ξ 1 * Y 2 - ξ 2 * Y 1)]
  have he : 0 ≤ Real.exp (-coord0 x) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg he (show 0 ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2) - ξ 0 ^ 2 * Y 0 ^ 2
    by linarith)]

end PestovIdentity

/-! ### Boundary form on a convex domain (rung 3)

PSU 2015 Remark 2.3 in cone coordinates: the boundary of `SM` is the cone `∂Ω × ℝ³`, and if
`u = 0` there, every flux in the Pestov identity has zero normal component on it (the `x`-fluxes
carry a factor `∇ᵥu`, which vanishes when `u(x, ·) ≡ 0`; the `ξ`-fluxes integrate over whole
fibres). Mathlib's divergence theorem is only on boxes, so the `x`-fluxes are integrated line by
line: on a convex `Ω` every line meets `Ω` in an open interval, whose frontier has at most two
points, and the countable-exception fundamental theorem of calculus applies to `1_Ω F`. Only
convexity is used (strict convexity enters at rung 4, regularity of `u^f`). -/

section PestovBoundary

open MeasureTheory Set

lemma frontier_subset_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) (ho : IsOpen I) :
    frontier I ⊆ {sInf I, sSup I} := by
  intro t ht
  have hcl : t ∈ closure I := ht.1
  have htI : t ∉ I := by rw [← ho.interior_eq]; exact ht.2
  have hne : I.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hcl
  by_cases hlow : t ∈ lowerBounds I
  · left; exact ((isGLB_of_mem_closure hlow hcl).csInf_eq hne).symm
  · right
    have hup : t ∈ upperBounds I := by
      intro b hb
      by_contra hbt; push Not at hbt
      apply hlow; intro a ha
      by_contra hat; push Not at hat
      exact htI (hI.out ha hb ⟨hat.le, hbt.le⟩)
    exact ((isLUB_of_mem_closure hup hcl).csSup_eq hne).symm

lemma frontier_countable_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) (ho : IsOpen I) :
    (frontier I).Countable :=
  ((Set.toFinite _).countable).mono (frontier_subset_of_ordConnected hI ho)

/-- 1D core: `∫_I f' = 0` for `I ⊆ ℝ` open, order-connected, `f` C¹ vanishing on `∂I` and
outside `[-R, R]`. -/
lemma integral_indicator_deriv_eq_zero {I : Set ℝ} (hI : I.OrdConnected) (ho : IsOpen I)
    {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f')
    (hb : ∀ t ∈ frontier I, f t = 0) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ t, R < |t| → f t = 0 ∧ f' t = 0) :
    ∫ t, I.indicator f' t = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hg : Continuous (I.indicator f) := continuous_indicator hb hfc.continuousOn
  have hgd : ∀ t ∉ frontier I, HasDerivAt (I.indicator f) (I.indicator f' t) t := by
    intro t ht
    by_cases htI : t ∈ I
    · rw [indicator_of_mem htI]
      exact (hd t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds htI) fun s hs => indicator_of_mem hs f)
    · have hcl : t ∉ closure I := fun h => ht ⟨h, by rw [ho.interior_eq]; exact htI⟩
      rw [indicator_of_notMem htI]
      have : I.indicator f =ᶠ[nhds t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl)
          fun s hs => indicator_of_notMem (fun h => hs (subset_closure h)) f
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq this
  set a := R + 1
  have hout : ∀ t, t ∉ Icc (-a) a → I.indicator f' t = 0 := by
    intro t ht
    have : R < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [indicator, (hR t this).2]
  have hint : IntegrableOn (I.indicator f') (Icc (-a) a) :=
    (hc.integrableOn_Icc).indicator ho.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (I.indicator f) (I.indicator f')
    (by linarith) (frontier_countable_of_ordConnected hI ho) hg.continuousOn
    (fun t ht => hgd t ht.2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hint)]
  have h1 : f a = 0 := (hR a (by rw [abs_of_pos (by linarith)]; linarith)).1
  have h2 : f (-a) = 0 := (hR (-a) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
  simp [indicator, h1, h2]

lemma integral_line_indicator_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hb : ∀ x ∈ frontier Ω, g x = 0) (a w : E) :
    ∫ t : ℝ, Ω.indicator (fun x => fderiv ℝ g x w) (a + t • w) = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  set l : ℝ → E := fun t => a + t • w with hl
  have hlc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  set I : Set ℝ := l ⁻¹' Ω
  have hIo : IsOpen I := hΩo.preimage hlc
  have hIc : I.OrdConnected := by
    rw [← convex_iff_ordConnected]
    intro x hx y hy s r hs hr hsr
    obtain rfl : r = 1 - s := by linarith
    have := hΩc hx hy hs hr hsr
    simp only [I, mem_preimage, hl] at this ⊢
    convert this using 1
    simp only [smul_eq_mul]; module
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hd : ∀ t, HasDerivAt (fun t => g (l t)) (fderiv ℝ g (l t) w) t := by
    intro t
    have h1 : HasDerivAt l w t := by
      simpa [hl] using ((hasDerivAt_id t).smul_const w).const_add a
    have := (hgd (l t)).hasFDerivAt.comp_hasDerivAt t h1
    simpa [Function.comp_def] using this
  have hc : Continuous fun t => fderiv ℝ g (l t) w :=
    ((hg.continuous_fderiv one_ne_zero).comp hlc).clm_apply continuous_const
  have hfr : ∀ t ∈ frontier I, g (l t) = 0 := fun t ht => hb _ (hlc.frontier_preimage_subset Ω ht)
  obtain ⟨r, hr⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set R := (|r| + ‖a‖) / ‖w‖
  have hR0 : 0 ≤ R := div_nonneg (by positivity) hwpos.le
  have hR : ∀ t, R < |t| → g (l t) = 0 ∧ fderiv ℝ g (l t) w = 0 := by
    intro t ht
    have hn : |r| < ‖l t‖ := by
      have h1 : |r| + ‖a‖ < |t| * ‖w‖ := by rwa [div_lt_iff₀ hwpos] at ht
      have h2 : ‖t • w‖ ≤ ‖l t‖ + ‖a‖ := by
        have : t • w = l t - a := by simp [hl]
        rw [this]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs] at h2
      linarith
    have hnot : l t ∉ tsupport g := fun h => by
      have := hr h; rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_abs_self r]
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    have : fderiv ℝ g (l t) = 0 := by
      by_contra h; exact hnot (support_fderiv_subset (𝕜 := ℝ) h)
    simp [this]
  have := integral_indicator_deriv_eq_zero hIc hIo hd hc hfr hR0 hR
  exact this


/-- Divergence-free boundary form on a convex domain: `∫_Ω ∂ₖ g = 0` when `g` is `C¹`, compactly
supported, and vanishes on `∂Ω` (line-by-line fundamental theorem of calculus). -/
theorem setIntegral_fderiv_single_eq_zero {Ω : Set (Ed 3)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {g : Ed 3 → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hb : ∀ x ∈ frontier Ω, g x = 0) (k : Fin 3) :
    ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single k 1) = 0 := by
  set w : Ed 3 := EuclideanSpace.single k 1
  set F : Ed 3 → ℝ := Ω.indicator (fun x => fderiv ℝ g x w)
  rw [← integral_indicator hΩo.measurableSet]
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Ed 3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hFi : Integrable F := by
    have hc : Continuous fun x => fderiv ℝ g x w :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hc.integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) w)).indicator
      hΩo.measurableSet
  rw [← he.integral_comp' F]
  have hFe : Integrable (fun z => F (e z)) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hFi
  rw [integral_prod_symm _ hFe]
  have hline : ∀ (t : ℝ) (y : Fin 2 → ℝ), e (t, y) = e (0, y) + t • w := by
    intro t y
    ext i
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · simp [e, w, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp [e, w, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have : (fun t => F (e (t, y))) = fun t => F (e (0, y) + t • w) :=
    funext fun t => by rw [hline t y]
  simp only [Pi.zero_apply]
  rw [this]
  exact integral_line_indicator_fderiv_eq_zero hΩo hΩc hg hgc hb _ w

lemma dd_ex_eq (F : Phase 3 → ℝ) (hF : Differentiable ℝ F) (k : Fin 3) (x ξ : Ed 3) :
    dd (ex k) F (x, ξ) = fderiv ℝ (fun x' => F (x', ξ)) x (EuclideanSpace.single k 1) := by
  have h : HasFDerivAt (fun x' : Ed 3 => ((x', ξ) : Phase 3))
      (ContinuousLinearMap.inl ℝ (Ed 3) (Ed 3)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x)
  have := ((hF (x, ξ)).hasFDerivAt.comp x h).fderiv
  change _ = fderiv ℝ (F ∘ fun x' : Ed 3 => ((x', ξ) : Phase 3)) x _
  rw [this]; simp [dd, ex]

lemma dd_eξ_eq (F : Phase 3 → ℝ) (hF : Differentiable ℝ F) (k : Fin 3) (x ξ : Ed 3) :
    dd (eξ k) F (x, ξ) = fderiv ℝ (fun ξ' => F (x, ξ')) ξ (EuclideanSpace.single k 1) := by
  have h : HasFDerivAt (fun ξ' : Ed 3 => ((x, ξ') : Phase 3))
      (ContinuousLinearMap.inr ℝ (Ed 3) (Ed 3)) ξ :=
    (hasFDerivAt_const x ξ).prodMk (hasFDerivAt_id ξ)
  have := ((hF (x, ξ)).hasFDerivAt.comp ξ h).fderiv
  change _ = fderiv ℝ (F ∘ fun ξ' : Ed 3 => ((x, ξ') : Phase 3)) ξ _
  rw [this]; simp [dd, eξ]

lemma restrict_prod_univ (Ω : Set (Ed 3)) :
    (volume : Measure (Phase 3)).restrict (Ω ×ˢ univ) = (volume.restrict Ω).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma integrable_dd {F : Phase 3 → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (e : Phase 3) :
    Integrable (fun p => dd e F p) :=
  ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) e)

lemma integral_fderiv_eq_zero_Ed {g : Ed 3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (v : Ed 3) : ∫ x, fderiv ℝ g x v = 0 := by
  have hcont : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Ed 3 => (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hg.differentiable one_ne_zero) x)
  simpa using h

/-- `ξ`-divergences integrate to zero over `Ω × ℝ³` (whole fibres, any measurable `Ω`). -/
theorem setIntegral_dd_eξ_eq_zero {Ω : Set (Ed 3)} {F : Phase 3 → ℝ} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (k : Fin 3) : ∫ p in Ω ×ˢ univ, dd (eξ k) F p = 0 := by
  rw [restrict_prod_univ]
  have hI : Integrable (fun p => dd (eξ k) F p) ((volume.restrict Ω).prod volume) := by
    rw [← restrict_prod_univ]; exact (integrable_dd hF hc _).restrict
  rw [integral_prod _ hI]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply, dd_eξ_eq F (hF.differentiable one_ne_zero)]
  have hg : ContDiff ℝ 1 (fun ξ' => F (x, ξ')) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hgc : HasCompactSupport (fun ξ' => F (x, ξ')) := by
    have hi : Isometry (fun ξ' : Ed 3 => ((x, ξ') : Phase 3)) := fun a b => by
      simp [Prod.edist_eq]
    exact hc.comp_isClosedEmbedding hi.isClosedEmbedding
  exact integral_fderiv_eq_zero_Ed hg hgc _

/-- `x`-divergences integrate to zero over `Ω × ℝ³` for `Ω` open convex and `F = 0` on `∂Ω × ℝ³`. -/
theorem setIntegral_dd_ex_eq_zero {Ω : Set (Ed 3)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {F : Phase 3 → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, F (x, ξ) = 0) (k : Fin 3) :
    ∫ p in Ω ×ˢ univ, dd (ex k) F p = 0 := by
  rw [restrict_prod_univ]
  have hI : Integrable (fun p => dd (ex k) F p) ((volume.restrict Ω).prod volume) := by
    rw [← restrict_prod_univ]; exact (integrable_dd hF hc _).restrict
  rw [integral_prod_symm _ hI]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.zero_apply, dd_ex_eq F (hF.differentiable one_ne_zero)]
  have hg : ContDiff ℝ 1 (fun x' => F (x', ξ)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hgc : HasCompactSupport (fun x' => F (x', ξ)) := by
    have hi : Isometry (fun x' : Ed 3 => ((x', ξ) : Phase 3)) := fun a b => by
      simp [Prod.edist_eq]
    exact hc.comp_isClosedEmbedding hi.isClosedEmbedding
  exact setIntegral_fderiv_single_eq_zero hΩo hΩc hg hgc (fun x hx => hb x hx ξ) k


lemma vgrad_eq_zero_of_slice {u : Phase 3 → ℝ} (hu : Differentiable ℝ u) {x : Ed 3}
    (hx : ∀ ξ, u (x, ξ) = 0) (ξ : Ed 3) (i : Fin 3) : vgrad u (x, ξ) i = 0 := by
  have h0 : ∀ j, dd (eξ j) u (x, ξ) = 0 := fun j => by
    rw [dd_eξ_eq u hu]
    have : (fun ξ' => u (x, ξ')) = fun _ => 0 := funext hx
    simp [this]
  simp [vgrad, h0]

lemma setIntegral_sum_dd_ex {Ω : Set (Ed 3)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {F : Fin 3 → Phase 3 → ℝ} (hF : ∀ k, ContDiff ℝ 1 (F k)) (hc : ∀ k, HasCompactSupport (F k))
    (hb : ∀ k, ∀ x ∈ frontier Ω, ∀ ξ, F k (x, ξ) = 0) :
    Integrable (fun p => ∑ k, dd (ex k) (F k) p) (volume.restrict (Ω ×ˢ univ)) ∧
      ∫ p in Ω ×ˢ univ, ∑ k, dd (ex k) (F k) p = 0 := by
  have hI : ∀ k, Integrable (fun p => dd (ex k) (F k) p) (volume.restrict (Ω ×ˢ univ)) :=
    fun k => (integrable_dd (hF k) (hc k) _).restrict
  refine ⟨integrable_finsetSum _ fun k _ => hI k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hI k]
  exact Finset.sum_eq_zero fun k _ => setIntegral_dd_ex_eq_zero hΩo hΩc (hF k) (hc k) (hb k) k

lemma setIntegral_sum_dd_eξ (Ω : Set (Ed 3))
    {F : Fin 3 → Phase 3 → ℝ} (hF : ∀ k, ContDiff ℝ 1 (F k)) (hc : ∀ k, HasCompactSupport (F k)) :
    Integrable (fun p => ∑ k, dd (eξ k) (F k) p) (volume.restrict (Ω ×ˢ univ)) ∧
      ∫ p in Ω ×ˢ univ, ∑ k, dd (eξ k) (F k) p = 0 := by
  have hI : ∀ k, Integrable (fun p => dd (eξ k) (F k) p) (volume.restrict (Ω ×ˢ univ)) :=
    fun k => (integrable_dd (hF k) (hc k) _).restrict
  refine ⟨integrable_finsetSum _ fun k _ => hI k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hI k]
  exact Finset.sum_eq_zero fun k _ => setIntegral_dd_eξ_eq_zero (hF k) (hc k) k

/-- **Boundary form of the Pestov identity** on a convex domain (PSU 2015 Remark 2.3, cone
coordinates): for `Ω ⊆ ℝ³` open and convex, `μ, u ∈ C²`, `u` compactly supported and
`u = 0` on `∂Ω × ℝ³` (the cone over `∂SM`),
`∫_{Ω×ℝ³} e^{3μ}(|∇ᵥXu|² − |𝐗∇ᵥu|² + curvForm(∇ᵥu) − 2|ξ|²(Xu)²) = 0`. -/
theorem pestov_integrated_convex {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {Ω : Set (Ed 3)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) :
    ∫ p in Ω ×ˢ univ, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
        ∑ i, covX μ (vgrad u) p i ^ 2 +
        curvForm μ p.1 p.2 (vgrad u p) - 2 * nsq p.2 * geoX μ u p ^ 2) = 0 := by
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have cX := contDiff_geoX hμ hu
  have cV := contDiff_vgrad hu
  have cH := contDiff_hgrad hμ hu
  have c2 := contDiff_dμ_fst hμ
  have c3 := contDiff_mu_fst hμ
  have cE : ∀ c : ℝ, ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (c * μ p.1)) :=
    fun c => ContDiff.exp (contDiff_const.mul c3)
  have cEm : ContDiff ℝ 1 (fun p : Phase 3 => Real.exp (-μ p.1)) := ContDiff.exp c3.neg
  set a : Phase 3 → ℝ := fun p => ∑ i, hgrad μ u p i * vgrad u p i with ha_def
  set Y1 : Phase 3 → Fin 3 → ℝ := fun p i => geoX μ u p * vgrad u p i with hY1
  set Y2 : Phase 3 → Fin 3 → ℝ := fun p i => geoX μ u p * hgrad μ u p i with hY2
  have ca : ContDiff ℝ 1 a := by simp only [ha_def, Fin.sum_univ_three]; fun_prop
  have cP1 : ∀ k, ContDiff ℝ 1 (fun p => projM p.2 (Y1 p) k) := fun k => by
    simp only [hY1, projM, nsq, Fin.sum_univ_three]; fun_prop
  have cP2 : ∀ k, ContDiff ℝ 1 (fun p => projM p.2 (Y2 p) k) := fun k => by
    simp only [hY2, projM, nsq, Fin.sum_univ_three]; fun_prop
  have cD : ContDiff ℝ 1 (fun p : Phase 3 => dotμ μ p.1 p.2) := by
    simp only [dotμ, Fin.sum_univ_three]; fun_prop
  let A1 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) * p.2 k * a p
  let A2 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) *
    (nsq p.2 * dμ μ k p.1 - dotμ μ p.1 p.2 * p.2 k) * a p
  let B1 : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (2 * μ p.1) * projM p.2 (Y1 p) k
  let B2 : Fin 3 → Phase 3 → ℝ := fun k p =>
    Real.exp (2 * μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y1 p) k
  let C : Fin 3 → Phase 3 → ℝ := fun k p => Real.exp (3 * μ p.1) * projM p.2 (Y2 p) k
  have hpt : ∀ p, Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
      ∑ i, covX μ (vgrad u) p i ^ 2 + curvForm μ p.1 p.2 (vgrad u p) -
      2 * nsq p.2 * geoX μ u p ^ 2) =
      ((∑ k, dd (ex k) (A1 k) p + ∑ k, dd (eξ k) (A2 k) p) -
        (∑ k, dd (ex k) (B1 k) p - ∑ k, dd (eξ k) (B2 k) p)) + ∑ k, dd (eξ k) (C k) p := by
    intro p
    rw [pestov_pointwise hμ hu p, mul_add, mul_sub,
      weighted_geoX hμ ((ca.differentiable one_ne_zero) p),
      weighted_divH hμ1 (fun k => ((cEm.mul (cP1 k)).differentiable one_ne_zero) p)
        (fun k => (((cEm.mul cD).mul (cP1 k)).differentiable one_ne_zero) p),
      weighted_divV hμ1 (fun k => ((cP2 k).differentiable one_ne_zero) p)]
  have van := fun p (hp : p ∉ tsupport u) => geoX_vgrad_hgrad_eq_zero (μ := μ) hp
  have vA1 : ∀ k, HasCompactSupport (A1 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [A1, ha_def, (van p hp).2.1, (van p hp).2.2])
  have vA2 : ∀ k, HasCompactSupport (A2 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [A2, ha_def, (van p hp).2.1, (van p hp).2.2])
  have vB1 : ∀ k, HasCompactSupport (B1 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [B1, hY1, projM, (van p hp).1])
  have vB2 : ∀ k, HasCompactSupport (B2 k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [B2, hY1, projM, (van p hp).1])
  have vC : ∀ k, HasCompactSupport (C k) := fun k => hasCompactSupport_of_vanish hc
    (fun p hp => by simp [C, hY2, projM, (van p hp).1])
  have bV := fun x (hx : x ∈ frontier Ω) ξ i => vgrad_eq_zero_of_slice hu1 (hb x hx) ξ i
  have bA1 : ∀ k, ∀ x ∈ frontier Ω, ∀ ξ, A1 k (x, ξ) = 0 := fun k x hx ξ => by
    simp [A1, ha_def, bV x hx ξ]
  have bB1 : ∀ k, ∀ x ∈ frontier Ω, ∀ ξ, B1 k (x, ξ) = 0 := fun k x hx ξ => by
    simp [B1, hY1, projM, bV x hx ξ]
  have IA1 := setIntegral_sum_dd_ex hΩo hΩc (fun k => by simp only [A1]; fun_prop) vA1 bA1
  have IA2 := setIntegral_sum_dd_eξ Ω
    (fun k => by simp only [A2, nsq, dotμ, Fin.sum_univ_three]; fun_prop) vA2
  have IB1 := setIntegral_sum_dd_ex hΩo hΩc (fun k => (cE 2).mul (cP1 k)) vB1 bB1
  have IB2 := setIntegral_sum_dd_eξ Ω (fun k => ((cE 2).mul cD).mul (cP1 k)) vB2
  have IC := setIntegral_sum_dd_eξ Ω (fun k => (cE 3).mul (cP2 k)) vC
  simp only [hpt]
  set S1 := fun p => ∑ k, dd (ex k) (A1 k) p
  set S2 := fun p => ∑ k, dd (eξ k) (A2 k) p
  set S3 := fun p => ∑ k, dd (ex k) (B1 k) p
  set S4 := fun p => ∑ k, dd (eξ k) (B2 k) p
  set S5 := fun p => ∑ k, dd (eξ k) (C k) p
  change ∫ p in Ω ×ˢ univ, S1 p + S2 p - (S3 p - S4 p) + S5 p = 0
  rw [integral_add (f := fun p => S1 p + S2 p - (S3 p - S4 p))
      ((IA1.1.add IA2.1).sub (IB1.1.sub IB2.1)) IC.1,
    integral_sub (f := fun p => S1 p + S2 p) (g := fun p => S3 p - S4 p)
      (IA1.1.add IA2.1) (IB1.1.sub IB2.1),
    integral_add (f := S1) (g := S2) IA1.1 IA2.1, integral_sub (f := S3) (g := S4) IB1.1 IB2.1,
    IA1.2, IA2.2, IB1.2, IB2.2, IC.2]
  norm_num

/-- **`m = 0` injectivity on a convex domain** from the boundary form of the Pestov identity:
if `g = e^{2μ}δ` has `K ≤ 0` (`curvForm ≤ 0` on orthogonal pairs), `Ω` is open and convex, `u ∈ C²`
is compactly supported with `u = 0` on `∂Ω × ℝ³`, and `X u` is constant along the vertical fibres
over `Ω` (`∇ᵥ X u = 0` on `Ω × ℝ³`), then `X u = 0` on `Ω × ℝ³`. -/
theorem geoX_eq_zero_of_pestov_convex {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {Ω : Set (Ed 3)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0)
    (hf : ∀ q : Phase 3, q.1 ∈ Ω → ∀ i, vgrad (geoX μ u) q i = 0) :
    ∀ q : Phase 3, q.1 ∈ Ω → geoX μ u q = 0 := by
  have hU : IsOpen (Ω ×ˢ (univ : Set (Ed 3))) := hΩo.prod isOpen_univ
  have hI := pestov_integrated_convex hμ hΩo hΩc hu hc hb
  set G : Phase 3 → ℝ := fun p => Real.exp (3 * μ p.1) * (∑ i, covX μ (vgrad u) p i ^ 2 -
    curvForm μ p.1 p.2 (vgrad u p) + 2 * nsq p.2 * geoX μ u p ^ 2) with hG
  have hIG : ∫ p in Ω ×ˢ univ, G p = 0 := by
    have hEq : EqOn (fun p : Phase 3 => Real.exp (3 * μ p.1) * (∑ i, vgrad (geoX μ u) p i ^ 2 -
        ∑ i, covX μ (vgrad u) p i ^ 2 + curvForm μ p.1 p.2 (vgrad u p) -
        2 * nsq p.2 * geoX μ u p ^ 2)) (fun p => -G p) (Ω ×ˢ univ) := by
      intro p hp
      simp only [hG, hf p hp.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      ring
    rw [setIntegral_congr_fun hU.measurableSet hEq, integral_neg] at hI
    linarith
  have hGnn : ∀ p, 0 ≤ G p := fun p => by
    have hk := hK p.1 p.2 (vgrad u p) (sum_xi_vgrad u p)
    have hn : 0 ≤ nsq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : 0 ≤ ∑ i, covX μ (vgrad u) p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith [sq_nonneg (geoX μ u p)])
  have hGc : Continuous G := by
    have h3 : Continuous (fun p : Phase 3 => μ p.1) := (contDiff_mu_fst hμ).continuous
    have h2 : ∀ j, Continuous (fun p : Phase 3 => dμ μ j p.1) :=
      fun j => (contDiff_dμ_fst hμ j).continuous
    have hd2 : ∀ i j, Continuous (fun p : Phase 3 => d2μ μ i j p.1) := fun i j =>
      ((((hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).comp continuous_fst
    have h4 : ∀ i, Continuous (fun p : Phase 3 => p.2 i) :=
      fun i => (contDiff_snd_apply' i (n := 0)).continuous
    have hV : ∀ i, Continuous (fun p => vgrad u p i) := fun i => (contDiff_vgrad hu i).continuous
    have hXV : ∀ i, Continuous (geoX μ (fun p => vgrad u p i)) :=
      fun i => continuous_geoX_of_C1 hμ (contDiff_vgrad hu i)
    have hX : Continuous (geoX μ u) := (contDiff_geoX hμ hu).continuous
    have hE : ∀ c : ℝ, Continuous (fun p : Phase 3 => Real.exp (c * μ p.1)) :=
      fun c => Real.continuous_exp.comp (continuous_const.mul h3)
    have hEm : Continuous (fun p : Phase 3 => Real.exp (-μ p.1)) :=
      Real.continuous_exp.comp h3.neg
    have hEm2 : Continuous (fun p : Phase 3 => (Real.exp (-μ p.1)) ^ 2) := hEm.pow 2
    simp only [hG, covX, curvForm, nsq, dotμ, Fin.sum_univ_three]
    exact (hE 3).mul (by fun_prop)
  have hGs : HasCompactSupport G := by
    refine hasCompactSupport_of_vanish hc (fun p hp => ?_)
    obtain ⟨h1, h2, _⟩ := geoX_vgrad_hgrad_eq_zero (μ := μ) hp
    have hts : ∀ i, p ∉ tsupport (fun q => vgrad u q i) := fun i h => by
      have hsub : Function.support (fun q => vgrad u q i) ⊆ tsupport u := fun q hq =>
        by_contra fun hq' => (Function.mem_support.mp hq)
          ((geoX_vgrad_hgrad_eq_zero (μ := μ) hq').2.1 i)
      exact hp (closure_minimal hsub (isClosed_tsupport u) h)
    have h3 : ∀ i, geoX μ (fun q => vgrad u q i) p = 0 := fun i => by
      simp [geoX, sprayZ, dd_eq_zero_of_notMem_tsupport (hts i)]
    simp [hG, covX, curvForm, nsq, h1, h2, h3]
  have hGi : IntegrableOn G (Ω ×ˢ univ) := (hGc.integrable_of_hasCompactSupport hGs).integrableOn
  have hae : G =ᵐ[volume.restrict (Ω ×ˢ univ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hGnn) hGi).1 hIG
  have hG0 : EqOn G 0 (Ω ×ˢ univ) :=
    Measure.eqOn_open_of_ae_eq hae hU hGc.continuousOn continuousOn_const
  intro q hqΩ
  have hq : G q = 0 := hG0 ⟨hqΩ, mem_univ _⟩
  have hk := hK q.1 q.2 (vgrad u q) (sum_xi_vgrad u q)
  have hn : 0 ≤ nsq q.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc2 : 0 ≤ ∑ i, covX μ (vgrad u) q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz : nsq q.2 * geoX μ u q ^ 2 = 0 := by
    have h3 := (mul_eq_zero.mp hq).resolve_left (Real.exp_pos _).ne'
    nlinarith [mul_nonneg hn (sq_nonneg (geoX μ u q))]
  rcases mul_eq_zero.mp hz with h | h
  · have h0 : ∀ i, q.2 i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (q.2 i))).mp h i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [geoX, sprayZ, dotμ, h, h0]
  · exact pow_eq_zero_iff two_ne_zero |>.mp h

end PestovBoundary

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
