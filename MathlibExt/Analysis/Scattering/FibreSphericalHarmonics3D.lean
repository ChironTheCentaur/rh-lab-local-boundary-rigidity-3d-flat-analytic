/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyModes3D
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Fibre spherical harmonics on `ℝ³` (AH84 rung 5, piece H0)

The projection family `fibreProj` for the conditional degree-2 step
`degree_le_one_of_geoX_degree_two` (`CurvedTensorTomographyModes3D`).

* `harmonicPoly k`: real polynomials in three variables, homogeneous of degree `k`, with
  `Σᵢ ∂ᵢ∂ᵢ P = 0`.
* `sphMeas = (volume : Measure (Ed 3)).toSphere`, the surface measure on `S²` (finite, positive on
  open sets).
* `harmL2 k`: the image of `harmonicPoly k` in `L²(S², sphMeas)` under restriction; restriction is
  injective on homogeneous polynomials (`polyL2_eq_zero_iff`), so `harmEquiv k` identifies the two.
* `sphProjPoly k h`: the `L²(sphMeas)` orthogonal projection of `h|S²` onto `harmL2 k`, as a
  polynomial in `harmonicPoly k`; `sphProj k h` is its evaluation. For `h` not in `L²` the input is
  taken to be `0`.
* `fibreProj k g (x, ξ)`: `sphProj k` applied on the sphere of radius `‖ξ‖` of the fibre over `x`,
  evaluated at `ξ / ‖ξ‖`; at `ξ = 0` it is `g (x, 0)` for `k = 0` and `0` otherwise.

Main API: membership and evaluation (`sphProjPoly_mem`, `polyL2_sphProjPoly`), linearity
(`sphProjPoly_add`, `sphProjPoly_smul`, `fibreProj_add`, `fibreProj_smul`), the
orthogonality characterization (`integral_sub_sphProj_mul_eq_zero`), idempotence on harmonics
(`sphProjPoly_of_mem`), and the orthonormal-basis formula
`sphProjPoly k h = Σ_b (∫ h·Y_b dσ) Y_b` (`sphProjPoly_eq_sum`, `harmBasis_orthonormal`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Module

/-! ### Polynomials, the Laplacian and harmonic polynomials -/

/-- The Euclidean Laplacian `Σᵢ ∂ᵢ∂ᵢ` on real polynomials in three variables. -/
def polyLap : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

lemma polyLap_apply (P : MvPolynomial (Fin 3) ℝ) :
    polyLap P = ∑ i : Fin 3, pderiv i (pderiv i P) := by
  simp [polyLap]

/-- Harmonic polynomials of degree `k`: homogeneous of degree `k` with vanishing Laplacian. -/
def harmonicPoly (k : ℕ) : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  homogeneousSubmodule (Fin 3) ℝ k ⊓ LinearMap.ker polyLap

lemma mem_harmonicPoly {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} :
    P ∈ harmonicPoly k ↔ P.IsHomogeneous k ∧ ∑ i : Fin 3, pderiv i (pderiv i P) = 0 := by
  simp [harmonicPoly, mem_homogeneousSubmodule, polyLap_apply]

instance (k : ℕ) : FiniteDimensional ℝ (homogeneousSubmodule (Fin 3) ℝ k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) ℝ k)

instance (k : ℕ) : FiniteDimensional ℝ (harmonicPoly k) :=
  Submodule.finiteDimensional_of_le (inf_le_left : harmonicPoly k ≤ _)

/-- Evaluation of a polynomial at a point of `Ed 3`. -/
def evalE (P : MvPolynomial (Fin 3) ℝ) (ξ : Ed 3) : ℝ := eval (fun i => ξ i) P

lemma continuous_evalE (P : MvPolynomial (Fin 3) ℝ) : Continuous (evalE P) := by
  unfold evalE
  exact (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

lemma evalE_add (P Q : MvPolynomial (Fin 3) ℝ) (ξ : Ed 3) :
    evalE (P + Q) ξ = evalE P ξ + evalE Q ξ := by simp [evalE]

lemma evalE_smul (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) (ξ : Ed 3) :
    evalE (c • P) ξ = c * evalE P ξ := by simp [evalE, smul_eval]

/-- Homogeneity: `P (c ξ) = c^k P ξ`. -/
lemma evalE_smul_arg {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous k) (c : ℝ)
    (ξ : Ed 3) : evalE P (c • ξ) = c ^ k * evalE P ξ := by
  have : (fun i => (c • ξ) i) = c • (fun i => ξ i) := by funext i; simp
  simp only [evalE, this]
  exact hP.eval_smul c _

/-! ### The surface measure and restriction to `L²(S²)` -/

/-- Surface measure on the unit sphere of `Ed 3`. -/
def sphMeas : Measure (sphere (0 : Ed 3) 1) := (volume : Measure (Ed 3)).toSphere

instance : IsFiniteMeasure sphMeas := by unfold sphMeas; infer_instance

instance : sphMeas.IsOpenPosMeasure := by unfold sphMeas; infer_instance

/-- Restriction of a polynomial to the unit sphere, as a continuous function. -/
def restrictC : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] C(sphere (0 : Ed 3) 1, ℝ) where
  toFun P := ⟨fun s => evalE P s, (continuous_evalE P).comp continuous_subtype_val⟩
  map_add' P Q := by ext s; simp [evalE_add]
  map_smul' c P := by ext s; simp [evalE_smul]

@[simp] lemma restrictC_apply (P : MvPolynomial (Fin 3) ℝ) (s : sphere (0 : Ed 3) 1) :
    restrictC P s = evalE P s := rfl

/-- Restriction of a polynomial to the unit sphere, as an element of `L²(sphMeas)`. -/
def polyL2 : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] Lp ℝ 2 sphMeas :=
  (ContinuousMap.toLp 2 sphMeas ℝ).toLinearMap ∘ₗ restrictC

lemma polyL2_apply (P : MvPolynomial (Fin 3) ℝ) :
    polyL2 P = ContinuousMap.toLp 2 sphMeas ℝ (restrictC P) := rfl

lemma coeFn_polyL2 (P : MvPolynomial (Fin 3) ℝ) :
    polyL2 P =ᵐ[sphMeas] fun s => evalE P s :=
  ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (μ := sphMeas) (𝕜 := ℝ) (restrictC P)

/-- A homogeneous polynomial vanishing on the unit sphere vanishes. -/
lemma eq_zero_of_forall_sphere {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous k)
    (h0 : ∀ s : sphere (0 : Ed 3) 1, evalE P s = 0) : P = 0 := by
  -- a point of the sphere
  set e : Ed 3 := EuclideanSpace.single 0 1
  have he : e ∈ sphere (0 : Ed 3) 1 := by simp [e]
  have hall : ∀ x : Ed 3, evalE P x = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have := evalE_smul_arg hP 0 e
      rw [zero_smul] at this
      rw [this, h0 ⟨e, he⟩, mul_zero]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hs : ‖x‖⁻¹ • x ∈ sphere (0 : Ed 3) 1 := by
        simp [norm_smul, hn.ne']
      have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [hx', evalE_smul_arg hP, h0 ⟨_, hs⟩, mul_zero]
  refine MvPolynomial.funext fun y => ?_
  simpa [evalE] using hall (WithLp.toLp 2 y)

lemma polyL2_eq_zero_iff {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous k) :
    polyL2 P = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hc : restrictC P = 0 := by
    apply ContinuousMap.toLp_injective (E := ℝ) (p := 2) sphMeas (𝕜 := ℝ)
    rw [map_zero]; exact h
  exact eq_zero_of_forall_sphere hP fun s => by simpa using DFunLike.congr_fun hc s

/-- Degree-`k` spherical harmonics as a subspace of `L²(S²)`. -/
def harmL2 (k : ℕ) : Submodule ℝ (Lp ℝ 2 sphMeas) :=
  LinearMap.range (polyL2.domRestrict (harmonicPoly k))

instance (k : ℕ) : FiniteDimensional ℝ (harmL2 k) := by
  unfold harmL2; infer_instance

instance (k : ℕ) : (harmL2 k).HasOrthogonalProjection := inferInstance

lemma polyL2_mem_harmL2 {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P ∈ harmonicPoly k) :
    polyL2 P ∈ harmL2 k := ⟨⟨P, hP⟩, rfl⟩

lemma polyL2_domRestrict_injective (k : ℕ) :
    Function.Injective (polyL2.domRestrict (harmonicPoly k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  have hh : (P : MvPolynomial (Fin 3) ℝ).IsHomogeneous k :=
    (mem_harmonicPoly.mp P.2).1
  exact Subtype.ext ((polyL2_eq_zero_iff hh).mp hP)

/-- `harmonicPoly k ≃ harmL2 k` by restriction to the sphere. -/
def harmEquiv (k : ℕ) : harmonicPoly k ≃ₗ[ℝ] harmL2 k :=
  LinearEquiv.ofInjective _ (polyL2_domRestrict_injective k)

@[simp] lemma coe_harmEquiv_apply (k : ℕ) (P : harmonicPoly k) :
    ((harmEquiv k P : harmL2 k) : Lp ℝ 2 sphMeas) = polyL2 P := rfl

lemma polyL2_harmEquiv_symm (k : ℕ) (f : harmL2 k) :
    polyL2 ((harmEquiv k).symm f : MvPolynomial (Fin 3) ℝ) = f := by
  have := congrArg Subtype.val ((harmEquiv k).apply_symm_apply f)
  rw [coe_harmEquiv_apply] at this
  exact this

/-! ### The sphere projection -/

open scoped Classical in
/-- The restriction `h|S²` as an element of `L²(sphMeas)` (`0` if it is not in `L²`). -/
def toL2 (h : Ed 3 → ℝ) : Lp ℝ 2 sphMeas :=
  if hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas then hm.toLp _ else 0

lemma toL2_of_memLp {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    toL2 h = hm.toLp _ := by
  simp [toL2, hm]

/-- A function continuous on the sphere restricts to an element of `L²(sphMeas)`. -/
lemma memLp_of_continuousOn {h : Ed 3 → ℝ} (hc : ContinuousOn h (sphere (0 : Ed 3) 1)) :
    MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas := by
  have hc' : Continuous (fun s : sphere (0 : Ed 3) 1 => h s) :=
    hc.comp_continuous continuous_subtype_val Subtype.prop
  have : CompactSpace (sphere (0 : Ed 3) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ContinuousMap.memLp (μ := sphMeas) (p := 2) ℝ ⟨_, hc'⟩

lemma toL2_add {h h' : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (hm' : MemLp (fun s : sphere (0 : Ed 3) 1 => h' s) 2 sphMeas) :
    toL2 (h + h') = toL2 h + toL2 h' := by
  rw [toL2_of_memLp hm, toL2_of_memLp hm', toL2_of_memLp (hm.add hm')]
  exact MemLp.toLp_add hm hm'

lemma toL2_smul (c : ℝ) (h : Ed 3 → ℝ) : toL2 (c • h) = c • toL2 h := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℝ) • h = 0 := zero_smul _ _
    rw [h0, zero_smul]
    simp [toL2]
  by_cases hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas
  · rw [toL2_of_memLp hm, toL2_of_memLp (hm.const_smul c)]
    exact MemLp.toLp_const_smul c hm
  · have hm' : ¬ MemLp (fun s : sphere (0 : Ed 3) 1 => (c • h) s) 2 sphMeas := by
      intro h'
      apply hm
      have he : (fun s : sphere (0 : Ed 3) 1 => h s) =
          c⁻¹ • (fun s : sphere (0 : Ed 3) 1 => (c • h) s) := by
        funext s; simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [he]; exact h'.const_smul c⁻¹
    simp only [toL2, hm, hm', ↓reduceDIte, smul_zero]

lemma coeFn_toL2 {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    toL2 h =ᵐ[sphMeas] fun s => h s := by
  rw [toL2_of_memLp hm]; exact hm.coeFn_toLp

/-- **Sphere projection (polynomial form).** The `L²(sphMeas)` orthogonal projection of `h|S²`
onto degree-`k` spherical harmonics, as a polynomial in `harmonicPoly k`. -/
def sphProjPoly (k : ℕ) (h : Ed 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ((harmEquiv k).symm ((harmL2 k).orthogonalProjectionOnto (toL2 h)) : harmonicPoly k)

/-- **Sphere projection.** The degree-`k` spherical-harmonic component of `h|S²`, extended to
`Ed 3` as a homogeneous harmonic polynomial of degree `k`. -/
def sphProj (k : ℕ) (h : Ed 3 → ℝ) : Ed 3 → ℝ := evalE (sphProjPoly k h)

lemma sphProjPoly_mem (k : ℕ) (h : Ed 3 → ℝ) : sphProjPoly k h ∈ harmonicPoly k :=
  ((harmEquiv k).symm _).2

lemma sphProjPoly_isHomogeneous (k : ℕ) (h : Ed 3 → ℝ) : (sphProjPoly k h).IsHomogeneous k :=
  (mem_harmonicPoly.mp (sphProjPoly_mem k h)).1

lemma polyL2_sphProjPoly (k : ℕ) (h : Ed 3 → ℝ) :
    polyL2 (sphProjPoly k h) = (harmL2 k).starProjection (toL2 h) := by
  rw [sphProjPoly, polyL2_harmEquiv_symm]; rfl

lemma sphProjPoly_add (k : ℕ) {h h' : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (hm' : MemLp (fun s : sphere (0 : Ed 3) 1 => h' s) 2 sphMeas) :
    sphProjPoly k (h + h') = sphProjPoly k h + sphProjPoly k h' := by
  simp only [sphProjPoly, toL2_add hm hm', map_add, Submodule.coe_add]

lemma sphProjPoly_smul (k : ℕ) (c : ℝ) (h : Ed 3 → ℝ) :
    sphProjPoly k (c • h) = c • sphProjPoly k h := by
  simp only [sphProjPoly, toL2_smul, map_smul, Submodule.coe_smul]

lemma sphProj_add (k : ℕ) {h h' : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (hm' : MemLp (fun s : sphere (0 : Ed 3) 1 => h' s) 2 sphMeas) (η : Ed 3) :
    sphProj k (h + h') η = sphProj k h η + sphProj k h' η := by
  simp [sphProj, sphProjPoly_add k hm hm', evalE_add]

lemma sphProj_smul (k : ℕ) (c : ℝ) (h : Ed 3 → ℝ) (η : Ed 3) :
    sphProj k (c • h) η = c * sphProj k h η := by
  simp [sphProj, sphProjPoly_smul, evalE_smul]

/-- Homogeneity of the extension: `sphProj k h (c η) = c^k sphProj k h η`. -/
lemma sphProj_smul_arg (k : ℕ) (h : Ed 3 → ℝ) (c : ℝ) (η : Ed 3) :
    sphProj k h (c • η) = c ^ k * sphProj k h η :=
  evalE_smul_arg (sphProjPoly_isHomogeneous k h) c η

/-- The projection only sees `h` on the sphere. -/
lemma sphProjPoly_congr (k : ℕ) {h h' : Ed 3 → ℝ}
    (hh : ∀ s ∈ sphere (0 : Ed 3) 1, h s = h' s) : sphProjPoly k h = sphProjPoly k h' := by
  have : (fun s : sphere (0 : Ed 3) 1 => h s) = fun s : sphere (0 : Ed 3) 1 => h' s :=
    funext fun s => hh s s.2
  have h2 : toL2 h = toL2 h' := by unfold toL2; rw [this]
  simp only [sphProjPoly, h2]

/-- A degree-`k` harmonic is its own degree-`k` projection. -/
lemma sphProjPoly_of_mem {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P ∈ harmonicPoly k) :
    sphProjPoly k (evalE P) = P := by
  have hm : MemLp (fun s : sphere (0 : Ed 3) 1 => evalE P s) 2 sphMeas :=
    memLp_of_continuousOn (continuous_evalE P).continuousOn
  have hL : toL2 (evalE P) = polyL2 P := by
    rw [toL2_of_memLp hm]
    exact (Lp.ext_iff.mpr (hm.coeFn_toLp.trans (coeFn_polyL2 P).symm))
  have hmem : polyL2 P ∈ harmL2 k := polyL2_mem_harmL2 hP
  have h1 : (harmL2 k).orthogonalProjectionOnto (toL2 (evalE P)) = ⟨polyL2 P, hmem⟩ := by
    rw [hL]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩
  have h2 : (⟨polyL2 P, hmem⟩ : harmL2 k) = harmEquiv k ⟨P, hP⟩ := rfl
  simp only [sphProjPoly, h1, h2, LinearEquiv.symm_apply_apply]

/-- **Orthogonality characterization.** For `h` in `L²(S²)` and every degree-`k` harmonic `Q`,
`∫_{S²} (h - sphProj k h) Q dσ = 0`. -/
lemma integral_sub_sphProj_mul_eq_zero {k : ℕ} {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q ∈ harmonicPoly k) :
    ∫ s, (h s - sphProj k h s) * evalE Q s ∂sphMeas = 0 := by
  have h0 := Submodule.starProjection_inner_eq_zero (K := harmL2 k) (toL2 h) (polyL2 Q)
    (polyL2_mem_harmL2 hQ)
  rw [← polyL2_sphProjPoly, MeasureTheory.L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hm, coeFn_polyL2 (sphProjPoly k h), coeFn_polyL2 Q,
    Lp.coeFn_sub (toL2 h) (polyL2 (sphProjPoly k h))] with s h1 h2 h3 h4
  simp only [h4, Pi.sub_apply, h1, h2, h3, sphProj, RCLike.inner_apply, conj_trivial]
  ring

/-! ### Orthonormal bases -/

/-- An orthonormal basis of `harmL2 k`. -/
def harmONB (k : ℕ) : OrthonormalBasis (Fin (finrank ℝ (harmL2 k))) ℝ (harmL2 k) :=
  stdOrthonormalBasis ℝ (harmL2 k)

/-- The polynomials of the orthonormal basis: `Y_b ∈ harmonicPoly k`. -/
def harmBasis (k : ℕ) (b : Fin (finrank ℝ (harmL2 k))) : MvPolynomial (Fin 3) ℝ :=
  ((harmEquiv k).symm (harmONB k b) : harmonicPoly k)

lemma harmBasis_mem (k : ℕ) (b : Fin (finrank ℝ (harmL2 k))) : harmBasis k b ∈ harmonicPoly k :=
  ((harmEquiv k).symm _).2

lemma polyL2_harmBasis (k : ℕ) (b : Fin (finrank ℝ (harmL2 k))) :
    polyL2 (harmBasis k b) = (harmONB k b : Lp ℝ 2 sphMeas) :=
  polyL2_harmEquiv_symm k _

lemma inner_polyL2 (P Q : MvPolynomial (Fin 3) ℝ) :
    inner ℝ (polyL2 P) (polyL2 Q) = ∫ s, evalE P s * evalE Q s ∂sphMeas := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyL2 P, coeFn_polyL2 Q] with s h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]; ring

/-- **Orthonormality.** `∫_{S²} Y_a Y_b dσ = δ_ab`. -/
lemma harmBasis_orthonormal (k : ℕ) (a b : Fin (finrank ℝ (harmL2 k))) :
    ∫ s, evalE (harmBasis k a) s * evalE (harmBasis k b) s ∂sphMeas = if a = b then 1 else 0 := by
  rw [← inner_polyL2, polyL2_harmBasis, polyL2_harmBasis]
  exact orthonormal_iff_ite.mp (harmONB k).orthonormal a b

/-- **Basis formula.** For `h` in `L²(S²)`, `sphProjPoly k h = Σ_b (∫_{S²} h Y_b dσ) Y_b`. -/
lemma sphProjPoly_eq_sum (k : ℕ) {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    sphProjPoly k h =
      ∑ b, (∫ s, h s * evalE (harmBasis k b) s ∂sphMeas) • harmBasis k b := by
  have hs : (∑ b, (∫ s, h s * evalE (harmBasis k b) s ∂sphMeas) • harmBasis k b).IsHomogeneous k :=
    IsHomogeneous.sum _ _ _ fun b _ => by
      rw [smul_eq_C_mul]; exact (mem_harmonicPoly.mp (harmBasis_mem k b)).1.C_mul _
  have hh := (sphProjPoly_isHomogeneous k h).sub hs
  rw [← sub_eq_zero, ← polyL2_eq_zero_iff hh, map_sub, sub_eq_zero, polyL2_sphProjPoly,
    Submodule.starProjection_apply, (harmONB k).orthogonalProjectionOnto_apply_eq_sum, map_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_smul, polyL2_harmBasis]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have h2 := coeFn_polyL2 (harmBasis k b)
  rw [polyL2_harmBasis] at h2
  filter_upwards [coeFn_toL2 hm, h2] with s h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]

/-! ### The fibre projection -/

/-- **Fibre projection onto degree-`k` spherical harmonics.** On the fibre over `x` and the
sphere `|ξ| = r > 0`, the degree-`k` spherical-harmonic component of `η ↦ g (x, r η)` evaluated at
`ξ / r`; at `ξ = 0` it is `g (x, 0)` for `k = 0` and `0` otherwise. -/
def fibreProj (k : ℕ) (g : Phase 3 → ℝ) : Phase 3 → ℝ := fun p =>
  if p.2 = 0 then (if k = 0 then g (p.1, 0) else 0)
  else sphProj k (fun η => g (p.1, ‖p.2‖ • η)) (‖p.2‖⁻¹ • p.2)

lemma fibreProj_of_ne {k : ℕ} {g : Phase 3 → ℝ} {p : Phase 3} (hp : p.2 ≠ 0) :
    fibreProj k g p = sphProj k (fun η => g (p.1, ‖p.2‖ • η)) (‖p.2‖⁻¹ • p.2) := by
  simp [fibreProj, hp]

/-- On the fibre sphere of radius `r = ‖ξ‖ > 0`, `fibreProj k g` is `r^{-k}` times the
degree-`k` harmonic polynomial `sphProjPoly k (η ↦ g (x, r η))` evaluated at `ξ`. -/
lemma fibreProj_eq_evalE {k : ℕ} {g : Phase 3 → ℝ} {p : Phase 3} (hp : p.2 ≠ 0) :
    fibreProj k g p =
      (‖p.2‖⁻¹) ^ k * evalE (sphProjPoly k (fun η => g (p.1, ‖p.2‖ • η))) p.2 := by
  rw [fibreProj_of_ne hp, sphProj, evalE_smul_arg (sphProjPoly_isHomogeneous _ _)]

/-- Continuity of `g` on each fibre sphere gives the `L²` hypothesis of the linearity lemmas. -/
lemma memLp_fibre {g : Phase 3 → ℝ} (hg : Continuous g) (x : Ed 3) (r : ℝ) :
    MemLp (fun s : sphere (0 : Ed 3) 1 => (fun η => g (x, r • η)) s) 2 sphMeas :=
  memLp_of_continuousOn (by fun_prop : Continuous fun η : Ed 3 => g (x, r • η)).continuousOn

/-- **Linearity of `fibreProj k`** (additivity on continuous functions). -/
lemma fibreProj_add (k : ℕ) {g g' : Phase 3 → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (p : Phase 3) : fibreProj k (g + g') p = fibreProj k g p + fibreProj k g' p := by
  by_cases hp : p.2 = 0
  · by_cases hk : k = 0 <;> simp [fibreProj, hp, hk]
  · simp only [fibreProj_of_ne hp]
    exact sphProj_add k (memLp_fibre hg _ _) (memLp_fibre hg' _ _) _

/-- **Linearity of `fibreProj k`** (homogeneity; no hypothesis). -/
lemma fibreProj_smul (k : ℕ) (c : ℝ) (g : Phase 3 → ℝ) (p : Phase 3) :
    fibreProj k (c • g) p = c * fibreProj k g p := by
  by_cases hp : p.2 = 0
  · by_cases hk : k = 0 <;> simp [fibreProj, hp, hk]
  · simp only [fibreProj_of_ne hp]
    exact sphProj_smul k c _ _

/-- `fibreProj k` as a linear map on continuous functions. -/
def fibreProjL (k : ℕ) : C(Phase 3, ℝ) →ₗ[ℝ] (Phase 3 → ℝ) where
  toFun g := fibreProj k g
  map_add' g g' := funext fun p => by
    simpa using fibreProj_add k g.continuous g'.continuous p
  map_smul' c g := funext fun p => by
    simpa using fibreProj_smul k c g p

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
