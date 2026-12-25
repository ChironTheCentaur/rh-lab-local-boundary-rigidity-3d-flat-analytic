/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D
public import MathlibExt.Analysis.Scattering.CurvedPestovModeInjective3D

/-!
# Rung 6 of curved 3D 2-tensor tomography (AH84): fibre degree `≤ 1` ⇒ `f = dˢW`

The last step of the Pestov–Sharafutdinov argument for the conformal metric `e^{2μ}δ` on `ℝ³`.
If the transport solution `u` of `X u = −f` has fibre degree `≤ 1` over `Ω` (rung 5), then on each
sphere `|ξ| = s` over `Ω` it is affine in `ξ`, `u = c(x) + Σ w_k(x) ξ_k`, and the coefficients are
read off explicitly at `±s e_k`:
`w_k(x) = (u(x, s e_k) − u(x, −s e_k)) / (2s)` (`oddCoeff`). So `w` is as regular as `u`, and
`w = 0` on `∂Ω` because `u = 0` on `∂Ω × ℝ³`; no extension or boundary argument is needed.

Plugging the affine form into the cone generator `X = e^{-μ}(ξ·∂ₓ + V·∂_ξ)`, with
`V = |ξ|²∇μ − ⟨ξ,∇μ⟩ξ` tangent to the sphere, and keeping the even part in `ξ` gives the quadratic
form identity `ξᵀ(∂w + ⟨∇μ,w⟩δ − ∇μ ⊗ w)ξ = −φ(s²) e^{-μ} f(ξ, ξ)` on the sphere. Polarisation
on the sphere and the substitution `W = −e^{μ} w / φ(s²)` (`gaugeCovector`) turn it into
`f_ij = ½(∂ᵢWⱼ + ∂ⱼWᵢ) − Γᵏᵢⱼ Wₖ` with the Christoffel symbols of `e^{2μ}δ`,
`Γᵏᵢⱼ = δᵏᵢ ∂ⱼμ + δᵏⱼ ∂ᵢμ − δᵢⱼ ∂ₖμ` (`conformalChristoffel`, `symDeriv`).

## Main results
* `symm_eq_symDeriv_of_fibreDegreeLE_one`: pointwise, `(f_ij + f_ji)/2 = (dˢW)_ij` on `Ω`.
* `exists_eq_symDeriv_of_fibreDegreeLE_one`: a `Cⁿ` potential `W`, `W = 0` on `∂Ω`, `f = dˢW`.
* `exists_eq_symDeriv_of_xray_tensor_fibreProj`: the assembled theorem (rungs 4, 4b, 5, E2, W, 6):
  vanishing ray transform ⇒ `f = dˢW` with `W = 0` on `∂Ω`.
* `exists_eq_symDeriv_of_xray_tensor_tilt_fibreProj`: the same on the curved `K ≤ 0` witness
  `e^{2εx₀}δ`, `Ω = ball 0 ρ`.

## Remaining hypotheses
* Geometric: convex foliation, `NonTrappingOn`, `K ≤ 0`, `Ω` convex (all proved for the witness).
  `ModeInjective` is discharged by `modeInjective_fibreProj` (piece E2).
* The energy cut-off must satisfy `φ(s²) ≠ 0` for some `s > 0` (otherwise the datum is `0`).
-/
set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D (tensorDatum
  tensorDatum_sphereLift degree_le_one_of_xray_tensor_fibreProj
  degree_le_one_of_xray_tensor_tilt_fibreProj)
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (NonTrappingOn XRayVanishes
  transportSolution)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation tilt contDiff_tilt
  nonTrappingOn_tilt)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (geoX sprayZ sphereLift nsq
  dotμ dμ dd ex eξ FibreDegreeLE PestovAdmissible ModeInjective fibreProj curvForm
  modeInjective_fibreProj)

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- A polynomial of total degree `≤ 1` in three variables is affine. -/
lemma eval_of_totalDegree_le_one {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree ≤ 1)
    (ξ : Fin 3 → ℝ) :
    MvPolynomial.eval ξ P = P.coeff 0 + ∑ i, P.coeff (Finsupp.single i 1) * ξ i := by
  have hc : ∀ a, P.coeff a = ∑ d ∈ P.support, if d = a then P.coeff d else 0 := by
    intro a
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp h)
  have hmono : ∀ d ∈ P.support, ∏ i, ξ i ^ d i =
      (if d = 0 then 1 else 0) + ∑ i, (if d = Finsupp.single i 1 then 1 else 0) * ξ i := by
    intro d hd
    have h1 := (MvPolynomial.le_totalDegree hd).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
    have e : ∀ i, d i ≤ 1 := by intro i; fin_cases i <;> simp <;> omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (e 0) with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (e 1) with h1' | h1' <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (e 2) with h2 | h2 <;>
    first
    | (exfalso; simp only [h0, h1', h2] at h1; omega)
    | (have hd' : d = 0 := by ext i; fin_cases i <;> simp [h0, h1', h2]
       subst hd'; simp [Fin.sum_univ_three, Finsupp.ext_iff, Fin.forall_fin_succ])
    | (have hd' : d = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1', h2]
       subst hd'
       simp [Fin.sum_univ_three, Finsupp.ext_iff, Fin.forall_fin_succ, Fin.prod_univ_three])
    | (have hd' : d = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1', h2]
       subst hd'
       simp [Fin.sum_univ_three, Finsupp.ext_iff, Fin.forall_fin_succ, Fin.prod_univ_three])
    | (have hd' : d = Finsupp.single 2 1 := by ext i; fin_cases i <;> simp [h0, h1', h2]
       subst hd'
       simp [Fin.sum_univ_three, Finsupp.ext_iff, Fin.forall_fin_succ, Fin.prod_univ_three])
  rw [MvPolynomial.eval_eq', hc 0]
  simp_rw [hc (Finsupp.single _ 1)]
  rw [Finset.sum_congr rfl (fun d hd => by rw [hmono d hd])]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

lemma nsq_eq_norm_sq (ξ : E3) : nsq ξ = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (by positivity)]; simp [nsq]

lemma nsq_neg (ξ : E3) : nsq (-ξ) = nsq ξ := by simp [nsq]

/-- A `C¹` function vanishing on the sphere `nsq = r` has zero derivative along every tangent
vector of that sphere. -/
lemma fderiv_eq_zero_of_sphere {g : E3 → ℝ} {ξ V : E3} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableAt ℝ g ξ) (h0 : ∀ η, nsq η = r → g η = 0) (hξ : nsq ξ = r)
    (hV : ∑ i, ξ i * V i = 0) : fderiv ℝ g ξ V = 0 := by
  by_cases hV0 : nsq V = 0
  · have : V = 0 := by
      rw [nsq_eq_norm_sq] at hV0; exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hV0)
    simp [this]
  have hVp : 0 < nsq V := lt_of_le_of_ne (by unfold nsq; positivity) (Ne.symm hV0)
  set l := √(r / nsq V) with hl
  have hlp : 0 < l := sqrt_pos.mpr (div_pos hr hVp)
  have hl2 : l ^ 2 * nsq V = r := by
    rw [hl, sq_sqrt (div_pos hr hVp).le]; field_simp
  set γ : ℝ → E3 := fun t => Real.cos t • ξ + Real.sin t • (l • V) with hγ
  have hγr : ∀ t, nsq (γ t) = r := by
    intro t
    simp only [nsq, Fin.sum_univ_three] at hξ hl2 ⊢
    simp only [Fin.sum_univ_three] at hV
    simp only [hγ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination Real.cos t ^ 2 * hξ + 2 * Real.cos t * Real.sin t * l * hV +
      Real.sin t ^ 2 * hl2 + r * Real.sin_sq_add_cos_sq t
  have hγ' : HasDerivAt γ (l • V) 0 := by
    have := ((Real.hasDerivAt_cos 0).smul_const ξ).add ((Real.hasDerivAt_sin 0).smul_const (l • V))
    convert this using 1; simp
  have hc := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' (by simp [hγ])
  have hz : g ∘ γ = fun _ => 0 := funext fun t => h0 _ (hγr t)
  rw [hz] at hc
  have := hc.unique (hasDerivAt_const 0 (0 : ℝ))
  rw [map_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hlp.ne'

/-- A quadratic form vanishing on a sphere of positive radius has vanishing symmetric part. -/
lemma add_transpose_eq_zero_of_sphere {s : ℝ} (hs : 0 < s) {A : Fin 3 → Fin 3 → ℝ}
    (h : ∀ ξ : E3, nsq ξ = s ^ 2 → ∑ i, ∑ k, A i k * ξ i * ξ k = 0) (i k : Fin 3) :
    A i k + A k i = 0 := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have hd : ∀ i, A i i = 0 := by
    intro i
    have := h (s • EuclideanSpace.single i 1) (by fin_cases i <;> simp [nsq])
    fin_cases i <;> simp at this <;>
      exact this.resolve_right hs.ne'
  by_cases hik : i = k
  · subst hik; rw [hd i]; ring
  obtain ⟨t, ht2, ht0⟩ : ∃ t : ℝ, t ^ 2 * 2 = s ^ 2 ∧ t ^ 2 ≠ 0 :=
    ⟨s / √2, by rw [div_pow, sq_sqrt (by norm_num)]; field_simp, by positivity⟩
  have := h (t • (EuclideanSpace.single i 1 + EuclideanSpace.single k 1)) (by
    fin_cases i <;> fin_cases k <;> simp_all [nsq, Fin.sum_univ_three] <;> linear_combination ht2)
  have hdi := hd i; have hdk := hd k
  have key : t ^ 2 * (A i k + A k i) = 0 := by
    fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hik
    | (simp only [Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply,
        EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this hdi hdk ⊢
       linear_combination this - t ^ 2 * hdi - t ^ 2 * hdk)
  exact (mul_eq_zero.mp key).resolve_left ht0

/-- The even (degree-0) fibre coefficient of `u` on the sphere `|ξ| = s`, read off at `±s e₀`. -/
def evenCoeff (u : P3 → ℝ) (s : ℝ) (x : E3) : ℝ :=
  (u (x, s • EuclideanSpace.single 0 1) + u (x, -(s • EuclideanSpace.single 0 1))) / 2

/-- The odd (degree-1) fibre coefficients of `u` on the sphere `|ξ| = s`:
`w_k(x) = (u(x, s e_k) − u(x, −s e_k)) / (2s)`. -/
def oddCoeff (u : P3 → ℝ) (s : ℝ) (k : Fin 3) (x : E3) : ℝ :=
  (u (x, s • EuclideanSpace.single k 1) - u (x, -(s • EuclideanSpace.single k 1))) / (2 * s)

lemma nsq_smul_single (s : ℝ) (k : Fin 3) : nsq (s • EuclideanSpace.single k 1 : E3) = s ^ 2 := by
  fin_cases k <;> simp [nsq]

/-- Fibre degree `≤ 1` on `Ω`: on the sphere `|ξ| = s` over `x ∈ Ω`, `u` is the affine function
`evenCoeff + Σ oddCoeff_k ξ_k`. -/
lemma eq_affine_of_fibreDegreeLE_one {u : P3 → ℝ} {Ω : Set E3} (hdeg : FibreDegreeLE 1 u Ω)
    {s : ℝ} (hs : 0 < s) {x : E3} (hx : x ∈ Ω) {ξ : E3} (hξ : nsq ξ = s ^ 2) :
    u (x, ξ) = evenCoeff u s x + ∑ k, oddCoeff u s k x * ξ k := by
  obtain ⟨P, hP, hPe⟩ := hdeg x hx (s ^ 2)
  have hη : ∀ η : E3, nsq η = s ^ 2 →
      u (x, η) = P.coeff 0 + ∑ i, P.coeff (Finsupp.single i 1) * η i := fun η hη => by
    rw [hPe η hη, eval_of_totalDegree_le_one hP]
  have hk : ∀ k, u (x, s • EuclideanSpace.single k 1) = P.coeff 0 + s * P.coeff (Finsupp.single k 1)
      ∧ u (x, -(s • EuclideanSpace.single k 1)) =
        P.coeff 0 - s * P.coeff (Finsupp.single k 1) := by
    intro k
    rw [hη _ (nsq_smul_single s k), hη _ (by rw [nsq_neg, nsq_smul_single])]
    fin_cases k <;> simp <;> ring_nf <;> simp
  rw [hη ξ hξ, evenCoeff, (hk 0).1, (hk 0).2]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [oddCoeff, (hk k).1, (hk k).2]; field_simp; ring

lemma differentiable_evenCoeff {u : P3 → ℝ} (hu : Differentiable ℝ u) (s : ℝ) :
    Differentiable ℝ (evenCoeff u s) := by
  unfold evenCoeff; fun_prop

lemma differentiable_oddCoeff {u : P3 → ℝ} (hu : Differentiable ℝ u) (s : ℝ) (k : Fin 3) :
    Differentiable ℝ (oddCoeff u s k) := by
  unfold oddCoeff; fun_prop

lemma contDiff_oddCoeff {n : ℕ∞} {u : P3 → ℝ} (hu : ContDiff ℝ n u) (s : ℝ) (k : Fin 3) :
    ContDiff ℝ n (oddCoeff u s k) := by
  unfold oddCoeff; fun_prop

/-- The `x`-derivatives of `u` on the sphere `|ξ| = s` over `Ω`. -/
lemma fderiv_ex_eq {u : P3 → ℝ} {Ω : Set E3} (hu : Differentiable ℝ u) (hΩ : IsOpen Ω)
    (hdeg : FibreDegreeLE 1 u Ω) {s : ℝ} (hs : 0 < s) {x : E3} (hx : x ∈ Ω) {ξ : E3}
    (hξ : nsq ξ = s ^ 2) (i : Fin 3) :
    dd (ex i) u (x, ξ) = fderiv ℝ (evenCoeff u s) x (EuclideanSpace.single i 1) +
      ∑ k, fderiv ℝ (oddCoeff u s k) x (EuclideanSpace.single i 1) * ξ k := by
  have h1 : HasFDerivAt (fun x' => u (x', ξ))
      ((fderiv ℝ u (x, ξ)).comp (ContinuousLinearMap.inl ℝ E3 E3)) x :=
    (hu _).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x ξ)
  have heq : (fun x' => evenCoeff u s x' + ∑ k, oddCoeff u s k x' * ξ k) =ᶠ[𝓝 x]
      fun x' => u (x', ξ) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun x' hx' =>
      (eq_affine_of_fibreDegreeLE_one hdeg hs hx' hξ).symm
  have h2 := ((differentiable_evenCoeff hu s x).hasFDerivAt.add (HasFDerivAt.fun_sum
    fun k _ => (differentiable_oddCoeff hu s k x).hasFDerivAt.mul_const (ξ k)))
      |>.congr_of_eventuallyEq heq.symm
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at this
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul] at this
  rw [dd, ex, this]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The `ξ`-derivative of `u` along a vector tangent to the sphere `|ξ| = s` over `Ω`. -/
lemma fderiv_vert_eq {u : P3 → ℝ} {Ω : Set E3} (hu : Differentiable ℝ u)
    (hdeg : FibreDegreeLE 1 u Ω) {s : ℝ} (hs : 0 < s) {x : E3} (hx : x ∈ Ω) {ξ : E3}
    (hξ : nsq ξ = s ^ 2) {V : E3} (hV : ∑ i, ξ i * V i = 0) :
    fderiv ℝ u (x, ξ) (0, V) = ∑ k, oddCoeff u s k x * V k := by
  set g : E3 → ℝ := fun η => u (x, η) - (evenCoeff u s x + ∑ k, oddCoeff u s k x * η k)
  have hg : HasFDerivAt g ((fderiv ℝ u (x, ξ)).comp (ContinuousLinearMap.inr ℝ E3 E3) -
      ∑ k, oddCoeff u s k x • EuclideanSpace.proj k) ξ := by
    refine ((hu _).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right x ξ)).sub
      ((hasFDerivAt_const _ _).add (HasFDerivAt.fun_sum
        (A' := fun k => oddCoeff u s k x • EuclideanSpace.proj k) fun k _ => ?_))
      |>.congr_fderiv (by simp)
    exact ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt).const_mul (oddCoeff u s k x)
  have h0 := fderiv_eq_zero_of_sphere (pow_pos hs 2) hg.differentiableAt
    (fun η hη => by simp only [g]; rw [eq_affine_of_fibreDegreeLE_one hdeg hs hx hη]; ring) hξ hV
  rw [hg.fderiv] at h0
  simpa [sub_eq_zero] using h0

/-- `sprayZ` on the sphere `|ξ| = s` over `Ω`, for `u` of fibre degree `≤ 1`: a linear part
(from `evenCoeff`) plus a quadratic part (from `oddCoeff`). -/
lemma sprayZ_eq_of_fibreDegreeLE_one (μ : E3 → ℝ) {u : P3 → ℝ} {Ω : Set E3}
    (hu : Differentiable ℝ u) (hΩ : IsOpen Ω) (hdeg : FibreDegreeLE 1 u Ω) {s : ℝ} (hs : 0 < s)
    {x : E3} (hx : x ∈ Ω) {ξ : E3} (hξ : nsq ξ = s ^ 2) :
    sprayZ μ u (x, ξ) = ∑ i, ξ i * fderiv ℝ (evenCoeff u s) x (EuclideanSpace.single i 1) +
      (∑ i, ∑ k, fderiv ℝ (oddCoeff u s k) x (EuclideanSpace.single i 1) * ξ i * ξ k +
        ∑ k, oddCoeff u s k x * (nsq ξ * dμ μ k x - dotμ μ x ξ * ξ k)) := by
  set c : Fin 3 → ℝ := fun j => nsq ξ * dμ μ j x - dotμ μ x ξ * ξ j with hc
  set Vv : E3 := WithLp.toLp 2 c with hVv
  have hV : ∑ i, ξ i * Vv i = 0 := by
    simp only [hVv, hc, nsq, dotμ, Fin.sum_univ_three]; ring
  have hsum : ∑ j, c j * dd (eξ j) u (x, ξ) = fderiv ℝ u (x, ξ) (0, Vv) := by
    have : ((0 : E3), Vv) = ∑ j, c j • eξ j := by
      refine Prod.ext (by simp [eξ, Prod.fst_sum]) ?_
      ext k; fin_cases k <;> simp [eξ, hVv, Fin.sum_univ_three]
    rw [this, map_sum]; simp [dd, map_smul]
  unfold sprayZ
  rw [hsum, fderiv_vert_eq hu hdeg hs hx hξ hV]
  simp only [fderiv_ex_eq hu hΩ hdeg hs hx hξ, hVv, hc, Fin.sum_univ_three]
  ring

/-- The Christoffel symbols `Γᵏᵢⱼ = δᵏᵢ ∂ⱼμ + δᵏⱼ ∂ᵢμ − δᵢⱼ ∂ₖμ` of the conformal metric
`e^{2μ}δ`. -/
def conformalChristoffel (μ : E3 → ℝ) (k i j : Fin 3) (x : E3) : ℝ :=
  (if k = i then dμ μ j x else 0) + (if k = j then dμ μ i x else 0) -
    (if i = j then dμ μ k x else 0)

/-- The symmetrised covariant derivative `(dˢW)ᵢⱼ = ½(∂ᵢWⱼ + ∂ⱼWᵢ) − Γᵏᵢⱼ Wₖ` of a covector
field `W` for the metric `e^{2μ}δ`. -/
def symDeriv (μ : E3 → ℝ) (W : Fin 3 → E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  (fderiv ℝ (W j) x (EuclideanSpace.single i 1) + fderiv ℝ (W i) x (EuclideanSpace.single j 1)) / 2
    - ∑ k, conformalChristoffel μ k i j x * W k x

/-- The potential: `W_k = −e^{μ} w_k / φ(s²)`, with `w_k = oddCoeff u s k` the degree-1 fibre
coefficient of `u` on the sphere `|ξ| = s`. -/
def gaugeCovector (μ : E3 → ℝ) (u : P3 → ℝ) (φ : ℝ → ℝ) (s : ℝ) (k : Fin 3) (x : E3) : ℝ :=
  -(Real.exp (μ x) * oddCoeff u s k x) / φ (s ^ 2)

lemma contDiff_gaugeCovector {n : ℕ∞} {μ : E3 → ℝ} (hμ : ContDiff ℝ n μ) {u : P3 → ℝ}
    (hu : ContDiff ℝ n u) (φ : ℝ → ℝ) (s : ℝ) (k : Fin 3) :
    ContDiff ℝ n (gaugeCovector μ u φ s k) :=
  ((hμ.exp.mul (contDiff_oddCoeff hu s k)).neg).div_const _

lemma gaugeCovector_eq_zero {μ : E3 → ℝ} {u : P3 → ℝ} {Ω : Set E3}
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) (φ : ℝ → ℝ) (s : ℝ) (k : Fin 3) {x : E3}
    (hx : x ∈ frontier Ω) : gaugeCovector μ u φ s k x = 0 := by
  simp [gaugeCovector, oddCoeff, hb x hx]

lemma sum_conformalChristoffel (μ : E3 → ℝ) (i j : Fin 3) (x : E3) (W : Fin 3 → ℝ) :
    ∑ k, conformalChristoffel μ k i j x * W k =
      dμ μ j x * W i + dμ μ i x * W j - if i = j then ∑ k, dμ μ k x * W k else 0 := by
  fin_cases i <;> fin_cases j <;> simp [conformalChristoffel, Fin.sum_univ_three] <;> ring

/-- **Rung 6, pointwise.** If `u` has fibre degree `≤ 1` over the open set `Ω` and solves
`X u = −f` there (for the tensor datum `f` with energy cut-off `φ`), then on `Ω` the symmetric
part of `f` is `dˢW` for the explicit potential `W = gaugeCovector μ u φ s`, for any radius
`s > 0` with `φ(s²) ≠ 0`. -/
theorem symm_eq_symDeriv_of_fibreDegreeLE_one {μ : E3 → ℝ} (hμ : Differentiable ℝ μ)
    {u : P3 → ℝ} (hu : Differentiable ℝ u) {Ω : Set E3} (hΩ : IsOpen Ω)
    (hdeg : FibreDegreeLE 1 u Ω) {φ : ℝ → ℝ} {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hX : ∀ q : P3, q.1 ∈ Ω → geoX μ u q = -tensorDatum μ φ f (sphereLift μ q))
    {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0) {x : E3} (hx : x ∈ Ω) (i j : Fin 3) :
    (f i j x + f j i x) / 2 = symDeriv μ (gaugeCovector μ u φ s) i j x := by
  set E := Real.exp (-μ x) with hE
  set E' := Real.exp (μ x) with hE'
  have hEE : E' * E = 1 := by rw [hE, hE', ← Real.exp_add]; simp
  have hE0 : E ≠ 0 := (Real.exp_pos _).ne'
  set φ0 := φ (s ^ 2)
  set Dw : Fin 3 → Fin 3 → ℝ := fun i k =>
    fderiv ℝ (oddCoeff u s k) x (EuclideanSpace.single i 1) with hDw
  set w : Fin 3 → ℝ := fun k => oddCoeff u s k x with hw
  set d : Fin 3 → ℝ := fun k => dμ μ k x with hd
  set A : Fin 3 → Fin 3 → ℝ := fun i k => Dw i k + (if i = k then ∑ l, d l * w l else 0) -
    d i * w k + φ0 * E * f i k x with hA
  have hquad : ∀ ξ : E3, nsq ξ = s ^ 2 → ∑ i, ∑ k, A i k * ξ i * ξ k = 0 := by
    intro ξ hξ
    have hξ' : nsq (-ξ) = s ^ 2 := by rw [nsq_neg, hξ]
    have hn : ‖ξ‖ ^ 2 = s ^ 2 := by rw [← nsq_eq_norm_sq, hξ]
    have h1 := hX (x, ξ) hx
    have h2 := hX (x, -ξ) hx
    simp only [geoX] at h1 h2
    rw [sprayZ_eq_of_fibreDegreeLE_one μ hu hΩ hdeg hs hx hξ, tensorDatum_sphereLift] at h1
    rw [sprayZ_eq_of_fibreDegreeLE_one μ hu hΩ hdeg hs hx hξ', tensorDatum_sphereLift] at h2
    simp only [norm_neg, hn] at h1 h2
    refine mul_left_cancel₀ hE0 ?_
    simp only [hA, hDw, hw, hd, nsq, dotμ, Fin.sum_univ_three, PiLp.neg_apply,
      ite_true, ite_false, Fin.reduceEq] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2
  have hsym := add_transpose_eq_zero_of_sphere hs hquad i j
  have hbr : (Dw i j + Dw j i) / 2 - (d i * w j + d j * w i) / 2 +
      (if i = j then ∑ l, d l * w l else 0) = -(φ0 * E * ((f i j x + f j i x) / 2)) := by
    by_cases hij : i = j
    · subst hij; simp only [hA] at hsym ⊢; linear_combination hsym / 2
    · simp only [hA, hij, Ne.symm hij, ite_false] at hsym ⊢; linear_combination hsym / 2
  have hder : ∀ a k, fderiv ℝ (gaugeCovector μ u φ s k) x (EuclideanSpace.single a 1) =
      -(E' * d a * w k + E' * Dw a k) / φ0 := by
    intro a k
    have h := ((((hμ x).hasFDerivAt.exp).mul
      (differentiable_oddCoeff hu s k x).hasFDerivAt).neg).mul_const φ0⁻¹
    rw [show gaugeCovector μ u φ s k = fun y => -(Real.exp (μ y) * oddCoeff u s k y) * φ0⁻¹ from
      funext fun y => div_eq_mul_inv _ _]
    have h' : HasFDerivAt (fun y => -(Real.exp (μ y) * oddCoeff u s k y) * φ0⁻¹) _ x := h
    rw [h'.fderiv]
    simp [hE', hd, hDw, hw, dμ]; ring
  have hsd : symDeriv μ (gaugeCovector μ u φ s) i j x = -(E' / φ0) *
      ((Dw i j + Dw j i) / 2 - (d i * w j + d j * w i) / 2 +
        (if i = j then ∑ l, d l * w l else 0)) := by
    rw [symDeriv, hder, hder, sum_conformalChristoffel]
    simp only [gaugeCovector]
    split_ifs <;> simp only [hd, hw, Fin.sum_univ_three] <;> ring
  rw [hsd, hbr]
  field_simp
  linear_combination (-(f i j x + f j i x)) * hEE

/-- **Rung 6 on a domain.** Fibre degree `≤ 1`, `X u = −f` on `Ω`, and `u = 0` on `∂Ω × ℝ³`
give a `Cⁿ` potential `W`, vanishing on `∂Ω`, with `f = dˢW` on `Ω` (for symmetric `f`). -/
theorem exists_eq_symDeriv_of_fibreDegreeLE_one {n : ℕ∞} (hn : 1 ≤ n) {μ : E3 → ℝ}
    (hμ : ContDiff ℝ n μ) {u : P3 → ℝ} (hu : ContDiff ℝ n u) {Ω : Set E3} (hΩ : IsOpen Ω)
    (hb : ∀ x ∈ frontier Ω, ∀ ξ, u (x, ξ) = 0) (hdeg : FibreDegreeLE 1 u Ω) {φ : ℝ → ℝ}
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hfs : ∀ i j x, f i j x = f j i x)
    (hX : ∀ q : P3, q.1 ∈ Ω → geoX μ u q = -tensorDatum μ φ f (sphereLift μ q))
    {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ n (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  refine ⟨gaugeCovector μ u φ s, fun k => contDiff_gaugeCovector hμ hu φ s k,
    fun k x hx => gaugeCovector_eq_zero hb φ s k hx, fun x hx i j => ?_⟩
  rw [← symm_eq_symDeriv_of_fibreDegreeLE_one (hμ.differentiable (by intro h0; simp_all))
    (hu.differentiable (by intro h0; simp_all)) hΩ hdeg hX hs hφs hx i j, hfs j i x]
  ring

/-- **Curved 3D 2-tensor tomography, assembled** (rungs 4, 4b, 5, E2, W, 6).
Convex foliation, `NonTrappingOn`, `K ≤ 0`, a convex `Ω`, and a vanishing geodesic ray transform
of the symmetric `C³` tensor `f` (supported in `Ω`, energy cut-off `φ` with `φ(s²) ≠ 0`) give a
`C³` covector `W` with `W = 0` on `∂Ω` and `f = dˢW` on `Ω`. -/
theorem exists_eq_symDeriv_of_xray_tensor_fibreProj {μ : E3 → ℝ}
    (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {R : ℝ} (hR : 0 < R) {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ}
    (hT : 0 ≤ T) (hNT : NonTrappingOn hμ hR Ω T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : XRayVanishes hμ hR Ω T (tensorDatum μ φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧ (∀ k, ∀ x ∈ frontier Ω, W k x = 0) ∧
      ∀ x ∈ Ω, ∀ i j, f i j x = symDeriv μ W i j x := by
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_lt hh.continuous continuous_const
  obtain ⟨hadm, hX, hdeg⟩ := degree_le_one_of_xray_tensor_fibreProj hμ hK hR hh hfol hΩ hΩc hΩR
    hT hNT (modeInjective_fibreProj hμ hR hΩo hΩc hΩR hNT) hφ ha hb hφE hf hfΩ hI
  exact exists_eq_symDeriv_of_fibreDegreeLE_one (by norm_num) (hμ.of_le (by simp)) hadm.1 hΩo
    hadm.2.2.1 hdeg hfs hX hs hφs

/-- **Curved 3D 2-tensor tomography on the `K ≤ 0` witness** `e^{2εx₀}δ`, `Ω = ball 0 ρ`:
every geometric and mode hypothesis is proved; only the data hypotheses on `f` remain. -/
theorem exists_eq_symDeriv_of_xray_tensor_tilt_fibreProj {R : ℝ} (hR : 0 < R) {ε : ℝ}
    (hε : 0 ≤ ε) (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b) {s : ℝ} (hs : 0 < s) (hφs : φ (s ^ 2) ≠ 0)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfs : ∀ i j x, f i j x = f j i x) (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hI : XRayVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) (20 * ρ)
      (tensorDatum (tilt ε) φ f)) :
    ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
      (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
      ∀ x ∈ ball (0 : E3) ρ, ∀ i j, f i j x = symDeriv (tilt ε) W i j x := by
  have hInj : ModeInjective (tilt ε) fibreProj (ball 0 ρ) :=
    modeInjective_fibreProj (contDiff_tilt ε) hR isOpen_ball (convex_ball 0 ρ)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
      (nonTrappingOn_tilt hR hε hεR hρ hρR)
  obtain ⟨hadm, hX, hdeg⟩ := degree_le_one_of_xray_tensor_tilt_fibreProj hR hε hεR hρ hρR hInj hφ
    ha hb hφE hf hfΩ hI
  exact exists_eq_symDeriv_of_fibreDegreeLE_one (by norm_num) ((contDiff_tilt ε).of_le (by simp))
    hadm.1 isOpen_ball hadm.2.2.1 hdeg hfs hX hs hφs

end

end MathlibExt.Analysis.Scattering.CurvedTensorTomographyGauge3D
