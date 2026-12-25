/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDecay3D

/-!
# `X` shifts fibre modes by one (AH84 rung 5, piece H3)

`modeSplitX_fibreProj : ModeSplitX μ fibreProj Ω` for `μ ∈ C²`: mode `j + 1` of `X u` is
`X₊ u_j + X₋ u_{j+2}`.

Route (duality on every fibre sphere `|ξ| = ρ > 0` over `x`):
* `Xᵢ Y = U + |ξ|² ∂ᵢY / (2d+3)` with `U` harmonic of degree `d + 2`, for `Y` harmonic of degree
  `d + 1` (`upPart_mem`); so on the sphere `Xᵢ Y`, `∂ᵢ Y` lie in degrees `d`, `d + 2`.
* Integration by parts on the unit sphere (`integral_sphere_ibp`), proved by a whole-space
  divergence identity for the tangential field `|ζ|² c − ⟨ζ, c⟩ ζ` against the degree-`0`
  extension `h (ζ / |ζ|)` and a radial bump:
  `∫ Y · (c − ⟨c,s⟩s)·∇h = ∫ h ((D + 2)⟨c,s⟩ Y − c·∇Y)` for `Y` homogeneous of degree `D`.
* So `∫_{S²} (X r)(x, ρ s) Y(s) = 0` for every `Y` harmonic of degree `j + 1` as soon as the modes
  `j`, `j + 2` of `r` vanish (`fibreProj_geoX_eq_zero`); apply this to
  `r = u − u_j − u_{j+2}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

/-! ### Polynomial algebra -/

lemma pderiv_pderiv_comm (i j : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, Pi.single_apply]
    by_cases hi : n = i <;> by_cases hj : n = j <;>
      simp [hi, hj, hp, apply_ite (pderiv _)] <;> ring

lemma pderiv_mem_harmonicPoly {d : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1))
    (i : Fin 3) : pderiv i Y ∈ harmonicPoly d := by
  obtain ⟨hh, hl⟩ := mem_harmonicPoly.mp hY
  refine mem_harmonicPoly.mpr ⟨by simpa using hh.pderiv (i := i), ?_⟩
  have : ∑ l : Fin 3, pderiv l (pderiv l (pderiv i Y)) =
      pderiv i (∑ l : Fin 3, pderiv l (pderiv l Y)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_pderiv_comm l i, pderiv_pderiv_comm l i]
  rw [this, hl, map_zero]

/-- The degree-`d + 2` harmonic part of `Xᵢ Y` for `Y` harmonic of degree `d + 1`. -/
def upPart (d : ℕ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  X i * Y - C (1 / (2 * d + 3 : ℝ)) * (nsqPoly * pderiv i Y)

lemma lap_X_mul (i : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    ∑ l : Fin 3, pderiv l (pderiv l (X i * P)) =
      2 * pderiv i P + X i * ∑ l : Fin 3, pderiv l (pderiv l P) := by
  simp only [Fin.sum_univ_three, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add,
    Pi.single_apply, apply_ite (pderiv _), map_one, map_zero]
  fin_cases i <;> simp <;> ring

lemma lap_nsq_mul (P : MvPolynomial (Fin 3) ℝ) :
    ∑ l : Fin 3, pderiv l (pderiv l (nsqPoly * P)) =
      6 * P + 4 * ∑ l : Fin 3, X l * pderiv l P + nsqPoly * ∑ l : Fin 3, pderiv l (pderiv l P) := by
  simp only [nsqPoly, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    smul_eq_mul, map_add, Pi.single_apply, map_mul]
  have h2 : ∀ l : Fin 3, pderiv l (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun l => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  simp [h2]
  ring

lemma upPart_mem {d : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1)) (i : Fin 3) :
    upPart d i Y ∈ harmonicPoly (d + 2) := by
  obtain ⟨hh, hl⟩ := mem_harmonicPoly.mp hY
  obtain ⟨hWh, hWl⟩ := mem_harmonicPoly.mp (pderiv_mem_harmonicPoly hY i)
  refine mem_harmonicPoly.mpr ⟨?_, ?_⟩
  · refine IsHomogeneous.sub ?_ ?_
    · have := (isHomogeneous_X ℝ i).mul hh
      convert this using 1; ring
    · have := (nsqPoly_isHomogeneous.mul hWh).C_mul (1 / (2 * d + 3 : ℝ))
      convert this using 1; ring
  · have hE := hWh.sum_X_mul_pderiv
    rw [nsmul_eq_mul] at hE
    have hc : (C (1 / (2 * d + 3 : ℝ)) : MvPolynomial (Fin 3) ℝ) *
        (6 + 4 * (d : MvPolynomial (Fin 3) ℝ)) = 2 := by
      have h3 : (2 * d + 3 : ℝ) ≠ 0 := by positivity
      have h6 : (6 + 4 * (d : MvPolynomial (Fin 3) ℝ)) = C (6 + 4 * (d : ℝ)) := by
        simp only [map_add, map_mul, map_natCast, map_ofNat]
      rw [h6, ← map_mul, show (1 / (2 * d + 3 : ℝ)) * (6 + 4 * d) = 2 by field_simp; ring,
        map_ofNat]
    have hsub : ∀ P Q : MvPolynomial (Fin 3) ℝ, ∑ l : Fin 3, pderiv l (pderiv l (P - Q)) =
        ∑ l : Fin 3, pderiv l (pderiv l P) - ∑ l : Fin 3, pderiv l (pderiv l Q) := by
      intro P Q; simp [Finset.sum_sub_distrib]
    have hCm : ∀ (a : ℝ) (P : MvPolynomial (Fin 3) ℝ), ∑ l : Fin 3, pderiv l (pderiv l (C a * P)) =
        C a * ∑ l : Fin 3, pderiv l (pderiv l P) := by
      intro a P; simp [Derivation.leibniz, pderiv_C, Finset.mul_sum]
    rw [upPart, hsub, hCm, lap_X_mul, lap_nsq_mul, hE, hl, hWl]
    linear_combination (-pderiv i Y) * hc


lemma evalE_X_mul_sphere {d : ℕ} (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ)
    (s : sphere (0 : Ed 3) 1) :
    evalE (X i * Y) s = evalE (upPart d i Y) s + (1 / (2 * d + 3 : ℝ)) * evalE (pderiv i Y) s := by
  have hs : evalE nsqPoly s = 1 := by rw [evalE_nsqPoly, norm_eq_of_mem_sphere]; simp
  simp only [upPart, evalE, map_sub, map_mul, eval_C] at hs ⊢
  rw [hs]; ring

/-! ### Orthogonality on the sphere -/

lemma integral_mul_eq_zero_of_sphProjPoly {k : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly k h = 0) {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q ∈ harmonicPoly k) :
    ∫ s, h s * evalE Q s ∂sphMeas = 0 := by
  have := integral_sub_sphProj_mul_eq_zero (memLp_of_continuousOn hh.continuousOn) hQ
  simpa [sphProj, h0, evalE] using this

/-- If the modes `d` and `d + 2` of `h` vanish, `h ⟂ ∂ᵢY` and `h ⟂ Xᵢ Y` for `Y` harmonic of
degree `d + 1`. -/
lemma integral_mul_pderiv_eq_zero {d : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly d h = 0) {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (d + 1))
    (i : Fin 3) : ∫ s, h s * evalE (pderiv i Y) s ∂sphMeas = 0 :=
  integral_mul_eq_zero_of_sphProjPoly hh h0 (pderiv_mem_harmonicPoly hY i)

lemma integral_mul_X_mul_eq_zero {d : ℕ} {h : Ed 3 → ℝ} (hh : Continuous h)
    (h0 : sphProjPoly d h = 0) (h2 : sphProjPoly (d + 2) h = 0) {Y : MvPolynomial (Fin 3) ℝ}
    (hY : Y ∈ harmonicPoly (d + 1)) (i : Fin 3) :
    ∫ s, h s * evalE (X i * Y) s ∂sphMeas = 0 := by
  have e : ∀ s : sphere (0 : Ed 3) 1, h s * evalE (X i * Y) s =
      h s * evalE (upPart d i Y) s + (1 / (2 * d + 3 : ℝ)) * (h s * evalE (pderiv i Y) s) := by
    intro s; rw [evalE_X_mul_sphere (d := d)]; ring
  simp_rw [e]
  rw [integral_add (f := fun s : sphere (0 : Ed 3) 1 => h s * evalE (upPart d i Y) s)
      (g := fun s : sphere (0 : Ed 3) 1 => (1 / (2 * d + 3 : ℝ)) * (h s * evalE (pderiv i Y) s))
      (integrable_sphere (g := fun x => h x * evalE (upPart d i Y) x) (hh.mul (continuous_evalE _)))
      ((integrable_sphere (g := fun x => h x * evalE (pderiv i Y) x)
        (hh.mul (continuous_evalE _))).const_mul _), integral_const_mul,
    integral_mul_eq_zero_of_sphProjPoly hh h2 (upPart_mem hY i),
    integral_mul_pderiv_eq_zero hh h0 hY i]
  ring

/-! ### Modes of modes -/

lemma sphProjPoly_evalE_of_ne {j k : ℕ} (hjk : j ≠ k) {P : MvPolynomial (Fin 3) ℝ}
    (hP : P ∈ harmonicPoly k) : sphProjPoly j (evalE P) = 0 := by
  rw [sphProjPoly_eq_sum j (memLp_of_continuousOn (continuous_evalE P).continuousOn)]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_harmonic_mul_eq_zero (Ne.symm hjk) hP (harmBasis_mem j b), zero_smul]

lemma sphProjPoly_fibreProj (j k : ℕ) (u : Phase 3 → ℝ) (x : Ed 3) {ρ : ℝ} (hρ : 0 < ρ) :
    sphProjPoly j (fun η => fibreProj k u (x, ρ • η)) =
      if j = k then sphProjPoly k (fun η => u (x, ρ • η)) else 0 := by
  rw [sphProjPoly_congr j (h' := evalE (sphProjPoly k (fun η => u (x, ρ • η)))) fun s hs => by
    simpa [sphProj] using fibreProj_smul_sphere k u x hρ ⟨s, hs⟩]
  split_ifs with h
  · subst h; exact sphProjPoly_of_mem (sphProjPoly_mem _ _)
  · exact sphProjPoly_evalE_of_ne h (sphProjPoly_mem _ _)

lemma sphProjPoly_eq_zero_of_fibreProj {k : ℕ} {w : Phase 3 → ℝ} (hw : ∀ p, fibreProj k w p = 0)
    (x : Ed 3) {ρ : ℝ} (hρ : 0 < ρ) : sphProjPoly k (fun η => w (x, ρ • η)) = 0 :=
  eq_zero_of_forall_sphere (sphProjPoly_isHomogeneous _ _) fun s => by
    have := fibreProj_smul_sphere k w x hρ s
    rw [hw] at this
    simpa [sphProj] using this.symm

/-! ### Integration by parts on the unit sphere -/

lemma radialBump_eq_zero_of_not_mem {s : ℝ} (hs : s < 2 ∨ 3 < s) : radialBump s = 0 := by
  have : s ∉ Function.support radialBump := by
    rw [radialBump.support_eq, mem_ball, Real.dist_eq, not_lt]
    change 1 / 2 ≤ |s - 5 / 2|
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simpa using this

lemma deriv_radialBump_eq_zero_of_not_mem {s : ℝ} (hs : s < 2 ∨ 3 < s) :
    deriv (fun t => radialBump t) s = 0 := by
  have hev : (fun t => radialBump t) =ᶠ[𝓝 s] fun _ => 0 := by
    rcases hs with hs | hs
    · filter_upwards [Iio_mem_nhds hs] with t ht using radialBump_eq_zero_of_not_mem (Or.inl ht)
    · filter_upwards [Ioi_mem_nhds hs] with t ht using radialBump_eq_zero_of_not_mem (Or.inr ht)
  rw [hev.deriv_eq]; simp

/-- **Polar coordinates for an angular integrand.**
`∫_{ℝ³} ρ(|x|) Φ(x/|x|) = (∫_{S²} Φ) ∫_0^∞ r² ρ(r) dr`. -/
lemma integral_radial_mul_angular (ρ : ℝ → ℝ) (Φ : Ed 3 → ℝ) :
    ∫ x : Ed 3, ρ ‖x‖ * Φ (‖x‖⁻¹ • x) =
      (∫ s, Φ s ∂sphMeas) * ∫ r in Ioi (0 : ℝ), r ^ 2 * ρ r := by
  set μ : Measure (Ed 3) := volume
  set g : sphere (0 : Ed 3) 1 × Ioi (0 : ℝ) → ℝ := fun p => Φ p.1 * ρ p.2
  calc ∫ x : Ed 3, ρ ‖x‖ * Φ (‖x‖⁻¹ • x)
      = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), ρ ‖x.1‖ * Φ (‖x.1‖⁻¹ • x.1) ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x => ρ ‖x‖ * Φ (‖x‖⁻¹ • x)), restrict_compl_singleton]
    _ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), g (homeomorphUnitSphereProd (Ed 3) x)
          ∂(μ.comap (↑)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [g, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe]
        ring
    _ = ∫ p, g p ∂(sphMeas.prod (Measure.volumeIoiPow (finrank ℝ (Ed 3) - 1))) :=
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) g
    _ = (∫ s, Φ s ∂sphMeas) * ∫ r : Ioi (0 : ℝ), ρ r ∂(Measure.volumeIoiPow 2) := by
        rw [finrank_Ed3]
        exact integral_prod_mul (fun s : sphere (0 : Ed 3) 1 => Φ s) (fun r : Ioi (0 : ℝ) => ρ r)
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ 2) • ρ a,
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Component `i` of the tangential field `|ζ|² c − ⟨c, ζ⟩ ζ`, times `Y`. -/
def tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  (C (c i) * nsqPoly - (∑ l, C (c l) * X l) * X i) * Y

lemma evalE_tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) (ζ : Ed 3) :
    evalE (tanPoly c i Y) ζ =
      (c i * ∑ l, ζ l ^ 2 - (∑ l, c l * ζ l) * ζ i) * evalE Y ζ := by
  simp [tanPoly, evalE, nsqPoly]

lemma evalE_pderiv_tanPoly (c : Fin 3 → ℝ) (i : Fin 3) (Y : MvPolynomial (Fin 3) ℝ) (ζ : Ed 3) :
    evalE (pderiv i (tanPoly c i Y)) ζ =
      (c i * ζ i - ∑ l, c l * ζ l) * evalE Y ζ +
        (c i * ∑ l, ζ l ^ 2 - (∑ l, c l * ζ l) * ζ i) * evalE (pderiv i Y) ζ := by
  have h2 : ∀ l : Fin 3, pderiv l (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun l => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  fin_cases i <;>
  simp [tanPoly, evalE, nsqPoly, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Pi.single_apply, h2] <;> ring

/-- The normalisation `ζ ↦ ζ / |ζ|`. -/
def nrm (ζ : Ed 3) : Ed 3 := ‖ζ‖⁻¹ • ζ

/-- The derivative of `nrm` at `ζ` in direction `eᵢ`. -/
def dnrm (ζ : Ed 3) (i : Fin 3) : Ed 3 :=
  ‖ζ‖⁻¹ • EuclideanSpace.single i 1 - (ζ i / ‖ζ‖ ^ 3) • ζ

lemma hasDerivAt_nrm_line {ζ : Ed 3} (hζ : ζ ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => nrm (ζ + t • EuclideanSpace.single i 1)) (dnrm ζ i) 0 := by
  set v : Ed 3 := EuclideanSpace.single i 1
  have hl : HasDerivAt (fun t : ℝ => ζ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ζ
  have hsq := hl.norm_sq
  simp only [zero_smul, add_zero] at hsq
  have hn0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  have hsq0 : ‖ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have hn : HasDerivAt (fun t : ℝ => ‖ζ + t • v‖) (2 * inner ℝ ζ v / (2 * ‖ζ‖)) 0 := by
    have := hsq.sqrt (by simpa using hsq0)
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at this
    exact this
  have hinv := hn.inv (by simpa using hn0)
  have hs := hinv.smul hl
  simp only [zero_smul, add_zero] at hs
  convert hs using 1
  · funext t; simp [nrm]
  have hi : inner ℝ ζ v = ζ i := by simp [v, EuclideanSpace.inner_single_right]
  simp only [Pi.inv_apply, zero_smul, add_zero]
  rw [hi]
  show ‖ζ‖⁻¹ • v - (ζ i / ‖ζ‖ ^ 3) • ζ = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

lemma continuousAt_nrm {ζ : Ed 3} (hζ : ζ ≠ 0) : ContinuousAt nrm ζ :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hζ)).smul continuousAt_id

lemma continuousAt_dnrm {ζ : Ed 3} (hζ : ζ ≠ 0) (i : Fin 3) :
    ContinuousAt (fun z => dnrm z i) ζ := by
  have hn : ContinuousAt (fun z : Ed 3 => ‖z‖) ζ := continuous_norm.continuousAt
  have hn0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  have hi : Continuous fun z : Ed 3 => z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  unfold dnrm
  exact ((hn.inv₀ hn0).smul continuousAt_const).sub
    ((hi.continuousAt.div (hn.pow 3) (pow_ne_zero 3 hn0)).smul continuousAt_id)

section IBP

variable (c : Fin 3 → ℝ) (Y : MvPolynomial (Fin 3) ℝ) (h : Ed 3 → ℝ) (i : Fin 3)

/-- The integrand `a(|ζ|²) Vᵢ(ζ) Y(ζ) h(ζ/|ζ|)`. -/
def ibpF (ζ : Ed 3) : ℝ := radialBump (‖ζ‖ ^ 2) * evalE (tanPoly c i Y) ζ * h (nrm ζ)

/-- Its derivative in direction `eᵢ`. -/
def ibpG (ζ : Ed 3) : ℝ :=
  (deriv (fun t => radialBump t) (‖ζ‖ ^ 2) * (2 * ζ i) * evalE (tanPoly c i Y) ζ +
      radialBump (‖ζ‖ ^ 2) * evalE (pderiv i (tanPoly c i Y)) ζ) * h (nrm ζ) +
    radialBump (‖ζ‖ ^ 2) * evalE (tanPoly c i Y) ζ * fderiv ℝ h (nrm ζ) (dnrm ζ i)

variable {c Y h i}

lemma ibp_open : IsOpen {ζ : Ed 3 | ‖ζ‖ < 1} := isOpen_lt continuous_norm continuous_const

lemma ibpF_eq_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1 ∨ 2 < ‖ζ‖) : ibpF c Y h i ζ = 0 := by
  have : ‖ζ‖ ^ 2 < 2 ∨ 3 < ‖ζ‖ ^ 2 := by
    rcases hζ with hζ | hζ
    · left; nlinarith [norm_nonneg ζ]
    · right; nlinarith
  simp [ibpF, radialBump_eq_zero_of_not_mem this]

lemma ibpG_eq_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1 ∨ 2 < ‖ζ‖) : ibpG c Y h i ζ = 0 := by
  have : ‖ζ‖ ^ 2 < 2 ∨ 3 < ‖ζ‖ ^ 2 := by
    rcases hζ with hζ | hζ
    · left; nlinarith [norm_nonneg ζ]
    · right; nlinarith
  simp [ibpG, radialBump_eq_zero_of_not_mem this, deriv_radialBump_eq_zero_of_not_mem this]

lemma hasCompactSupport_ibpF : HasCompactSupport (ibpF c Y h i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Ed 3) 2) fun ζ hζ => by
    rw [mem_closedBall, dist_zero_right, not_le] at hζ
    exact ibpF_eq_zero (Or.inr hζ)

lemma hasCompactSupport_ibpG : HasCompactSupport (ibpG c Y h i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Ed 3) 2) fun ζ hζ => by
    rw [mem_closedBall, dist_zero_right, not_le] at hζ
    exact ibpG_eq_zero (Or.inr hζ)

lemma ibpF_eventually_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1) : ibpF c Y h i =ᶠ[𝓝 ζ] fun _ => 0 := by
  filter_upwards [ibp_open.mem_nhds hζ] with z hz using ibpF_eq_zero (Or.inl hz)

lemma ibpG_eventually_zero {ζ : Ed 3} (hζ : ‖ζ‖ < 1) : ibpG c Y h i =ᶠ[𝓝 ζ] fun _ => 0 := by
  filter_upwards [ibp_open.mem_nhds hζ] with z hz using ibpG_eq_zero (Or.inl hz)

lemma continuous_ibpF (hh : Continuous h) : Continuous (ibpF c Y h i) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases hζ : ‖ζ‖ < 1
  · exact continuousAt_const.congr (ibpF_eventually_zero hζ).symm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have hb : Continuous fun z : Ed 3 => radialBump (‖z‖ ^ 2) :=
    radialBump.continuous.comp (by fun_prop)
  exact (hb.continuousAt.mul (continuous_evalE _).continuousAt).mul
    (hh.continuousAt.comp (continuousAt_nrm hζ0))

lemma continuous_ibpG (hh : ContDiff ℝ 1 h) : Continuous (ibpG c Y h i) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases hζ : ‖ζ‖ < 1
  · exact continuousAt_const.congr (ibpG_eventually_zero hζ).symm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have hb : Continuous fun z : Ed 3 => radialBump (‖z‖ ^ 2) :=
    radialBump.continuous.comp (by fun_prop)
  have hb' : Continuous fun z : Ed 3 => deriv (fun t => radialBump t) (‖z‖ ^ 2) :=
    (radialBump.contDiff (n := 1).continuous_deriv le_rfl).comp (by fun_prop)
  have hi : Continuous fun z : Ed 3 => z i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hfd : ContinuousAt (fun z => fderiv ℝ h (nrm z)) ζ :=
    (hh.continuous_fderiv one_ne_zero).continuousAt.comp (continuousAt_nrm hζ0)
  unfold ibpG
  refine ContinuousAt.add
    (ContinuousAt.mul ?_ (hh.continuous.continuousAt.comp (continuousAt_nrm hζ0)))
    ?_
  · exact ((hb'.mul (continuous_const.mul hi)).mul (continuous_evalE _)).continuousAt.add
      (hb.mul (continuous_evalE _)).continuousAt
  · exact (hb.mul (continuous_evalE _)).continuousAt.mul (hfd.clm_apply (continuousAt_dnrm hζ0 i))

lemma hasLineDerivAt_ibpF (hh : ContDiff ℝ 1 h) (ζ : Ed 3) :
    HasLineDerivAt ℝ (ibpF c Y h i) (ibpG c Y h i ζ) ζ (EuclideanSpace.single i 1) := by
  set v : Ed 3 := EuclideanSpace.single i 1
  have hl : Tendsto (fun t : ℝ => ζ + t • v) (𝓝 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ => ζ + t • v := by fun_prop
    simpa using this.tendsto 0
  by_cases hζ : ‖ζ‖ < 1
  · rw [ibpG_eq_zero (Or.inl hζ)]
    unfold HasLineDerivAt
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    exact (ibpF_eventually_zero hζ).comp_tendsto hl
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact hζ zero_lt_one
  have ha : HasDerivAt (fun t : ℝ => radialBump (‖ζ + t • v‖ ^ 2))
      (deriv (fun t => radialBump t) (‖ζ‖ ^ 2) * (2 * ζ i)) 0 := by
    have := hasLineDerivAt_radial (c := fun t => radialBump t)
      (radialBump.contDiff (n := 1).differentiable one_ne_zero) ζ v
    have hi : inner ℝ ζ v = ζ i := by simp [v, EuclideanSpace.inner_single_right]
    rw [hi] at this
    exact this
  have hb : HasDerivAt (fun t : ℝ => evalE (tanPoly c i Y) (ζ + t • v))
      (evalE (pderiv i (tanPoly c i Y)) ζ) 0 := by
    have := hasDerivAt_evalE_line (tanPoly c i Y) ζ v
    convert this using 1
    simp [v, PiLp.single_apply]
  have hc : HasDerivAt (fun t : ℝ => h (nrm (ζ + t • v))) (fderiv ℝ h (nrm ζ) (dnrm ζ i)) 0 := by
    have hd : HasFDerivAt h (fderiv ℝ h (nrm ζ)) (nrm (ζ + (0 : ℝ) • v)) := by
      simpa using (hh.differentiable one_ne_zero (nrm ζ)).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_nrm_line hζ0 i)
  have := (ha.mul hb).mul hc
  unfold HasLineDerivAt ibpF ibpG
  convert this using 1
  simp only [zero_smul, add_zero, Pi.mul_apply]

/-- `∫ ∂ᵢ(ibpF) = 0`. -/
lemma integral_ibpG (hh : ContDiff ℝ 1 h) : ∫ ζ, ibpG c Y h i ζ = 0 := by
  have hG := (continuous_ibpG (c := c) (Y := Y) (i := i) hh).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ed 3))) hasCompactSupport_ibpG
  have hF := (continuous_ibpF (c := c) (Y := Y) (i := i)
    hh.continuous).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ed 3))) hasCompactSupport_ibpF
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Ed 3))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (v := EuclideanSpace.single i 1) (f := fun _ => (1 : ℝ)) (f' := fun _ => 0)
    (g := ibpF c Y h i) (g' := ibpG c Y h i) (by simp)
    (by simpa using hG) (by simpa using hF)
    (fun x _ => by unfold HasLineDerivAt; simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (fun x _ => hasLineDerivAt_ibpF hh x)
  simpa using key

end IBP

/-- The angular integrand of the sphere identity. -/
def angPhi (c : Fin 3 → ℝ) (Y : MvPolynomial (Fin 3) ℝ) (h : Ed 3 → ℝ) (D : ℕ) (s : Ed 3) : ℝ :=
  evalE Y s * ∑ j, (c j - (∑ l, c l * s l) * s j) * fderiv ℝ h s (EuclideanSpace.single j 1) +
    h s * (∑ l, c l * evalE (pderiv l Y) s - (D + 2) * (∑ l, c l * s l) * evalE Y s)

lemma eq_sum_single (s : Ed 3) : s = ∑ j, s j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

lemma sum_ibpG_smul {c : Fin 3 → ℝ} {D : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous D)
    (h : Ed 3 → ℝ) {r : ℝ} (hr : 0 < r) {s : Ed 3} (hs : ‖s‖ = 1) :
    ∑ i, ibpG c Y h i (r • s) = radialBump (r ^ 2) * r ^ (D + 1) * angPhi c Y h D s := by
  have hn : ‖r • s‖ = r := by rw [norm_smul, hs, mul_one, Real.norm_of_nonneg hr.le]
  have hnrm : nrm (r • s) = s := by
    rw [nrm, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hs2 : ∑ l, s l ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq s
    rw [hs] at this
    have h1 := congrArg (· ^ 2) this
    simp only [one_pow] at h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  set L : Fin 3 → ℝ := fun j => fderiv ℝ h s (EuclideanSpace.single j 1)
  have hLs : fderiv ℝ h s s = ∑ j, s j * L j := by
    have e := congrArg (fderiv ℝ h s) (eq_sum_single s)
    rw [e]; simp [map_sum, L]
  set q := r⁻¹ with hqdef
  have hq : r * q = 1 := mul_inv_cancel₀ hr.ne'
  have hdn : ∀ i, fderiv ℝ h s (dnrm (r • s) i) = q * (L i - s i * ∑ j, s j * L j) := by
    intro i
    simp only [dnrm, hn, map_sub, map_smul, smul_eq_mul, PiLp.smul_apply, hLs]
    simp only [L, hqdef]
    field_simp
  have hE := sum_mul_evalE_pderiv hY s
  have hY' := evalE_smul_arg hY r s
  have hco : ∀ l, (r • s) l = r * s l := fun l => by simp
  simp only [ibpG, hn, hnrm, hdn, evalE_tanPoly, evalE_pderiv_tanPoly, hco, hY', angPhi]
  have hr0 : r ≠ 0 := hr.ne'
  rcases D with _ | d
  · have hp : ∀ l, pderiv l Y = 0 := pderiv_eq_zero_of_isHomogeneous_zero hY
    have h0 : ∀ x, evalE (0 : MvPolynomial (Fin 3) ℝ) x = 0 := fun x => by simp [evalE]
    simp only [hp, h0] at hE ⊢
    simp only [Fin.sum_univ_three] at hs2 hE ⊢
    linear_combination
      (radialBump (r ^ 2) * r ^ 1 * (evalE Y s * (c 0 * L 0 + c 1 * L 1 + c 2 * L 2))) * hs2 +
      (radialBump (r ^ 2) * r ^ 1 * evalE Y s *
        ((c 0 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 0) *
          (L 0 - s 0 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 1 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 1) *
          (L 1 - s 1 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 2 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 2) *
          (L 2 - s 2 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)))) * hq
  · have hP' : ∀ l, evalE (pderiv l Y) (r • s) = r ^ d * evalE (pderiv l Y) s := fun l => by
      simpa using evalE_smul_arg (hY.pderiv (i := l)) r s
    simp only [hP']
    simp only [Fin.sum_univ_three] at hs2 hE ⊢
    linear_combination (radialBump (r ^ 2) * r ^ (d + 2) * (h s * (c 0 * evalE (pderiv 0 Y) s +
        c 1 * evalE (pderiv 1 Y) s + c 2 * evalE (pderiv 2 Y) s) +
        evalE Y s * (c 0 * L 0 + c 1 * L 1 + c 2 * L 2))) * hs2 -
      (radialBump (r ^ 2) * r ^ (d + 2) * h s * (c 0 * s 0 + c 1 * s 1 + c 2 * s 2)) * hE +
      (radialBump (r ^ 2) * r ^ (d + 2) * evalE Y s *
        ((c 0 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 0) *
          (L 0 - s 0 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 1 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 1) *
          (L 1 - s 1 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)) +
         (c 2 * (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) - (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) * s 2) *
          (L 2 - s 2 * (s 0 * L 0 + s 1 * L 1 + s 2 * L 2)))) * hq


/-- **Integration by parts on `S²`.** For `h ∈ C¹(ℝ³)`, `Y` homogeneous of degree `D` and
`c ∈ ℝ³`: `∫_{S²} Y (c − ⟨c,s⟩s)·∇h + h (c·∇Y − (D+2)⟨c,s⟩Y) dσ = 0`. -/
theorem integral_sphere_ibp {h : Ed 3 → ℝ} (hh : ContDiff ℝ 1 h) {D : ℕ}
    {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous D) (c : Fin 3 → ℝ) :
    ∫ s, angPhi c Y h D s ∂sphMeas = 0 := by
  have hsum : ∫ ζ : Ed 3, ∑ i, ibpG c Y h i ζ = 0 := by
    rw [integral_finsetSum _ fun i _ =>
      (continuous_ibpG hh).integrable_of_hasCompactSupport hasCompactSupport_ibpG]
    exact Finset.sum_eq_zero fun i _ => integral_ibpG hh
  have hpt : ∀ ζ : Ed 3, ∑ i, ibpG c Y h i ζ =
      (fun r => radialBump (r ^ 2) * r ^ (D + 1)) ‖ζ‖ * angPhi c Y h D (‖ζ‖⁻¹ • ζ) := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      simp [ibpG_eq_zero (Or.inl (by simp : ‖(0 : Ed 3)‖ < 1))]
    have hr : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hs : ‖‖ζ‖⁻¹ • ζ‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have := sum_ibpG_smul (c := c) hY h hr hs
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at this
    rw [this]
  simp_rw [hpt] at hsum
  have hpolar := integral_radial_mul_angular (fun r => radialBump (r ^ 2) * r ^ (D + 1))
    (angPhi c Y h D)
  rw [hpolar] at hsum
  have hpos := radial_factor_pos (D + 1)
  rcases mul_eq_zero.mp hsum with h0 | h0
  · exact h0
  · exact absurd h0 hpos.ne'

/-! ### Mode `j + 1` of `X r` sees only the modes `j`, `j + 2` of `r` -/

lemma fderiv_fibre_single {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) (x : Ed 3) (ρ : ℝ) (s : Ed 3)
    (j : Fin 3) :
    fderiv ℝ (fun η => u (x, ρ • η)) s (EuclideanSpace.single j 1) =
      ρ * dd (eξ j) u (x, ρ • s) := by
  have hg : HasFDerivAt (fun η : Ed 3 => ((x, ρ • η) : Phase 3))
      ((0 : Ed 3 →L[ℝ] Ed 3).prod (ρ • ContinuousLinearMap.id ℝ (Ed 3))) s :=
    (hasFDerivAt_const x s).prodMk ((hasFDerivAt_id s).const_smul ρ)
  have hc := ((hu.differentiable one_ne_zero (x, ρ • s)).hasFDerivAt).comp s hg
  rw [show (fun η => u (x, ρ • η)) = u ∘ fun η : Ed 3 => ((x, ρ • η) : Phase 3) from rfl, hc.fderiv]
  have : ((0 : Ed 3 →L[ℝ] Ed 3).prod (ρ • ContinuousLinearMap.id ℝ (Ed 3)))
      (EuclideanSpace.single j 1) = ρ • eξ j := by
    simp [eξ, Prod.smul_mk]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, this, map_smul, smul_eq_mul, dd]

/-- `X r` on the fibre sphere `|ξ| = ρ` over `x`. -/
lemma geoX_sphere {μ : Ed 3 → ℝ} {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) (x : Ed 3) (ρ : ℝ)
    {s : Ed 3} (hs : ∑ l, s l ^ 2 = 1) :
    geoX μ u (x, ρ • s) = Real.exp (-μ x) * ρ *
      (∑ i, s i * dd (ex i) u (x, ρ • s) +
        ∑ j, (dμ μ j x - (∑ l, dμ μ l x * s l) * s j) *
          fderiv ℝ (fun η => u (x, ρ • η)) s (EuclideanSpace.single j 1)) := by
  simp only [fderiv_fibre_single hu, geoX, sprayZ, nsq, dotμ, PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three] at hs ⊢
  linear_combination (Real.exp (-μ x) * ρ ^ 2 * (dμ μ 0 x * dd (eξ 0) u (x, ρ • s) +
    dμ μ 1 x * dd (eξ 1) u (x, ρ • s) + dμ μ 2 x * dd (eξ 2) u (x, ρ • s))) * hs

lemma continuous_fibre_slice {w : Phase 3 → ℝ} (hw : Continuous w) (x : Ed 3) (ρ : ℝ) :
    Continuous fun η : Ed 3 => w (x, ρ • η) := by fun_prop

/-- **Duality on one fibre sphere, integral form.** `X r ⟂ Y` on the sphere `|ξ| = ρ` over `x` for
`Y` homogeneous, once `r` is orthogonal to `∂ᵢY`, `ξᵢY` and every `∂ₓᵢ r` to `ξᵢY` there. -/
theorem integral_geoX_sphere_core {μ : Ed 3 → ℝ} {r : Phase 3 → ℝ} (hr : ContDiff ℝ 2 r)
    (x : Ed 3) (ρ : ℝ) {D : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous D)
    (eT : ∀ i, ∫ s, dd (ex i) r (x, ρ • (s : Ed 3)) * evalE (X i * Y) s ∂sphMeas = 0)
    (eU : ∀ l, ∫ s, r (x, ρ • (s : Ed 3)) * evalE (pderiv l Y) s ∂sphMeas = 0)
    (eV : ∀ l, ∫ s, r (x, ρ • (s : Ed 3)) * evalE (X l * Y) s ∂sphMeas = 0) :
    ∫ s, geoX μ r (x, ρ • (s : Ed 3)) * evalE Y s ∂sphMeas = 0 := by
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  set h : Ed 3 → ℝ := fun η => r (x, ρ • η) with hdef
  have hh : ContDiff ℝ 1 h := hr1.comp (contDiff_const.prodMk (contDiff_id.const_smul ρ))
  have hdc : ∀ i, Continuous (dd (ex i) r) := fun i =>
    (hr.continuous_fderiv (by norm_num)).clm_apply continuous_const
  set c : Fin 3 → ℝ := fun l => dμ μ l x
  set T : Fin 3 → Ed 3 → ℝ := fun i s => dd (ex i) r (x, ρ • s) * evalE (X i * Y) s
  set U : Fin 3 → Ed 3 → ℝ := fun l s => h s * evalE (pderiv l Y) s
  set V : Fin 3 → Ed 3 → ℝ := fun l s => h s * evalE (X l * Y) s
  have hpt : ∀ s : sphere (0 : Ed 3) 1, geoX μ r (x, ρ • (s : Ed 3)) * evalE Y s =
      Real.exp (-μ x) * ρ * ((∑ i, T i s + angPhi c Y h D s) -
        (∑ l, c l * U l s - ((D : ℕ) + 2 : ℝ) * ∑ l, c l * V l s)) := by
    intro s
    have hs : ∑ l, (s : Ed 3) l ^ 2 = 1 := by
      have := EuclideanSpace.norm_eq (s : Ed 3)
      rw [norm_eq_of_mem_sphere s] at this
      have h1 := congrArg (· ^ 2) this
      simp only [one_pow] at h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    rw [geoX_sphere hr1 x ρ hs]
    simp only [T, U, V, angPhi, evalE_mul, evalE_X, c, hdef]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [hpt]
  have iT : ∀ i, Integrable (fun s : sphere (0 : Ed 3) 1 => T i s) sphMeas := fun i =>
    integrable_sphere (g := T i) ((continuous_fibre_slice (hdc i) x ρ).mul (continuous_evalE _))
  have iU : ∀ l, Integrable (fun s : sphere (0 : Ed 3) 1 => c l * U l s) sphMeas := fun l =>
    (integrable_sphere (g := U l) (hh.continuous.mul (continuous_evalE _))).const_mul _
  have iV : ∀ l, Integrable (fun s : sphere (0 : Ed 3) 1 => c l * V l s) sphMeas := fun l =>
    (integrable_sphere (g := V l) (hh.continuous.mul (continuous_evalE _))).const_mul _
  have hphi : Continuous (angPhi c Y h D) := by
    have hfd : Continuous fun s => fderiv ℝ h s := hh.continuous_fderiv one_ne_zero
    have hi : ∀ l : Fin 3, Continuous fun z : Ed 3 => z l := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
    have hc := hh.continuous
    have hY' := continuous_evalE Y
    have hP : ∀ l, Continuous (evalE (pderiv l Y)) := fun l => continuous_evalE _
    unfold angPhi
    fun_prop
  have iP := integrable_sphere hphi
  have iST := integrable_finsetSum Finset.univ fun i _ => iT i
  have iSU := integrable_finsetSum Finset.univ fun l _ => iU l
  have iSV := integrable_finsetSum Finset.univ fun l _ => iV l
  rw [integral_const_mul,
    integral_sub (f := fun s : sphere (0 : Ed 3) 1 => ∑ i, T i s + angPhi c Y h D s)
      (g := fun s : sphere (0 : Ed 3) 1 =>
        ∑ l, c l * U l s - ((D : ℕ) + 2 : ℝ) * ∑ l, c l * V l s)
      (iST.add iP) (iSU.sub (iSV.const_mul _)),
    integral_add (f := fun s : sphere (0 : Ed 3) 1 => ∑ i, T i s)
      (g := fun s : sphere (0 : Ed 3) 1 => angPhi c Y h D s) iST iP,
    integral_sub (f := fun s : sphere (0 : Ed 3) 1 => ∑ l, c l * U l s)
      (g := fun s : sphere (0 : Ed 3) 1 => ((D : ℕ) + 2 : ℝ) * ∑ l, c l * V l s)
      iSU (iSV.const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => iT i,
    integral_finsetSum _ fun l _ => iU l, integral_finsetSum _ fun l _ => iV l,
    integral_sphere_ibp hh hY c]
  have eT' : ∀ i, ∫ s, T i s ∂sphMeas = 0 := fun i => by simpa [T] using eT i
  have eU' : ∀ l, ∫ s, c l * U l s ∂sphMeas = 0 := fun l => by
    rw [integral_const_mul]; simp [U, hdef, eU l]
  have eV' : ∀ l, ∫ s, c l * V l s ∂sphMeas = 0 := fun l => by
    rw [integral_const_mul]; simp [V, hdef, eV l]
  simp [eT', eU', eV']

/-- **Duality on one fibre sphere.** If the modes `j`, `j + 2` of `r` and of every `∂ₓᵢ r` vanish on
the sphere `|ξ| = ρ` over `x`, then `X r ⟂ Y` there for `Y` harmonic of degree `j + 1`. -/
theorem integral_geoX_sphere_eq_zero {μ : Ed 3 → ℝ} {r : Phase 3 → ℝ} (hr : ContDiff ℝ 2 r)
    {j : ℕ} (x : Ed 3) {ρ : ℝ}
    (h0 : sphProjPoly j (fun η => r (x, ρ • η)) = 0)
    (h2 : sphProjPoly (j + 2) (fun η => r (x, ρ • η)) = 0)
    (hd0 : ∀ i, sphProjPoly j (fun η => dd (ex i) r (x, ρ • η)) = 0)
    (hd2 : ∀ i, sphProjPoly (j + 2) (fun η => dd (ex i) r (x, ρ • η)) = 0)
    {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly (j + 1)) :
    ∫ s, geoX μ r (x, ρ • (s : Ed 3)) * evalE Y s ∂sphMeas = 0 := by
  have hdc : ∀ i, Continuous (dd (ex i) r) := fun i =>
    (hr.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : Continuous fun η : Ed 3 => r (x, ρ • η) := continuous_fibre_slice hr.continuous x ρ
  exact integral_geoX_sphere_core hr x ρ (mem_harmonicPoly.mp hY).1
    (fun i => integral_mul_X_mul_eq_zero (continuous_fibre_slice (hdc i) x ρ) (hd0 i) (hd2 i) hY i)
    (fun l => integral_mul_pderiv_eq_zero hc h0 hY l)
    (fun l => integral_mul_X_mul_eq_zero hc h0 h2 hY l)

/-- **Duality in degree `0`.** If mode `1` of `r` and of every `∂ₓᵢ r` vanishes on the sphere, then
`X r ⟂ Y` there for `Y` constant. -/
theorem integral_geoX_sphere_eq_zero_zero {μ : Ed 3 → ℝ} {r : Phase 3 → ℝ} (hr : ContDiff ℝ 2 r)
    (x : Ed 3) {ρ : ℝ}
    (h1 : sphProjPoly 1 (fun η => r (x, ρ • η)) = 0)
    (hd1 : ∀ i, sphProjPoly 1 (fun η => dd (ex i) r (x, ρ • η)) = 0)
    {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly 0) :
    ∫ s, geoX μ r (x, ρ • (s : Ed 3)) * evalE Y s ∂sphMeas = 0 := by
  have hdc : ∀ i, Continuous (dd (ex i) r) := fun i =>
    (hr.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : Continuous fun η : Ed 3 => r (x, ρ • η) := continuous_fibre_slice hr.continuous x ρ
  have hY0 := (mem_harmonicPoly.mp hY).1
  have hXY : ∀ i, X i * Y ∈ harmonicPoly 1 := fun i => by
    have hh : (X i * Y).IsHomogeneous 1 := by
      simpa using (isHomogeneous_X ℝ i).mul hY0
    exact mem_harmonicPoly_of hh (polyLap_eq_zero_of_lt_two (by norm_num) hh)
  refine integral_geoX_sphere_core hr x ρ hY0
    (fun i => integral_mul_eq_zero_of_sphProjPoly (continuous_fibre_slice (hdc i) x ρ) (hd1 i)
      (hXY i))
    (fun l => by simp [pderiv_eq_zero_of_isHomogeneous_zero hY0 l, evalE])
    (fun l => integral_mul_eq_zero_of_sphProjPoly hc h1 (hXY l))

lemma sphProjPoly_sub (k : ℕ) {h h' : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (hm' : MemLp (fun s : sphere (0 : Ed 3) 1 => h' s) 2 sphMeas) :
    sphProjPoly k (h - h') = sphProjPoly k h - sphProjPoly k h' := by
  have e : h - h' = h + (-1 : ℝ) • h' := by funext; simp [sub_eq_add_neg]
  rw [e, sphProjPoly_add k hm (by exact hm'.const_smul (-1 : ℝ)), sphProjPoly_smul]
  simp [sub_eq_add_neg]

/-- A function whose sphere projections of degree `k` vanish for every radius `ρ > 0`, and which
vanishes at `ξ = 0`, has vanishing mode `k`. -/
lemma fibreProj_eq_zero_of_sphProjPoly {k : ℕ} {w : Phase 3 → ℝ}
    (hw : ∀ (x : Ed 3) (ρ : ℝ), 0 < ρ → sphProjPoly k (fun η => w (x, ρ • η)) = 0)
    (hw0 : ∀ x, w (x, 0) = 0)
    (p : Phase 3) : fibreProj k w p = 0 := by
  by_cases hp : p.2 = 0
  · simp [fibreProj, hp, hw0]
  · rw [fibreProj_of_ne hp, sphProj, hw p.1 ‖p.2‖ (norm_pos_iff.mpr hp)]
    simp [evalE]

/-- **Mode `j + 1` of `X r` vanishes when the modes `j`, `j + 2` of `r` do.** -/
theorem fibreProj_geoX_eq_zero {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {r : Phase 3 → ℝ}
    (hr : ContDiff ℝ 2 r) {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → r (x, ξ) = 0) {j : ℕ}
    (h0 : ∀ p, fibreProj j r p = 0) (h2 : ∀ p, fibreProj (j + 2) r p = 0) (p : Phase 3) :
    fibreProj (j + 1) (geoX μ r) p = 0 := by
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have hd : ∀ k, (∀ p, fibreProj k r p = 0) → ∀ i q, fibreProj k (dd (ex i) r) q = 0 := by
    intro k hk i q
    rw [← dd_ex_fibreProj hr1 ha hz k i q]
    have : fibreProj k r = fun _ => 0 := funext hk
    simp [this, dd]
  by_cases hp : p.2 = 0
  · simp [fibreProj, hp]
  rw [fibreProj_eq_sum_sphCoef (j + 1) (contDiff_geoX hμ hr).continuous hp]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hρ : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  rw [sphCoef]
  rw [integral_geoX_sphere_eq_zero hr p.1 (sphProjPoly_eq_zero_of_fibreProj h0 p.1 hρ)
    (sphProjPoly_eq_zero_of_fibreProj h2 p.1 hρ)
    (fun i => sphProjPoly_eq_zero_of_fibreProj (hd j h0 i) p.1 hρ)
    (fun i => sphProjPoly_eq_zero_of_fibreProj (hd (j + 2) h2 i) p.1 hρ) (harmBasis_mem _ b),
    zero_mul]

/-! ### `ModeSplitX` for `fibreProj` -/

-- the proof elaborates many `fibreProj`/`geoX` rewrites in one declaration
set_option maxHeartbeats 1000000 in
/-- **`X` shifts modes by one.** For `μ ∈ C²`, mode `j + 1` of `X u` is `X₊ u_j + X₋ u_{j+2}`. -/
theorem modeSplitX_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3)) :
    ModeSplitX μ fibreProj Ω := by
  intro u hA j p _
  obtain ⟨hu3, -, -, a, ha, hz⟩ := hA
  have hu : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  obtain ⟨uj, huj⟩ : ∃ f, f = fibreProj j u := ⟨_, rfl⟩
  obtain ⟨uj2, huj2⟩ : ∃ f, f = fibreProj (j + 2) u := ⟨_, rfl⟩
  have hj : ContDiff ℝ 2 uj := by rw [huj]; exact contDiff_fibreProj hu ha hz j
  have hj2 : ContDiff ℝ 2 uj2 := by rw [huj2]; exact contDiff_fibreProj hu ha hz (j + 2)
  obtain ⟨r, hrdef⟩ : ∃ f : Phase 3 → ℝ, f = fun q => u q - uj q - uj2 q := ⟨_, rfl⟩
  have hr : ContDiff ℝ 2 r := by rw [hrdef]; exact (hu.sub hj).sub hj2
  have hzj := fibreProj_annulus hz j
  have hzj2 := fibreProj_annulus hz (j + 2)
  have hrz : ∀ x ξ, ‖ξ‖ < a → r (x, ξ) = 0 := fun x ξ hξ => by
    rw [hrdef]; simp only; rw [hz x ξ hξ, huj, huj2, hzj x ξ hξ, hzj2 x ξ hξ]; ring
  have hr0 : ∀ x, r (x, 0) = 0 := fun x => hrz x 0 (by simpa using ha)
  have hmode : ∀ k, (k = j ∨ k = j + 2) → ∀ q, fibreProj k r q = 0 := by
    intro k hk
    refine fibreProj_eq_zero_of_sphProjPoly (fun x ρ hρ => ?_) hr0
    have hm : ∀ w : Phase 3 → ℝ, Continuous w →
        MemLp (fun s : sphere (0 : Ed 3) 1 => (fun η => w (x, ρ • η)) s) 2 sphMeas :=
      fun w hw => memLp_fibre hw x ρ
    have e : (fun η => r (x, ρ • η)) = ((fun η => u (x, ρ • η)) - fun η => uj (x, ρ • η)) -
        fun η => uj2 (x, ρ • η) := by funext; simp [hrdef]
    rw [huj, huj2] at e
    rw [huj] at hj; rw [huj2] at hj2
    rw [e, sphProjPoly_sub k ((hm u hu.continuous).sub (hm _ hj.continuous)) (hm _ hj2.continuous),
      sphProjPoly_sub k (hm u hu.continuous) (hm _ hj.continuous),
      sphProjPoly_fibreProj k j u x hρ, sphProjPoly_fibreProj k (j + 2) u x hρ]
    rcases hk with rfl | rfl
    · simp
    · simp
  have hsplit : ∀ q, geoX μ u q = geoX μ uj q + geoX μ uj2 q + geoX μ r q := by
    intro q
    have d1 : DifferentiableAt ℝ uj q := hj.differentiable two_ne_zero q
    have d2 : DifferentiableAt ℝ uj2 q := hj2.differentiable two_ne_zero q
    have d3 : DifferentiableAt ℝ r q := hr.differentiable two_ne_zero q
    have d12 : DifferentiableAt ℝ (fun q => uj q + uj2 q) q := d1.fun_add d2
    have e : u = fun q => (fun q => uj q + uj2 q) q + r q := by funext q; simp [hrdef]
    rw [e, geoX_add d12 d3, geoX_add d1 d2]
  have hc : ∀ f : Phase 3 → ℝ, ContDiff ℝ 2 f → Continuous (geoX μ f) :=
    fun f hf => (contDiff_geoX hμ hf).continuous
  have hfun : geoX μ u = (geoX μ uj + geoX μ uj2) + geoX μ r := funext hsplit
  rw [modeXplus, modeXminus, show j + 2 - 1 = j + 1 by omega, ← huj, ← huj2, hfun,
    fibreProj_add _ ((hc _ hj).add (hc _ hj2)) (hc _ hr),
    fibreProj_add _ (hc _ hj) (hc _ hj2),
    fibreProj_geoX_eq_zero hμ hr ha hrz (hmode j (Or.inl rfl)) (hmode (j + 2) (Or.inr rfl)) p]
  ring

/-! ### The pointwise split `X u_k = X₊ u_k + X₋ u_k` -/

/-- **Mode `0` of `X r` vanishes when mode `1` of `r` does.** -/
theorem fibreProj_zero_geoX_eq_zero {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {r : Phase 3 → ℝ}
    (hr : ContDiff ℝ 2 r) {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → r (x, ξ) = 0)
    (h1 : ∀ p, fibreProj 1 r p = 0) (p : Phase 3) : fibreProj 0 (geoX μ r) p = 0 := by
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have hd : ∀ i q, fibreProj 1 (dd (ex i) r) q = 0 := by
    intro i q
    rw [← dd_ex_fibreProj hr1 ha hz 1 i q]
    have : fibreProj 1 r = fun _ => 0 := funext h1
    simp [this, dd]
  by_cases hp : p.2 = 0
  · have := geoX_eq_zero_of_annulus μ hz p.1 0 (by simpa using ha)
    simp [fibreProj, hp, this]
  rw [fibreProj_eq_sum_sphCoef 0 (contDiff_geoX hμ hr).continuous hp]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hρ : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  rw [sphCoef]
  rw [integral_geoX_sphere_eq_zero_zero hr p.1 (sphProjPoly_eq_zero_of_fibreProj h1 p.1 hρ)
    (fun i => sphProjPoly_eq_zero_of_fibreProj (hd i) p.1 hρ) (harmBasis_mem _ b), zero_mul]

/-- Two continuous functions with the same spherical-harmonic projections in every degree agree on
the unit sphere. -/
lemma eq_on_sphere_of_sphProjPoly {h h' : Ed 3 → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (he : ∀ m, sphProjPoly m h = sphProjPoly m h') (s : sphere (0 : Ed 3) 1) : h s = h' s := by
  have hm := memLp_of_continuousOn hh.continuousOn
  have hm' := memLp_of_continuousOn hh'.continuousOn
  have hz : ∀ m, sphProjPoly m (h - h') = 0 := fun m => by
    rw [sphProjPoly_sub m hm hm', he, sub_self]
  have ht : toL2 (h - h') = 0 := by
    rw [toL2_eq_sum_of_sphProjPoly_eq_zero (m := 0) (fun k _ => hz k)]
    simp [hz]
  have hae := coeFn_toL2 (h := h - h') (memLp_of_continuousOn (hh.sub hh').continuousOn)
  rw [ht] at hae
  have h0 : (fun s : sphere (0 : Ed 3) 1 => (h - h') s) =ᵐ[sphMeas] fun _ => (0 : ℝ) :=
    hae.symm.trans (Lp.coeFn_zero _ _ _)
  have hc : Continuous fun s : sphere (0 : Ed 3) 1 => (h - h') s :=
    (hh.sub hh').comp continuous_subtype_val
  have := congrFun ((hc.ae_eq_iff_eq sphMeas continuous_const).mp h0) s
  simpa [sub_eq_zero] using this

/-- **`X` maps mode `k` into modes `k ± 1`, pointwise.** For `μ ∈ C²`, `u ∈ C²` vanishing near
`ξ = 0` and `k ≥ 1`, `X u_k = (X u_k)_{k+1} + (X u_k)_{k-1}` everywhere (PSU (3.1) for one mode). -/
theorem geoX_fibreProj_eq_add {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) {k : ℕ}
    (hk : 1 ≤ k) (p : Phase 3) :
    geoX μ (fibreProj k u) p = fibreProj (k + 1) (geoX μ (fibreProj k u)) p +
      fibreProj (k - 1) (geoX μ (fibreProj k u)) p := by
  obtain ⟨w, hwdef⟩ : ∃ f, f = fibreProj k u := ⟨_, rfl⟩
  rw [← hwdef]
  have hw : ContDiff ℝ 2 w := by rw [hwdef]; exact contDiff_fibreProj hu ha hz k
  have hwz : ∀ x ξ, ‖ξ‖ < a → w (x, ξ) = 0 := by rw [hwdef]; exact fibreProj_annulus hz k
  have hmw : ∀ m, m ≠ k → ∀ q, fibreProj m w q = 0 := by
    intro m hm
    refine fibreProj_eq_zero_of_sphProjPoly (fun x ρ hρ => ?_)
      (fun x => hwz x 0 (by simpa using ha))
    rw [hwdef, sphProjPoly_fibreProj m k u x hρ, if_neg hm]
  obtain ⟨g, hgdef⟩ : ∃ f, f = geoX μ w := ⟨_, rfl⟩
  rw [← hgdef]
  have hgc : Continuous g := by rw [hgdef]; exact (contDiff_geoX hμ hw).continuous
  have hgz : ∀ x ξ, ‖ξ‖ < a → g (x, ξ) = 0 := by
    rw [hgdef]; exact geoX_eq_zero_of_annulus μ hwz
  have hmg : ∀ m, m ≠ k + 1 → m ≠ k - 1 → ∀ q, fibreProj m g q = 0 := by
    intro m h1 h2 q
    rw [hgdef]
    rcases m with _ | j
    · exact fibreProj_zero_geoX_eq_zero hμ hw ha hwz (hmw 1 (by omega)) q
    · exact fibreProj_geoX_eq_zero hμ hw ha hwz (hmw j (by omega)) (hmw (j + 2) (by omega)) q
  by_cases hp : p.2 = 0
  · have e : p = (p.1, p.2) := rfl
    rw [e, hgz p.1 p.2 (by simpa [hp] using ha),
      fibreProj_annulus hgz _ p.1 p.2 (by simpa [hp] using ha),
      fibreProj_annulus hgz _ p.1 p.2 (by simpa [hp] using ha), add_zero]
  have hρ : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
  set ρ := ‖p.2‖
  have hsl : ∀ f : Phase 3 → ℝ, Continuous f → Continuous fun η : Ed 3 => f (p.1, ρ • η) :=
    fun f hf => continuous_fibre_slice hf p.1 ρ
  have hA : Continuous (fibreProj (k + 1) g) :=
    (contDiff_fibreProj (n := 0) (contDiff_zero.mpr hgc) ha hgz _).continuous
  have hB : Continuous (fibreProj (k - 1) g) :=
    (contDiff_fibreProj (n := 0) (contDiff_zero.mpr hgc) ha hgz _).continuous
  have hs : ρ⁻¹ • p.2 ∈ sphere (0 : Ed 3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']
  have key := eq_on_sphere_of_sphProjPoly (hsl g hgc)
    ((hsl _ hA).add (hsl _ hB)) (fun m => ?_) ⟨_, hs⟩
  · have e : p = (p.1, ρ • (ρ⁻¹ • p.2)) := by
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [e]
    simpa using key
  have hmA := memLp_of_continuousOn (hsl _ hA).continuousOn
  have hmB := memLp_of_continuousOn (hsl _ hB).continuousOn
  rw [show ((fun η : Ed 3 => fibreProj (k + 1) g (p.1, ρ • η)) +
      fun η => fibreProj (k - 1) g (p.1, ρ • η)) =
      (fun η : Ed 3 => fibreProj (k + 1) g (p.1, ρ • η)) +
      (fun η => fibreProj (k - 1) g (p.1, ρ • η)) from rfl,
    sphProjPoly_add m hmA hmB, sphProjPoly_fibreProj m (k + 1) g p.1 hρ,
    sphProjPoly_fibreProj m (k - 1) g p.1 hρ]
  by_cases h1 : m = k + 1
  · subst h1; rw [if_pos rfl, if_neg (by omega), add_zero]
  by_cases h2 : m = k - 1
  · subst h2; rw [if_neg h1, if_pos rfl, zero_add]
  rw [if_neg h1, if_neg h2, add_zero, sphProjPoly_eq_zero_of_fibreProj (hmg m h1 h2) p.1 hρ]

/-! ### Regularity and eigen facts for one mode (inputs of the mode estimate) -/

/-- `X` loses one derivative: `μ, u ∈ C³ ⇒ X u ∈ C²`. -/
lemma contDiff_geoX_three {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 3 u) : ContDiff ℝ 2 (geoX μ u) := by
  have h1 : ∀ e, ContDiff ℝ 2 (fun p => dd e u p) := fun e =>
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have h2 : ∀ j, ContDiff ℝ 2 (fun p : Phase 3 => dμ μ j p.1) := fun j =>
    ((hμ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).comp contDiff_fst
  have h3 : ContDiff ℝ 2 (fun p : Phase 3 => μ p.1) := (hμ.of_le (by norm_num)).comp contDiff_fst
  have h1' := h1; have h2' := h2
  unfold geoX sprayZ nsq dotμ; simp only [Fin.sum_univ_three]
  exact (ContDiff.exp h3.neg).mul (by fun_prop)

/-- **Mode facts for the mode estimate.** For `μ ∈ C³` and `u` Pestov-admissible (class `C³`), and
`k ≥ 1`: `u_k ∈ C³` with compact support, vanishing over `∂Ω`, a vertical eigenfunction of
eigenvalue
`k(k+1)`; `X₊u_k = (X u_k)_{k+1}` and `X₋u_k = (X u_k)_{k-1}` are `C²` with compact support and
eigenvalues `(k+1)(k+2)`, `(k-1)k`; and `X u_k = X₊u_k + X₋u_k` everywhere. -/
theorem mode_inputs_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 3 μ) {Ω : Set (Ed 3)}
    {u : Phase 3 → ℝ} (hA : PestovAdmissible Ω u) {k : ℕ} (hk : 1 ≤ k) :
    ContDiff ℝ 3 (fibreProj k u) ∧ HasCompactSupport (fibreProj k u) ∧
    (∀ x ∈ frontier Ω, ∀ ξ, fibreProj k u (x, ξ) = 0) ∧
    (∀ p, divV (vgrad (fibreProj k u)) p = -((k : ℝ) * (k + 1)) * nsq p.2 * fibreProj k u p) ∧
    ContDiff ℝ 2 (modeXplus μ fibreProj k u) ∧ ContDiff ℝ 2 (modeXminus μ fibreProj k u) ∧
    HasCompactSupport (modeXplus μ fibreProj k u) ∧
    HasCompactSupport (modeXminus μ fibreProj k u) ∧
    (∀ p, divV (vgrad (modeXplus μ fibreProj k u)) p =
      -(((k : ℝ) + 1) * (k + 2)) * nsq p.2 * modeXplus μ fibreProj k u p) ∧
    (∀ p, divV (vgrad (modeXminus μ fibreProj k u)) p =
      -(((k : ℝ) - 1) * k) * nsq p.2 * modeXminus μ fibreProj k u p) ∧
    ∀ p, geoX μ (fibreProj k u) p = modeXplus μ fibreProj k u p + modeXminus μ fibreProj k u p := by
  obtain ⟨hu3, hc, hb, a, ha, hz⟩ := hA
  have hu : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  have hw3 : ContDiff ℝ 3 (fibreProj k u) := contDiff_fibreProj hu3 ha hz k
  have hwz := fibreProj_annulus hz k
  have hg : ContDiff ℝ 2 (geoX μ (fibreProj k u)) := contDiff_geoX_three hμ hw3
  have hgz := geoX_eq_zero_of_annulus μ hwz
  have hg1 : ContDiff ℝ 1 (geoX μ (fibreProj k u)) := hg.of_le (by norm_num)
  have hgc : HasCompactSupport (geoX μ (fibreProj k u)) :=
    hasCompactSupport_geoX μ (hasCompactSupport_fibreProj hc k)
  refine ⟨hw3, hasCompactSupport_fibreProj hc k, ?_, divV_vgrad_fibreProj (hu.of_le (by norm_num))
    ha hz k, contDiff_fibreProj hg ha hgz _, contDiff_fibreProj hg ha hgz _,
    hasCompactSupport_fibreProj hgc _, hasCompactSupport_fibreProj hgc _, fun p => ?_, fun p => ?_,
    geoX_fibreProj_eq_add (hμ.of_le (by norm_num)) hu ha hz hk⟩
  · intro x hx ξ
    exact fibreProj_eq_zero_of_sphere k (p := (x, ξ)) fun s _ => hb x hx _
  · rw [modeXplus, divV_vgrad_fibreProj hg1 ha hgz (k + 1) p]
    push_cast; ring
  · rw [modeXminus, divV_vgrad_fibreProj hg1 ha hgz (k - 1) p, Nat.cast_sub hk]
    push_cast; ring

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
