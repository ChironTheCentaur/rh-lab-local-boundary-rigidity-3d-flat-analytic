/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsRegular3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsEigen3D

/-!
# Decay of the modes `X₊ u_k` (AH84 rung 5, piece H4b)

`modeDecay_fibreProj : ModeDecay μ fibreProj Ω` for `μ ∈ C²`.

Route: with `v_k = fibreProj k u`,
* Bessel on every fibre sphere, integrated in polar coordinates:
  `‖X₊ v_k‖² ≤ ‖X v_k‖²` and `Σ_k ‖(∂ₓ u)_k‖² ≤ ‖∂ₓ u‖²` (weights constant on fibre spheres);
* `X v = e^{-μ} (Σᵢ ξᵢ ∂_{xᵢ} v + ∇μ · ∇ᵥ v)` with `∇ᵥ = vgrad`, so
  `(X v)² ≤ 2 e^{-2μ} (|ξ|² |∂ₓ v|² + |∇μ|² |∇ᵥ v|²)`;
* `∂ₓ` commutes with the modes, and the vertical eigen relation
  `divV (vgrad v_k) = −k(k+1) |ξ|² v_k` with a vertical integration by parts gives
  `Σ_k ‖∇ᵥ v_k‖² ≤ ‖∇ᵥ u‖²`;
* so `Σ_k ‖X₊ v_k‖² < ∞` and the terms tend to `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

/-! ### Bessel on the sphere -/

lemma inner_toL2_polyL2 {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas)
    (P : MvPolynomial (Fin 3) ℝ) :
    inner ℝ (toL2 h) (polyL2 P) = ∫ s, h s * evalE P s ∂sphMeas := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hm, coeFn_polyL2 P] with s h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial]; ring

lemma inner_toL2_self {h : Ed 3 → ℝ} (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    inner ℝ (toL2 h) (toL2 h) = ∫ s, h s ^ 2 ∂sphMeas := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hm] with s h1
  simp only [h1, RCLike.inner_apply, conj_trivial]; ring

lemma integral_sphProj_sq (k : ℕ) (h : Ed 3 → ℝ) :
    ∫ s, sphProj k h s ^ 2 ∂sphMeas = ‖(harmL2 k).starProjection (toL2 h)‖ ^ 2 := by
  rw [← polyL2_sphProjPoly, ← real_inner_self_eq_norm_sq, inner_polyL2]
  simp only [sphProj, sq]

/-- **Bessel on the sphere.** -/
lemma sum_integral_sphProj_sq_le (s : Finset ℕ) {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    ∑ k ∈ s, ∫ t, sphProj k h t ^ 2 ∂sphMeas ≤ ∫ t, h t ^ 2 ∂sphMeas := by
  set x := toL2 h
  set P : ℕ → Lp ℝ 2 sphMeas := fun k => (harmL2 k).starProjection x
  have hP : ∀ k, P k ∈ harmL2 k := fun k => Submodule.starProjection_apply_mem _ _
  set y := ∑ k ∈ s, P k
  have hy : ‖y‖ ^ 2 = ∑ k ∈ s, ‖P k‖ ^ 2 := by
    have := orthogonalFamily_harmL2.norm_sum (fun k => (⟨P k, hP k⟩ : harmL2 k)) s
    simpa using this
  have hxy : inner ℝ x y = ∑ k ∈ s, ‖P k‖ ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : inner ℝ x (P k) = inner ℝ (P k) (P k) := by
      have he : (harmL2 k).starProjection (P k) = P k :=
        Submodule.starProjection_eq_self_iff.mpr (hP k)
      calc inner ℝ x (P k) = inner ℝ x ((harmL2 k).starProjection (P k)) := by rw [he]
        _ = inner ℝ (P k) (P k) := by
          rw [← Submodule.inner_starProjection_left_eq_right]
    rw [h1, real_inner_self_eq_norm_sq]
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsum : ∑ k ∈ s, ‖P k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hy] at hxy ⊢
    rw [hxy] at hcs
    nlinarith [norm_nonneg x, norm_nonneg y]
  simp only [integral_sphProj_sq]
  rw [← inner_toL2_self hm, real_inner_self_eq_norm_sq]
  exact hsum


lemma norm_smul_sphere {r : ℝ} (hr : 0 < r) (s : sphere (0 : Ed 3) 1) : ‖r • (s : Ed 3)‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.mp s.2, mul_one, Real.norm_of_nonneg hr.le]

lemma fibreProj_smul_sphere (k : ℕ) (h : Phase 3 → ℝ) (x : Ed 3) {r : ℝ} (hr : 0 < r)
    (s : sphere (0 : Ed 3) 1) :
    fibreProj k h (x, r • (s : Ed 3)) = sphProj k (fun η => h (x, r • η)) s := by
  have hn := norm_smul_sphere hr s
  have hne : r • (s : Ed 3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hr.ne hn
  rw [fibreProj_of_ne (p := (x, r • (s : Ed 3))) hne]
  simp only [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma continuous_fibreProj {h : Phase 3 → ℝ} (hh : Continuous h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) (k : ℕ) : Continuous (fibreProj k h) :=
  (contDiff_fibreProj (n := 0) (contDiff_zero.mpr hh) ha hz k).continuous


/-- The polar integrand `(s, r) ↦ G (r s)`. -/
def polarFn (G : Ed 3 → ℝ) (p : sphere (0 : Ed 3) 1 × Ioi (0 : ℝ)) : ℝ := G (p.2.1 • (p.1 : Ed 3))

lemma polarFn_comp (G : Ed 3 → ℝ) (x : ({(0 : Ed 3)}ᶜ : Set (Ed 3))) :
    polarFn G (homeomorphUnitSphereProd (Ed 3) x) = G x := by
  have hx : (x : Ed 3) ≠ 0 := x.2
  have hn : ‖(x : Ed 3)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [polarFn, homeomorphUnitSphereProd_apply_fst_coe,
    homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma measurePreserving_polar :
    MeasurePreserving (homeomorphUnitSphereProd (Ed 3)) ((volume : Measure (Ed 3)).comap (↑))
      (sphMeas.prod (Measure.volumeIoiPow 2)) := by
  have := (volume : Measure (Ed 3)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_Ed3] at this
  exact this

lemma integrable_polarFn {G : Ed 3 → ℝ} (hG : Integrable G) :
    Integrable (polarFn G) (sphMeas.prod (Measure.volumeIoiPow 2)) := by
  have hmp := measurePreserving_polar
  rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
  have : polarFn G ∘ homeomorphUnitSphereProd (Ed 3) = G ∘ (↑) := funext fun x => polarFn_comp G x
  rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  exact hG.integrableOn

/-- **Fibre polar coordinates.** `∫_{ℝ³} G = ∫_{r > 0} r² ∫_{S²} G (r s) dσ dr`. -/
lemma integral_eq_polar {G : Ed 3 → ℝ} (hG : Integrable G) :
    ∫ ξ, G ξ = ∫ r, (∫ s, G (r.1 • (s : Ed 3)) ∂sphMeas) ∂(Measure.volumeIoiPow 2) := by
  have hmp := measurePreserving_polar
  calc ∫ ξ, G ξ
      = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), G x ∂((volume : Measure (Ed 3)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
    _ = ∫ x : ({(0 : Ed 3)}ᶜ : Set (Ed 3)), polarFn G (homeomorphUnitSphereProd (Ed 3) x)
          ∂((volume : Measure (Ed 3)).comap (↑)) := by simp only [polarFn_comp]
    _ = ∫ p, polarFn G p ∂(sphMeas.prod (Measure.volumeIoiPow 2)) :=
        hmp.integral_comp (Homeomorph.measurableEmbedding _) _
    _ = _ := integral_prod_symm _ (integrable_polarFn hG)

lemma integrable_polar_outer {G : Ed 3 → ℝ} (hG : Integrable G) :
    Integrable (fun r : Ioi (0 : ℝ) => ∫ s, G (r.1 • (s : Ed 3)) ∂sphMeas)
      (Measure.volumeIoiPow 2) :=
  (integrable_polarFn hG).integral_prod_right

/-- Comparison in polar coordinates. -/
lemma integral_le_of_sphere {G H : Ed 3 → ℝ} (hG : Integrable G) (hH : Integrable H)
    (h : ∀ r : ℝ, 0 < r → ∫ s, G (r • (s : Ed 3)) ∂sphMeas ≤ ∫ s, H (r • (s : Ed 3)) ∂sphMeas) :
    ∫ ξ, G ξ ≤ ∫ ξ, H ξ := by
  rw [integral_eq_polar hG, integral_eq_polar hH]
  exact integral_mono (integrable_polar_outer hG) (integrable_polar_outer hH) fun r => h r.1 r.2

lemma integral_eq_of_sphere {G H : Ed 3 → ℝ} (hG : Integrable G) (hH : Integrable H)
    (h : ∀ r : ℝ, 0 < r → ∫ s, G (r • (s : Ed 3)) ∂sphMeas = ∫ s, H (r • (s : Ed 3)) ∂sphMeas) :
    ∫ ξ, G ξ = ∫ ξ, H ξ :=
  le_antisymm (integral_le_of_sphere hG hH fun r hr => (h r hr).le)
    (integral_le_of_sphere hH hG fun r hr => (h r hr).ge)

/-- Slices of a continuous compactly supported function on phase space. -/
lemma integrable_slice {F : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (x : Ed 3) :
    Integrable fun ξ : Ed 3 => F (x, ξ) := by
  refine (hF.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hFc.isCompact.image continuous_snd) fun ξ hξ => ?_
  by_contra hne
  exact hξ ⟨(x, ξ), subset_tsupport _ hne, rfl⟩

/-- **Comparison on phase space through fibre spheres.** -/
lemma integral_phase_le {F G : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ x : Ed 3, ∀ r : ℝ, 0 < r →
      ∫ s, F (x, r • (s : Ed 3)) ∂sphMeas ≤ ∫ s, G (x, r • (s : Ed 3)) ∂sphMeas) :
    ∫ q, F q ≤ ∫ q, G q := by
  have hFi : Integrable F (volume.prod volume) := hF.integrable_of_hasCompactSupport hFc
  have hGi : Integrable G (volume.prod volume) := hG.integrable_of_hasCompactSupport hGc
  rw [Measure.volume_eq_prod, integral_prod _ hFi, integral_prod _ hGi]
  exact integral_mono hFi.integral_prod_left hGi.integral_prod_left fun x =>
    integral_le_of_sphere (integrable_slice hF hFc x) (integrable_slice hG hGc x) (h x)

lemma integral_phase_eq {F G : Phase 3 → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ x : Ed 3, ∀ r : ℝ, 0 < r →
      ∫ s, F (x, r • (s : Ed 3)) ∂sphMeas = ∫ s, G (x, r • (s : Ed 3)) ∂sphMeas) :
    ∫ q, F q = ∫ q, G q :=
  le_antisymm (integral_phase_le hF hFc hG hGc fun x r hr => (h x r hr).le)
    (integral_phase_le hG hGc hF hFc fun x r hr => (h x r hr).ge)



/-! ### Weighted Bessel on phase space -/

lemma integral_mul_sphProj {k : ℕ} {h : Ed 3 → ℝ}
    (hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas) :
    ∫ s, h s * sphProj k h s ∂sphMeas = ∫ s, sphProj k h s ^ 2 ∂sphMeas := by
  rw [integral_sphProj_sq, sphProj, ← inner_toL2_polyL2 hm, polyL2_sphProjPoly,
    ← real_inner_self_eq_norm_sq]
  have hP := Submodule.starProjection_apply_mem (harmL2 k) (toL2 h)
  have he : (harmL2 k).starProjection ((harmL2 k).starProjection (toL2 h)) =
      (harmL2 k).starProjection (toL2 h) := Submodule.starProjection_eq_self_iff.mpr hP
  conv_lhs => rw [← he]
  rw [← Submodule.inner_starProjection_left_eq_right]

variable {ω : Ed 3 → ℝ} {φ : ℝ → ℝ}

lemma hasCompactSupport_mul_sq {f g : Phase 3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun q => f q * g q ^ 2 :=
  hg.mono fun q hq h0 => hq (by simp [h0])

lemma memLp_sphere_slice {h : Phase 3 → ℝ} (hh : Continuous h) (x : Ed 3) (r : ℝ) :
    MemLp (fun s : sphere (0 : Ed 3) 1 => (fun η => h (x, r • η)) s) 2 sphMeas :=
  memLp_fibre hh x r

lemma integrable_sphere {g : Ed 3 → ℝ} (hg : Continuous g) :
    Integrable (fun s : sphere (0 : Ed 3) 1 => g s) sphMeas :=
  (ContinuousMap.memLp (μ := sphMeas) (p := 1) ℝ ⟨fun s => g s, by fun_prop⟩).integrable le_rfl

/-- **Weighted Bessel inequality.** For `h` continuous, compactly supported, vanishing for
`‖ξ‖ < a`, and a weight `ω(x) φ(|ξ|) ≥ 0` constant on fibre spheres,
`Σ_{k ∈ s} ∫ ω φ (fibreProj k h)² ≤ ∫ ω φ h²`. -/
theorem sum_integral_weight_fibreProj_sq_le (hω : Continuous ω) (hω0 : ∀ x, 0 ≤ ω x)
    (hφ : Continuous φ) (hφ0 : ∀ r, 0 ≤ φ r) (s : Finset ℕ) {h : Phase 3 → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∑ k ∈ s, ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 ≤ ∫ q, ω q.1 * φ ‖q.2‖ * h q ^ 2 := by
  have hc : ∀ k, Continuous (fibreProj k h) := continuous_fibreProj hh ha hz
  have hcs : ∀ k, HasCompactSupport (fibreProj k h) := hasCompactSupport_fibreProj hhc
  have hW : Continuous fun q : Phase 3 => ω q.1 * φ ‖q.2‖ := by fun_prop
  have hint : ∀ k ∈ s, Integrable fun q : Phase 3 => ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 :=
    fun k _ => (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_sq (hcs k))
  rw [← integral_finsetSum s hint]
  refine integral_phase_le (by fun_prop) ?_ (by fun_prop) ?_ fun x r hr => ?_
  · have := HasCompactSupport.finset_sum (s := s) fun k _ =>
      hasCompactSupport_mul_sq (f := fun q : Phase 3 => ω q.1 * φ ‖q.2‖) (hcs k)
    convert this using 1; ext q; simp [Finset.sum_apply]
  · exact hasCompactSupport_mul_sq hhc
  · have hsl := memLp_sphere_slice hh x r
    have e1 : ∀ t : sphere (0 : Ed 3) 1, (∑ k ∈ s, ω (x, r • (t : Ed 3)).1 *
        φ ‖(x, r • (t : Ed 3)).2‖ * fibreProj k h (x, r • (t : Ed 3)) ^ 2) =
        ω x * φ r * ∑ k ∈ s, sphProj k (fun η => h (x, r • η)) t ^ 2 := by
      intro t
      simp only [norm_smul_sphere hr t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [fibreProj_smul_sphere k h x hr t]
    have e2 : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
        h (x, r • (t : Ed 3)) ^ 2 = ω x * φ r * (fun η => h (x, r • η)) t ^ 2 := by
      intro t; simp only [norm_smul_sphere hr t]
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω0 x) (hφ0 r))
    rw [integral_finsetSum s fun k _ => integrable_sphere (g := fun η => sphProj k _ η ^ 2)
      ((continuous_evalE _).pow 2)]
    exact sum_integral_sphProj_sq_le s hsl


lemma hasCompactSupport_mul_mul {f g g' : Phase 3 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun q => f q * g q * g' q :=
  hg.mono fun q hq h0 => hq (by simp [h0])

/-- `∫ ω φ · h · fibreProj k h = ∫ ω φ (fibreProj k h)²`. -/
theorem integral_weight_mul_fibreProj (hω : Continuous ω) (hφ : Continuous φ) (k : ℕ)
    {h : Phase 3 → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∫ q, ω q.1 * φ ‖q.2‖ * h q * fibreProj k h q =
      ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj k h q ^ 2 := by
  have hc := continuous_fibreProj hh ha hz k
  refine integral_phase_eq (by fun_prop) (hasCompactSupport_mul_mul hhc) (by fun_prop)
    (hasCompactSupport_mul_sq (hasCompactSupport_fibreProj hhc k)) fun x r hr => ?_
  have e : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
      h (x, r • (t : Ed 3)) * fibreProj k h (x, r • (t : Ed 3)) =
      ω x * φ r * ((fun η => h (x, r • η)) t * sphProj k (fun η => h (x, r • η)) t) := by
    intro t; simp only [norm_smul_sphere hr t, fibreProj_smul_sphere k h x hr t]; ring
  have e' : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
      fibreProj k h (x, r • (t : Ed 3)) ^ 2 =
      ω x * φ r * sphProj k (fun η => h (x, r • η)) t ^ 2 := by
    intro t; simp only [norm_smul_sphere hr t, fibreProj_smul_sphere k h x hr t]
  simp only [e, e']
  rw [integral_const_mul, integral_const_mul]
  exact congrArg _ (integral_mul_sphProj (h := fun η => h (x, r • η)) (memLp_sphere_slice hh x r))

/-- Modes of different degrees are orthogonal for weights constant on fibre spheres. -/
theorem integral_weight_fibreProj_mul_fibreProj (hω : Continuous ω) (hφ : Continuous φ)
    {j k : ℕ} (hjk : j ≠ k) {h : Phase 3 → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h)
    {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → h (x, ξ) = 0) :
    ∫ q, ω q.1 * φ ‖q.2‖ * fibreProj j h q * fibreProj k h q = 0 := by
  have hcj := continuous_fibreProj hh ha hz j
  have hck := continuous_fibreProj hh ha hz k
  have := integral_phase_eq
    (F := fun q => ω q.1 * φ ‖q.2‖ * fibreProj j h q * fibreProj k h q)
    (G := fun _ => (0 : ℝ)) (by fun_prop)
    (hasCompactSupport_mul_mul (hasCompactSupport_fibreProj hhc j)) continuous_const
    HasCompactSupport.zero fun x r hr => by
      have e : ∀ t : sphere (0 : Ed 3) 1, ω (x, r • (t : Ed 3)).1 * φ ‖(x, r • (t : Ed 3)).2‖ *
          fibreProj j h (x, r • (t : Ed 3)) * fibreProj k h (x, r • (t : Ed 3)) =
          ω x * φ r * (sphProj j (fun η => h (x, r • η)) t *
            sphProj k (fun η => h (x, r • η)) t) := by
        intro t
        simp only [norm_smul_sphere hr t, fibreProj_smul_sphere j h x hr t,
          fibreProj_smul_sphere k h x hr t]; ring
      simp only [e]
      rw [integral_const_mul, integral_sphProj_mul_sphProj_eq_zero hjk, mul_zero, integral_zero]
  simpa using this


/-! ### Base derivatives commute with the modes -/

/-- The sphere measure pushed to `Ed 3`. -/
def sphMeasE : Measure (Ed 3) := sphMeas.map (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3))

lemma sphCoef_eq_setIntegral (Y : MvPolynomial (Fin 3) ℝ) (u : Phase 3 → ℝ) (q : Ed 3 × ℝ) :
    sphCoef Y u q = ∫ a in sphere (0 : Ed 3) 1, u (q.1, q.2 • a) * evalE Y a ∂sphMeasE := by
  have hemb : MeasurableEmbedding (fun s : sphere (0 : Ed 3) 1 => (s : Ed 3)) :=
    MeasurableEmbedding.subtype_coe (isClosed_sphere).measurableSet
  have hae : ∀ᵐ a ∂sphMeasE, a ∈ sphere (0 : Ed 3) 1 :=
    (ae_map_iff hemb.measurable.aemeasurable (isClosed_sphere).measurableSet).mpr
      (Eventually.of_forall fun s => s.2)
  rw [Measure.restrict_eq_self_of_ae_mem hae, sphMeasE, hemb.integral_map]
  rfl

instance : IsFiniteMeasure sphMeasE := by unfold sphMeasE; infer_instance

/-- Differentiating a sphere coefficient in the base point. -/
lemma hasDerivAt_sphCoef_line {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u)
    (Y : MvPolynomial (Fin 3) ℝ) (x v : Ed 3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => sphCoef Y u (x + t • v, r))
      (sphCoef Y (fun p => fderiv ℝ u p (v, 0)) (x, r)) 0 := by
  set f : Ed 3 → Ed 3 → ℝ := fun x' a => u (x', r • a) * evalE Y a
  have hf : ContDiff ℝ 1 f.uncurry := by
    have h1 : ContDiff ℝ 1 (fun p : Ed 3 × Ed 3 => u (p.1, r • p.2)) :=
      hu.comp (contDiff_fst.prodMk ((contDiff_const (c := r)).smul contDiff_snd))
    exact h1.mul ((contDiff_evalE Y).comp contDiff_snd)
  have hF := hasFDerivAt_integral_of_contDiffOn (μ := sphMeasE) (f := f) (x₀ := x)
    (u := univ) univ_mem (isCompact_sphere 0 1) (measure_ne_top _ _) subset_rfl hf.contDiffOn
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF' : HasFDerivAt (fun x' => ∫ a in sphere (0 : Ed 3) 1, f x' a ∂sphMeasE)
      (∫ a in sphere (0 : Ed 3) 1, fderiv ℝ (fun x' => f x' a) x ∂sphMeasE) (x + (0 : ℝ) • v) := by
    simpa using hF
  have hc := hF'.comp_hasDerivAt (0 : ℝ) hline
  have heq : (fun t : ℝ => sphCoef Y u (x + t • v, r)) =
      (fun x' => ∫ a in sphere (0 : Ed 3) 1, f x' a ∂sphMeasE) ∘ fun t : ℝ => x + t • v := by
    funext t; simp only [Function.comp, sphCoef_eq_setIntegral, f]
  rw [heq]
  convert hc using 1
  rw [sphCoef_eq_setIntegral, ContinuousLinearMap.integral_apply]
  · refine setIntegral_congr_fun (isClosed_sphere).measurableSet fun a _ => ?_
    simp only [f]
    have hd : HasFDerivAt (fun x' : Ed 3 => u (x', r • a))
        ((fderiv ℝ u (x, r • a)).comp ((ContinuousLinearMap.id ℝ (Ed 3)).prod 0)) x := by
      have := (hu.differentiable one_ne_zero (x, r • a)).hasFDerivAt
      exact this.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))
    rw [(hd.mul_const (evalE Y a)).fderiv]
    simp [mul_comm]
  · have hg : ContDiff ℝ 1 (Function.uncurry fun (a : Ed 3) (x' : Ed 3) => f x' a) := by
      have h1 : ContDiff ℝ 1 (fun p : Ed 3 × Ed 3 => u (p.2, r • p.1)) :=
        hu.comp (contDiff_snd.prodMk ((contDiff_const (c := r)).smul contDiff_fst))
      exact h1.mul ((contDiff_evalE Y).comp contDiff_fst)
    have := ContDiff.fderiv (f := fun (a : Ed 3) (x' : Ed 3) => f x' a) (g := fun _ => x)
      (n := 0) hg contDiff_const (by norm_num)
    exact this.continuous.continuousOn.integrableOn_compact (isCompact_sphere 0 1)

lemma dd_eq_zero_of_annulus {u : Phase 3 → ℝ} {a : ℝ} (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0)
    (e : Phase 3) {p : Phase 3} (hp : ‖p.2‖ < a) : dd e u p = 0 := by
  have hopen : IsOpen {q : Phase 3 | ‖q.2‖ < a} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hev : u =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact hz q.1 q.2 hq
  simp [dd, hev.fderiv_eq]

/-- **Base derivatives commute with modes.** -/
theorem dd_ex_fibreProj {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) (k : ℕ) (j : Fin 3) (q : Phase 3) :
    dd (ex j) (fibreProj k u) q = fibreProj k (dd (ex j) u) q := by
  have hkz : ∀ x ξ, ‖ξ‖ < a → fibreProj k u (x, ξ) = 0 := fun x ξ hξ =>
    fibreProj_eq_zero_of_sphere k fun s hs => hz _ _ (by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _),
        mul_one]; exact hξ)
  by_cases hqa : ‖q.2‖ < a
  · rw [dd_eq_zero_of_annulus hkz _ hqa]
    refine (fibreProj_eq_zero_of_sphere k fun s hs => ?_).symm
    refine dd_eq_zero_of_annulus hz _ ?_
    simp only
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    exact hqa
  have hq0 : q.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hqa; exact hqa ha
  have hdiff : DifferentiableAt ℝ (fibreProj k u) q :=
    ((contDiff_fibreProj hu ha hz k).differentiable one_ne_zero) q
  set v : Ed 3 := EuclideanSpace.single j 1
  have hline : HasDerivAt (fun t : ℝ => q + t • ex j) (ex j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ex j)).const_add q
  have h1 : HasDerivAt (fun t : ℝ => fibreProj k u (q + t • ex j)) (dd (ex j) (fibreProj k u) q)
      0 := by
    have : HasFDerivAt (fibreProj k u) (fderiv ℝ (fibreProj k u) q) (q + (0 : ℝ) • ex j) := by
      simpa using hdiff.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have hpt : ∀ t : ℝ, q + t • ex j = (q.1 + t • v, q.2) := by
    intro t; simp [ex, v, Prod.ext_iff]
  have h2 : HasDerivAt (fun t : ℝ => fibreProj k u (q + t • ex j))
      (fibreProj k (dd (ex j) u) q) 0 := by
    have hcont : Continuous (dd (ex j) u) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [fibreProj_eq_sum_sphCoef k hcont hq0]
    have heq : (fun t : ℝ => fibreProj k u (q + t • ex j)) = fun t => ∑ b,
        sphCoef (harmBasis k b) u (q.1 + t • v, ‖q.2‖) *
          evalE (harmBasis k b) (‖q.2‖⁻¹ • q.2) := by
      funext t
      rw [hpt t, fibreProj_eq_sum_sphCoef k hu.continuous (p := (q.1 + t • v, q.2)) hq0]
    rw [heq]
    refine HasDerivAt.fun_sum fun b _ => ?_
    exact (hasDerivAt_sphCoef_line hu _ q.1 v ‖q.2‖).mul_const _
  exact h1.unique h2


/-! ### The vertical eigen relation for modes -/

lemma dd_sum {ι : Type*} (s : Finset ι) {f : ι → Phase 3 → ℝ} {q : Phase 3}
    (hf : ∀ b ∈ s, DifferentiableAt ℝ (f b) q) (e : Phase 3) :
    dd e (fun p => ∑ b ∈ s, f b p) q = ∑ b ∈ s, dd e (f b) q := by
  unfold dd; rw [fderiv_fun_sum hf]; simp

lemma differentiableAt_evalE_snd (Q : MvPolynomial (Fin 3) ℝ) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => evalE Q p.2) q :=
  ((contDiff_evalE (n := 1) Q).differentiable one_ne_zero _).comp q differentiableAt_snd

lemma dd_evalE_snd (Q : MvPolynomial (Fin 3) ℝ) (k : Fin 3) (q : Phase 3) :
    dd (eξ k) (fun p : Phase 3 => evalE Q p.2) q = evalE (pderiv k Q) q.2 := by
  have hd : DifferentiableAt ℝ (evalE Q) q.2 :=
    (contDiff_evalE (n := 1) Q).differentiable one_ne_zero _
  have h1 : HasDerivAt (fun t : ℝ => evalE Q (q.2 + t • EuclideanSpace.single k 1))
      (fderiv ℝ (evalE Q) q.2 (EuclideanSpace.single k 1)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => q.2 + t • (EuclideanSpace.single k 1 : Ed 3))
        (EuclideanSpace.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single k 1 : Ed 3)).const_add q.2
    have : HasFDerivAt (evalE Q) (fderiv ℝ (evalE Q) q.2)
        (q.2 + (0 : ℝ) • (EuclideanSpace.single k 1 : Ed 3)) := by simpa using hd.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hl
  have h2 := hasDerivAt_evalE_line Q q.2 (EuclideanSpace.single k 1)
  have he := h1.unique h2
  have hc : dd (eξ k) (fun p : Phase 3 => evalE Q p.2) q =
      fderiv ℝ (evalE Q) q.2 (EuclideanSpace.single k 1) := by
    have hh := (hd.hasFDerivAt.comp q hasFDerivAt_snd).fderiv
    unfold dd
    change fderiv ℝ (evalE Q ∘ Prod.snd) q (eξ k) = _
    rw [hh]; simp [eξ]
  rw [hc, he]; simp [PiLp.single_apply]

/-- The `ξ`-derivative of the norm. -/
lemma dd_eξ_norm {q : Phase 3} (hq : q.2 ≠ 0) (i : Fin 3) :
    dd (eξ i) (fun p : Phase 3 => ‖p.2‖) q = q.2 i / ‖q.2‖ := by
  have hn : DifferentiableAt ℝ (fun p : Phase 3 => ‖p.2‖) q :=
    ((contDiffAt_norm (n := 1) ℝ hq).differentiableAt one_ne_zero).comp q differentiableAt_snd
  have hsq : dd (eξ i) (fun p : Phase 3 => ‖p.2‖ * ‖p.2‖) q = 2 * q.2 i := by
    have h := (hasFDerivAt_snd (p := q)).norm_sq
    have : (fun p : Phase 3 => ‖p.2‖ * ‖p.2‖) = fun p => ‖p.2‖ ^ 2 := funext fun p => by ring
    unfold dd; rw [this, h.fderiv]
    simp [eξ, EuclideanSpace.inner_single_right]
  rw [dd_mul' hn hn] at hsq
  have h0 : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  field_simp
  linarith

/-- **Radial functions have radial `ξ`-gradient.** -/
lemma dd_eξ_radial {G : Ed 3 × ℝ → ℝ} {q : Phase 3} (hq : q.2 ≠ 0)
    (hG : DifferentiableAt ℝ G (q.1, ‖q.2‖)) (i : Fin 3) :
    dd (eξ i) (fun p : Phase 3 => G (p.1, ‖p.2‖)) q =
      fderiv ℝ G (q.1, ‖q.2‖) (0, 1) / ‖q.2‖ * q.2 i := by
  have hn : DifferentiableAt ℝ (fun p : Phase 3 => ‖p.2‖) q :=
    ((contDiffAt_norm (n := 1) ℝ hq).differentiableAt one_ne_zero).comp q differentiableAt_snd
  have hpair : HasFDerivAt (fun p : Phase 3 => (p.1, ‖p.2‖))
      ((ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)).prod (fderiv ℝ (fun p : Phase 3 => ‖p.2‖) q)) q :=
    hasFDerivAt_fst.prodMk hn.hasFDerivAt
  have hc := (hG.hasFDerivAt.comp q hpair).fderiv
  unfold dd
  change fderiv ℝ (G ∘ fun p : Phase 3 => (p.1, ‖p.2‖)) q (eξ i) = _
  rw [hc]
  have hv : (((ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)).prod
      (fderiv ℝ (fun p : Phase 3 => ‖p.2‖) q)) (eξ i) : Ed 3 × ℝ) =
      (q.2 i / ‖q.2‖) • ((0 : Ed 3), (1 : ℝ)) := by
    have := dd_eξ_norm hq i
    unfold dd at this
    ext
    · simp [eξ]
    · simpa [eξ] using this
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hv, map_smul, smul_eq_mul]
  ring

/-- The polynomial `∇ᵥ Y` (Euler substituted): `|ξ|² ∂ᵢY − k Y ξᵢ`. -/
def vgradPoly (k : ℕ) (Y : MvPolynomial (Fin 3) ℝ) (i : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  nsqPoly * pderiv i Y - C (k : ℝ) * Y * X i

lemma sum_X_mul_vgradPoly {k : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous k) :
    ∑ i, X i * (nsqPoly * vgradPoly k Y i) = 0 := by
  have hE := hY.sum_X_mul_pderiv
  simp only [vgradPoly, nsqPoly, Fin.sum_univ_three] at hE ⊢
  rw [nsmul_eq_mul, ← C_eq_natCast] at hE
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 2 * hE

lemma sum_pderiv_vgradPoly {k : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y ∈ harmonicPoly k) :
    ∑ i, pderiv i (nsqPoly * vgradPoly k Y i) = C (-((k : ℝ) * (k + 1))) * (nsqPoly * Y) := by
  obtain ⟨hh, hl⟩ := mem_harmonicPoly.mp hY
  have hE := hh.sum_X_mul_pderiv
  simp only [Fin.sum_univ_three] at hE hl
  rw [nsmul_eq_mul, ← C_eq_natCast] at hE
  simp only [vgradPoly, nsqPoly, Fin.sum_univ_three, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, pderiv_C, smul_eq_mul, map_sub, map_add, Pi.single_apply]
  simp only [ite_true, Fin.reduceEq, ite_false, nsmul_eq_mul, Nat.cast_ofNat, mul_one, mul_zero,
    add_zero, zero_add, pow_one, Nat.add_one_sub_one, map_neg, map_mul, map_add, map_one]
  linear_combination (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 2 * hl +
    (4 - C (k : ℝ)) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * hE


/-- The radial coefficient of a mode: `sphCoef Y u (x, r) r⁻ᵏ`. -/
def radCoef (k : ℕ) (Y : MvPolynomial (Fin 3) ℝ) (u : Phase 3 → ℝ) (q : Ed 3 × ℝ) : ℝ :=
  sphCoef Y u q * (q.2⁻¹) ^ k

lemma fibreProj_eq_sum_radCoef (k : ℕ) {u : Phase 3 → ℝ} (hu : Continuous u) {p : Phase 3}
    (hp : p.2 ≠ 0) :
    fibreProj k u p = ∑ b, radCoef k (harmBasis k b) u (p.1, ‖p.2‖) *
      evalE (harmBasis k b) p.2 := by
  rw [fibreProj_eq_sum_sphCoef k hu hp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [evalE_smul_arg (mem_harmonicPoly.mp (harmBasis_mem k b)).1, radCoef]; ring

lemma differentiableAt_radCoef (k : ℕ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u)
    (Y : MvPolynomial (Fin 3) ℝ) {q : Ed 3 × ℝ} (hq : q.2 ≠ 0) :
    DifferentiableAt ℝ (radCoef k Y u) q := by
  have h1 := ((contDiff_sphCoef hu Y).differentiable one_ne_zero) q
  have h2 : DifferentiableAt ℝ (fun q : Ed 3 × ℝ => (q.2⁻¹) ^ k) q :=
    (differentiableAt_snd.inv hq).pow k
  exact h1.mul h2

lemma differentiableAt_radCoef_comp (k : ℕ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u)
    (Y : MvPolynomial (Fin 3) ℝ) {p : Phase 3} (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ (fun q : Phase 3 => radCoef k Y u (q.1, ‖q.2‖)) p := by
  have hn : DifferentiableAt ℝ (fun q : Phase 3 => ‖q.2‖) p :=
    ((contDiffAt_norm (n := 1) ℝ hp).differentiableAt one_ne_zero).comp p differentiableAt_snd
  exact DifferentiableAt.comp (g := radCoef k Y u) (f := fun q : Phase 3 => (q.1, ‖q.2‖)) p
    (differentiableAt_radCoef k hu Y (q := (p.1, ‖p.2‖)) (norm_ne_zero_iff.mpr hp))
    (differentiableAt_fst.prodMk hn)

lemma fibreProj_eventuallyEq (k : ℕ) {u : Phase 3 → ℝ} (hu : Continuous u) {p : Phase 3}
    (hp : p.2 ≠ 0) :
    fibreProj k u =ᶠ[𝓝 p] fun q => ∑ b, radCoef k (harmBasis k b) u (q.1, ‖q.2‖) *
      evalE (harmBasis k b) q.2 := by
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with q hq
  exact fibreProj_eq_sum_radCoef k hu hq

lemma evalE_vgradPoly {k : ℕ} {Y : MvPolynomial (Fin 3) ℝ} (hY : Y.IsHomogeneous k) (i : Fin 3)
    (ξ : Ed 3) :
    evalE (vgradPoly k Y i) ξ =
      nsq ξ * evalE (pderiv i Y) ξ - (∑ j, ξ j * evalE (pderiv j Y) ξ) * ξ i := by
  rw [sum_mul_evalE_pderiv hY]
  simp [vgradPoly, evalE, nsqPoly, nsq, Fin.sum_univ_three]

/-- **`∇ᵥ` of a mode.** Off `ξ = 0`, `vgrad v_k = Σ_b c_b(x, |ξ|) |ξ|⁻ᵏ (∇ᵥ Y_b)(ξ)`. -/
theorem vgrad_fibreProj (k : ℕ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) {p : Phase 3}
    (hp : p.2 ≠ 0) (i : Fin 3) :
    vgrad (fibreProj k u) p i = ∑ b, radCoef k (harmBasis k b) u (p.1, ‖p.2‖) *
      evalE (vgradPoly k (harmBasis k b) i) p.2 := by
  set G : _ → Ed 3 × ℝ → ℝ := fun b => radCoef k (harmBasis k b) u
  set D : _ → ℝ := fun b => fderiv ℝ (G b) (p.1, ‖p.2‖) (0, 1) / ‖p.2‖
  have hdd : ∀ j, dd (eξ j) (fibreProj k u) p = ∑ b, (D b * p.2 j * evalE (harmBasis k b) p.2 +
      G b (p.1, ‖p.2‖) * evalE (pderiv j (harmBasis k b)) p.2) := by
    intro j
    have he := fibreProj_eventuallyEq k hu.continuous hp
    unfold dd; rw [he.fderiv_eq]; change dd (eξ j) _ p = _
    rw [dd_sum (f := fun b q => radCoef k (harmBasis k b) u (q.1, ‖q.2‖) *
      evalE (harmBasis k b) q.2) _ fun b _ => (differentiableAt_radCoef_comp k hu _ hp).mul
      (differentiableAt_evalE_snd _ p)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dd_mul' (differentiableAt_radCoef_comp k hu _ hp) (differentiableAt_evalE_snd _ p),
      dd_evalE_snd, dd_eξ_radial hp (differentiableAt_radCoef k hu _ (q := (p.1, ‖p.2‖))
        (norm_ne_zero_iff.mpr hp))]
  simp only [vgrad, hdd]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [evalE_vgradPoly (mem_harmonicPoly.mp (harmBasis_mem k b)).1]
  have hE := sum_mul_evalE_pderiv (mem_harmonicPoly.mp (harmBasis_mem k b)).1 p.2
  simp only [nsq, Fin.sum_univ_three] at hE ⊢
  ring


lemma projM_vgrad (f : Phase 3 → ℝ) (q : Phase 3) (k : Fin 3) :
    projM q.2 (vgrad f q) k = nsq q.2 * vgrad f q k := by
  simp only [projM, vgrad, nsq, Fin.sum_univ_three]; ring

lemma fibreProj_annulus {u : Phase 3 → ℝ} {a : ℝ} (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) (k : ℕ) :
    ∀ x ξ, ‖ξ‖ < a → fibreProj k u (x, ξ) = 0 := fun x ξ hξ =>
  fibreProj_eq_zero_of_sphere k fun s hs => hz _ _ (by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp hs, Real.norm_of_nonneg (norm_nonneg _),
      mul_one]; exact hξ)

/-- **Vertical eigen relation for modes.** `divᵥ ∇ᵥ v_k = −k(k+1) |ξ|² v_k` for
`v_k = fibreProj k u`, `u ∈ C¹` vanishing for `‖ξ‖ < a`. -/
theorem divV_vgrad_fibreProj {u : Phase 3 → ℝ} (hu : ContDiff ℝ 1 u) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) (k : ℕ) (p : Phase 3) :
    divV (vgrad (fibreProj k u)) p = -((k : ℝ) * (k + 1)) * nsq p.2 * fibreProj k u p := by
  have hkz := fibreProj_annulus hz k
  have hfun : ∀ j, (fun q : Phase 3 => projM q.2 (vgrad (fibreProj k u) q) j) =
      fun q => nsq q.2 * vgrad (fibreProj k u) q j := fun j => funext fun q => projM_vgrad _ q j
  simp only [divV, hfun]
  by_cases hpa : ‖p.2‖ < a
  · have hF : ∀ j, ∀ x ξ, ‖ξ‖ < a → nsq ξ * vgrad (fibreProj k u) (x, ξ) j = 0 := by
      intro j x ξ hξ
      simp [vgrad, dd_eq_zero_of_annulus hkz _ (p := (x, ξ)) hξ]
    rw [Finset.sum_eq_zero fun j _ => dd_eq_zero_of_annulus (hF j) _ hpa,
      hkz p.1 p.2 hpa]
    ring
  have hp : p.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hpa; exact hpa ha
  set Y : _ → MvPolynomial (Fin 3) ℝ := fun b => harmBasis k b
  set G : _ → Ed 3 × ℝ → ℝ := fun b => radCoef k (Y b) u
  set D : _ → ℝ := fun b => fderiv ℝ (G b) (p.1, ‖p.2‖) (0, 1) / ‖p.2‖
  have hev : ∀ j, (fun q : Phase 3 => nsq q.2 * vgrad (fibreProj k u) q j) =ᶠ[𝓝 p]
      fun q => ∑ b, G b (q.1, ‖q.2‖) * evalE (nsqPoly * vgradPoly k (Y b) j) q.2 := by
    intro j
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with q hq
    rw [vgrad_fibreProj k hu hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalE_mul, evalE_nsqPoly, ← nsq_eq_norm_sq]; ring
  have hdd : ∀ j, dd (eξ j) (fun q : Phase 3 => nsq q.2 * vgrad (fibreProj k u) q j) p =
      ∑ b, (D b * p.2 j * evalE (nsqPoly * vgradPoly k (Y b) j) p.2 +
        G b (p.1, ‖p.2‖) * evalE (pderiv j (nsqPoly * vgradPoly k (Y b) j)) p.2) := by
    intro j
    unfold dd; rw [(hev j).fderiv_eq]; change dd (eξ j) _ p = _
    rw [dd_sum (f := fun b q => G b (q.1, ‖q.2‖) * evalE (nsqPoly * vgradPoly k (Y b) j) q.2) _
      fun b _ => (differentiableAt_radCoef_comp k hu _ hp).mul (differentiableAt_evalE_snd _ p)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dd_mul' (differentiableAt_radCoef_comp k hu _ hp) (differentiableAt_evalE_snd _ p),
      dd_evalE_snd, dd_eξ_radial hp (differentiableAt_radCoef k hu _ (q := (p.1, ‖p.2‖))
        (norm_ne_zero_iff.mpr hp))]
  simp only [hdd]
  rw [Finset.sum_comm, fibreProj_eq_sum_radCoef k hu.continuous hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := harmBasis_mem k b
  have h1 := congrArg (fun P => evalE P p.2) (sum_X_mul_vgradPoly (mem_harmonicPoly.mp hb).1)
  have h2 := congrArg (fun P => evalE P p.2) (sum_pderiv_vgradPoly hb)
  simp only [evalE_sum, evalE_mul, evalE_X] at h1 h2
  have h1' : ∑ j, p.2 j * evalE (nsqPoly * vgradPoly k (Y b) j) p.2 = 0 := by
    simpa [evalE_mul, evalE] using h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [mul_assoc (D b), ← Finset.mul_sum]
  rw [h1', h2, evalE_nsqPoly, ← nsq_eq_norm_sq]
  simp [evalE, G, Y]
  ring


/-! ### Vertical integration by parts and the angular energy bound -/

lemma dd_eξ_fst {w : Ed 3 → ℝ} (hw : Differentiable ℝ w) (k : Fin 3) (q : Phase 3) :
    dd (eξ k) (fun p : Phase 3 => w p.1) q = 0 := by
  have := ((hw q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv
  unfold dd; change fderiv ℝ (w ∘ Prod.fst) q (eξ k) = 0
  rw [this]; simp [eξ]

lemma evalE_nsqPoly_pow (m : ℕ) (ξ : Ed 3) : evalE (nsqPoly ^ m) ξ = nsq ξ ^ m := by
  rw [show evalE (nsqPoly ^ m) ξ = evalE nsqPoly ξ ^ m by simp [evalE], evalE_nsqPoly,
    nsq_eq_norm_sq]

lemma sum_pderiv_nsqPoly_pow_mul_projM (m : ℕ) (ξ : Ed 3) (Y : Fin 3 → ℝ) :
    ∑ k, evalE (pderiv k (nsqPoly ^ m)) ξ * projM ξ Y k = 0 := by
  have h : ∀ k : Fin 3, pderiv k (nsqPoly ^ m) = C (2 * (m : ℝ)) * nsqPoly ^ (m - 1) * X k := by
    intro k
    rw [Derivation.leibniz_pow]
    simp only [nsqPoly, Fin.sum_univ_three]
    fin_cases k <;> simp [C_mul, map_ofNat C 2] <;> ring
  simp only [h, evalE_mul, evalE_X, projM, nsq, Fin.sum_univ_three]
  ring

lemma continuous_vgrad {A : Phase 3 → ℝ} (hA : ContDiff ℝ 1 A) (i : Fin 3) :
    Continuous fun q => vgrad A q i := by
  have h : ∀ e, Continuous fun q => dd e A q := fun e =>
    (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h0 := h (eξ 0); have h1 := h (eξ 1); have h2 := h (eξ 2)
  simp only [vgrad, nsq, Fin.sum_univ_three]; fun_prop

lemma vgrad_eq_zero_of_notMem {A : Phase 3 → ℝ} {q : Phase 3} (hq : q ∉ tsupport A) (i : Fin 3) :
    vgrad A q i = 0 := by
  simp [vgrad, dd_eq_zero_of_notMem_tsupport hq]

lemma contDiff_projM_vgrad {B : Phase 3 → ℝ} (hB : ContDiff ℝ 2 B) (k : Fin 3) :
    ContDiff ℝ 1 fun p => projM p.2 (vgrad B p) k := by
  have h0 := contDiff_vgrad hB 0; have h1 := contDiff_vgrad hB 1; have h2 := contDiff_vgrad hB 2
  have hs : ∀ i : Fin 3, ContDiff ℝ 1 fun p : Phase 3 => p.2 i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd
  have hk := hs k; have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2
  have hBk := contDiff_vgrad hB k
  simp only [projM, nsq, Fin.sum_univ_three]
  exact ((((hs0.pow 2).add (hs1.pow 2)).add (hs2.pow 2)).mul hBk).sub
    ((((hs0.mul h0).add (hs1.mul h1)).add (hs2.mul h2)).mul hk)

lemma continuous_divV_vgrad {B : Phase 3 → ℝ} (hB : ContDiff ℝ 2 B) :
    Continuous (divV (vgrad B)) := by
  have h : ∀ k, Continuous fun q => dd (eξ k) (fun p => projM p.2 (vgrad B p) k) q := fun k =>
    ((contDiff_projM_vgrad hB k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have : divV (vgrad B) = fun q => ∑ k, dd (eξ k) (fun p => projM p.2 (vgrad B p) k) q := rfl
  rw [this]; exact continuous_finsetSum _ fun k _ => h k

/-- The weighted vertical energy form `∫ w(x) |ξ|^{2m} ⟨∇ᵥA, ∇ᵥB⟩`. -/
def vEnergy (w : Ed 3 → ℝ) (m : ℕ) (A B : Phase 3 → ℝ) : ℝ :=
  ∫ q, w q.1 * nsq q.2 ^ m * ∑ i, vgrad A q i * vgrad B q i

lemma continuous_nsq_snd : Continuous fun q : Phase 3 => nsq q.2 := by
  simp only [nsq]; fun_prop

lemma integrable_vEnergy {w : Ed 3 → ℝ} (hw : Continuous w) (m : ℕ) {A B : Phase 3 → ℝ}
    (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A) (hB : ContDiff ℝ 1 B) :
    Integrable fun q : Phase 3 => w q.1 * nsq q.2 ^ m * ∑ i, vgrad A q i * vgrad B q i := by
  have hc : ∀ i, Continuous fun q => vgrad A q i := continuous_vgrad hA
  have hc' : ∀ i, Continuous fun q => vgrad B q i := continuous_vgrad hB
  have hn := continuous_nsq_snd
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro hAc fun q hq => ?_
  simp [vgrad_eq_zero_of_notMem hq]

/-- **Vertical integration by parts.** `∫ w |ξ|^{2m} ⟨∇ᵥA, ∇ᵥB⟩ = −∫ w |ξ|^{2m} A divᵥ∇ᵥB`
(the radial weight `|ξ|^{2m}` passes through because `ξ ⟂ projM`). -/
theorem vEnergy_eq_neg_integral {w : Ed 3 → ℝ} (hw : ContDiff ℝ 1 w) (m : ℕ)
    {A B : Phase 3 → ℝ} (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A) (hB : ContDiff ℝ 2 B) :
    vEnergy w m A B = -∫ q, w q.1 * nsq q.2 ^ m * (A q * divV (vgrad B) q) := by
  have hw1 : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hA1 : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hP := contDiff_projM_vgrad hB
  set W : Phase 3 → ℝ := fun p => w p.1 * evalE (nsqPoly ^ m) p.2 with hWdef
  have hW : ContDiff ℝ 1 W := (hw.comp contDiff_fst).mul ((contDiff_evalE _).comp contDiff_snd)
  have hWd : ∀ k q, dd (eξ k) W q = w q.1 * evalE (pderiv k (nsqPoly ^ m)) q.2 := by
    intro k q
    rw [hWdef, dd_mul' (f := fun p : Phase 3 => w p.1)
      (g := fun p : Phase 3 => evalE (nsqPoly ^ m) p.2)
      ((hw1 q.1).comp q differentiableAt_fst) (differentiableAt_evalE_snd _ q),
      dd_eξ_fst hw1, dd_evalE_snd]; ring
  set F : Fin 3 → Phase 3 → ℝ := fun k p => W p * (A p * projM p.2 (vgrad B p) k)
  have hF : ∀ k, ContDiff ℝ 1 (F k) := fun k => hW.mul (hA.mul (hP k))
  have hFc : ∀ k, HasCompactSupport (F k) := fun k => (hAc.mul_right).mul_left
  have hpt : ∀ q, ∑ k, dd (eξ k) (F k) q =
      w q.1 * nsq q.2 ^ m * ∑ i, vgrad A q i * vgrad B q i +
        w q.1 * nsq q.2 ^ m * (A q * divV (vgrad B) q) := by
    intro q
    have h : ∀ k, dd (eξ k) (F k) q = dd (eξ k) W q * (A q * projM q.2 (vgrad B q) k) +
        W q * (dd (eξ k) A q * projM q.2 (vgrad B q) k +
          A q * dd (eξ k) (fun p => projM p.2 (vgrad B p) k) q) := by
      intro k
      have hd := ((hP k).differentiable one_ne_zero) q
      rw [dd_mul' (f := W) (g := fun p => A p * projM p.2 (vgrad B p) k)
        (hW.differentiable one_ne_zero q) ((hA1 q).mul hd),
        dd_mul' (f := A) (g := fun p => projM p.2 (vgrad B p) k) (hA1 q) hd]
    simp only [h, Finset.sum_add_distrib, hWd]
    have h0 := sum_pderiv_nsqPoly_pow_mul_projM m q.2 (vgrad B q)
    have e0 : ∑ k, w q.1 * evalE (pderiv k (nsqPoly ^ m)) q.2 * (A q * projM q.2 (vgrad B q) k)
        = w q.1 * A q * ∑ k, evalE (pderiv k (nsqPoly ^ m)) q.2 * projM q.2 (vgrad B q) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e0, h0, mul_zero, zero_add]
    simp only [hWdef, evalE_nsqPoly_pow, divV, vgrad, projM, nsq, Fin.sum_univ_three]
    ring
  have hsum : ∫ q, ∑ k, dd (eξ k) (F k) q = 0 := by
    rw [integral_finsetSum _ fun k _ => integrable_dd (hF k) (hFc k) _]
    exact Finset.sum_eq_zero fun k _ => integral_dd_eq_zero (hF k) (hFc k) _
  simp only [hpt] at hsum
  have hI2 : Integrable fun q : Phase 3 => w q.1 * nsq q.2 ^ m * (A q * divV (vgrad B) q) := by
    have := continuous_divV_vgrad hB
    have hn := continuous_nsq_snd
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hAc.mul_right).mul_left
  rw [integral_add (integrable_vEnergy hw.continuous m hA hAc (hB.of_le (by norm_num))) hI2]
    at hsum
  unfold vEnergy
  linarith


lemma vEnergy_fibreProj {w : Ed 3 → ℝ} (hw : ContDiff ℝ 1 w) (m : ℕ) {u : Phase 3 → ℝ}
    (hu : ContDiff ℝ 2 u) {a : ℝ} (ha : 0 < a)
    (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) {A : Phase 3 → ℝ} (hA : ContDiff ℝ 1 A)
    (hAc : HasCompactSupport A) (k : ℕ) :
    vEnergy w m A (fibreProj k u) = ((k : ℝ) * (k + 1)) *
      ∫ q, w q.1 * (fun r : ℝ => (r ^ 2) ^ (m + 1)) ‖q.2‖ * A q * fibreProj k u q := by
  rw [vEnergy_eq_neg_integral hw m hA hAc (contDiff_fibreProj hu ha hz k), ← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only
  rw [divV_vgrad_fibreProj (hu.of_le (by norm_num)) ha hz k q, nsq_eq_norm_sq]
  ring

theorem expand_sq_sub_sum (W : ℝ) (a : Fin 3 → ℝ) (s : Finset ℕ) (b : ℕ → Fin 3 → ℝ) :
    W * ∑ i, (a i - ∑ k ∈ s, b k i) ^ 2 = W * ∑ i, a i * a i - 2 * ∑ k ∈ s, W * ∑ i, a i * b k i
      + ∑ j ∈ s, ∑ k ∈ s, W * ∑ i, b j i * b k i := by
  have h1 : ∑ k ∈ s, W * ∑ i, a i * b k i = W * ∑ i, a i * ∑ k ∈ s, b k i := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have h2 : ∑ j ∈ s, ∑ k ∈ s, W * ∑ i, b j i * b k i =
      W * ∑ i, (∑ k ∈ s, b k i) * ∑ k ∈ s, b k i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ j ∈ s, ∑ i, ∑ k ∈ s, W * (b j i * b k i) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ j ∈ s, ∑ k ∈ s, W * (b j i * b k i) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h1, h2]
  have : ∀ i, (a i - ∑ k ∈ s, b k i) ^ 2 = a i * a i - 2 * (a i * ∑ k ∈ s, b k i)
      + (∑ k ∈ s, b k i) * ∑ k ∈ s, b k i := fun i => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Angular Bessel inequality.** `Σ_{k ∈ s} ∫ w |ξ|^{2m} |∇ᵥ v_k|² ≤ ∫ w |ξ|^{2m} |∇ᵥ u|²`. -/
theorem sum_vEnergy_fibreProj_le {w : Ed 3 → ℝ} (hw : ContDiff ℝ 1 w) (hw0 : ∀ x, 0 ≤ w x)
    (m : ℕ) (s : Finset ℕ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {a : ℝ} (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) :
    ∑ k ∈ s, vEnergy w m (fibreProj k u) (fibreProj k u) ≤ vEnergy w m u u := by
  set v : ℕ → Phase 3 → ℝ := fun k => fibreProj k u
  have hv : ∀ k, ContDiff ℝ 2 (v k) := fun k => contDiff_fibreProj hu ha hz k
  have hv1 : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hv k).of_le (by norm_num)
  have hvc : ∀ k, HasCompactSupport (v k) := hasCompactSupport_fibreProj huc
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  set φ : ℝ → ℝ := fun r => (r ^ 2) ^ (m + 1)
  have hφ : Continuous φ := by fun_prop
  set c : ℕ → ℝ := fun k => (k : ℝ) * (k + 1)
  set b : ℕ → ℝ := fun k => ∫ q, w q.1 * φ ‖q.2‖ * v k q ^ 2
  have hEu : ∀ k, vEnergy w m u (v k) = c k * b k := fun k => by
    rw [vEnergy_fibreProj hw m hu ha hz hu1 huc k,
      integral_weight_mul_fibreProj hw.continuous hφ k hu.continuous huc ha hz]
  have hEv : ∀ j k, vEnergy w m (v j) (v k) = if j = k then c k * b k else 0 := fun j k => by
    rw [vEnergy_fibreProj hw m hu ha hz (hv1 j) (hvc j) k]
    split_ifs with hjk
    · subst hjk
      change c j * _ = c j * b j
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [v, φ]
      ring
    · rw [integral_weight_fibreProj_mul_fibreProj hw.continuous hφ hjk hu.continuous huc ha hz,
        mul_zero]
  -- pointwise expansion of `w |ξ|^{2m} |∇ᵥ u − Σ ∇ᵥ v_k|² ≥ 0`
  set Wt : Phase 3 → ℝ := fun q => w q.1 * nsq q.2 ^ m
  set e : (Phase 3 → ℝ) → (Phase 3 → ℝ) → Phase 3 → ℝ :=
    fun A B q => Wt q * ∑ i, vgrad A q i * vgrad B q i
  have hpt : ∀ q, Wt q * ∑ i, (vgrad u q i - ∑ k ∈ s, vgrad (v k) q i) ^ 2 =
      e u u q - 2 * ∑ k ∈ s, e u (v k) q + ∑ j ∈ s, ∑ k ∈ s, e (v j) (v k) q := fun q =>
    expand_sq_sub_sum (Wt q) (vgrad u q) s (fun k => vgrad (v k) q)
  have hint : ∀ A B, ContDiff ℝ 1 A → HasCompactSupport A → ContDiff ℝ 1 B →
      Integrable (e A B) := fun A B hA hAc hB =>
    integrable_vEnergy hw.continuous m hA hAc hB
  have h0 : 0 ≤ ∫ q, Wt q * ∑ i, (vgrad u q i - ∑ k ∈ s, vgrad (v k) q i) ^ 2 :=
    integral_nonneg fun q => mul_nonneg (mul_nonneg (hw0 _)
      (pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simp only [hpt] at h0
  have I1 : Integrable fun q => e u u q := hint u u hu1 huc hu1
  have I2 : Integrable fun q => 2 * ∑ k ∈ s, e u (v k) q :=
    (integrable_finsetSum s fun k _ => hint _ _ hu1 huc (hv1 k)).const_mul 2
  have I3 : Integrable fun q => ∑ j ∈ s, ∑ k ∈ s, e (v j) (v k) q :=
    integrable_finsetSum s fun j _ =>
      integrable_finsetSum s fun k _ => hint _ _ (hv1 j) (hvc j) (hv1 k)
  rw [integral_add (f := fun q => e u u q - 2 * ∑ k ∈ s, e u (v k) q) (I1.sub I2) I3,
    integral_sub I1 I2, integral_const_mul,
    integral_finsetSum s fun k _ => hint _ _ hu1 huc (hv1 k),
    integral_finsetSum s fun j _ =>
      integrable_finsetSum s fun k _ => hint _ _ (hv1 j) (hvc j) (hv1 k)] at h0
  simp_rw [integral_finsetSum s fun k _ => hint _ _ (hv1 _) (hvc _) (hv1 k)] at h0
  have e1 : ∀ k, ∫ q, e u (v k) q = c k * b k := hEu
  have e2 : ∀ j k, ∫ q, e (v j) (v k) q = if j = k then c k * b k else 0 := hEv
  have e0 : ∫ q, e u u q = vEnergy w m u u := rfl
  simp only [e1, e2, e0, Finset.sum_ite_eq] at h0
  have e3 : ∀ k, vEnergy w m (v k) (v k) = c k * b k := fun k => by
    rw [hEv k k]; simp
  change ∑ k ∈ s, vEnergy w m (v k) (v k) ≤ _
  rw [Finset.sum_congr rfl fun k _ => e3 k]
  rw [Finset.sum_ite_of_true fun j hj => hj] at h0
  linarith


/-! ### Assembly: `‖X₊ u_k‖² → 0` -/

lemma sprayZ_eq_vgrad (μ : Ed 3 → ℝ) (v : Phase 3 → ℝ) (q : Phase 3) :
    sprayZ μ v q = ∑ i, q.2 i * dd (ex i) v q + ∑ j, dμ μ j q.1 * vgrad v q j := by
  unfold sprayZ vgrad dotμ nsq; simp only [Fin.sum_univ_three]; ring

/-- `(X v)² ≤ 2 e^{-2μ} (|ξ|² Σ (∂ₓᵢ v)² + |∇μ|² |∇ᵥ v|²)`. -/
lemma geoX_sq_le (μ : Ed 3 → ℝ) (v : Phase 3 → ℝ) (q : Phase 3) :
    geoX μ v q ^ 2 ≤ 2 * Real.exp (-μ q.1) ^ 2 *
      (nsq q.2 * ∑ i, dd (ex i) v q ^ 2 + (∑ j, dμ μ j q.1 ^ 2) * ∑ j, vgrad v q j ^ 2) := by
  have h1 : (∑ i, q.2 i * dd (ex i) v q) ^ 2 ≤ nsq q.2 * ∑ i, dd (ex i) v q ^ 2 := by
    unfold nsq; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : (∑ j, dμ μ j q.1 * vgrad v q j) ^ 2 ≤
      (∑ j, dμ μ j q.1 ^ 2) * ∑ j, vgrad v q j ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
    nlinarith [sq_nonneg (x - y)]
  rw [geoX, sprayZ_eq_vgrad, mul_pow]
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg (Real.exp (-μ q.1)))
  have h5 := mul_le_mul_of_nonneg_left (h3 (∑ i, q.2 i * dd (ex i) v q)
    (∑ j, dμ μ j q.1 * vgrad v q j)) (sq_nonneg (Real.exp (-μ q.1)))
  linarith

/-- **H4b (`ModeDecay`).** For `μ ∈ C²`, the cone norms `‖X₊ u_k‖²` of the raising parts of
the fibre modes of an admissible `u` tend to `0`; in fact they are summable. -/
theorem modeDecay_fibreProj {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3)) :
    ModeDecay μ fibreProj Ω := by
  intro u hA
  obtain ⟨hu3, huc, -, a, ha, hz⟩ := id hA
  have hu : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  set T : ℕ → ℝ := fun k => wNormSq μ Ω (modeXplus μ fibreProj k u)
  have hT0 : ∀ k, 0 ≤ T k := fun k => wNormSq_nonneg _ _ _
  set dq : Ed 3 → ℝ := fun x => ∑ j, dμ μ j x ^ 2
  set w : Ed 3 → ℝ := fun x => Real.exp (μ x) * dq x
  have hdμ : ∀ j, ContDiff ℝ 1 (dμ μ j) := fun j =>
    (hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hw : ContDiff ℝ 1 w :=
    ((hμ.of_le (by norm_num)).exp).mul (ContDiff.sum fun j _ => (hdμ j).pow 2)
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hω : Continuous fun x => Real.exp (μ x) := hμ.continuous.rexp
  have hω3 : Continuous fun x => Real.exp (3 * μ x) := (hμ.continuous.const_mul 3).rexp
  have hφ2 : Continuous fun r : ℝ => r ^ 2 := by fun_prop
  have hφ4 : Continuous fun r : ℝ => (r ^ 2) ^ 2 := by fun_prop
  set v : ℕ → Phase 3 → ℝ := fun k => fibreProj k u
  have hv : ∀ k, ContDiff ℝ 2 (v k) := fun k => contDiff_fibreProj hu ha hz k
  have hv1 : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hv k).of_le (by norm_num)
  have hvc : ∀ k, HasCompactSupport (v k) := hasCompactSupport_fibreProj huc
  -- base derivatives of `u`
  set D : Fin 3 → Phase 3 → ℝ := fun i => dd (ex i) u
  have hD : ∀ i, Continuous (D i) := fun i => (contDiff_dd hu _).continuous
  have hDc : ∀ i, HasCompactSupport (D i) := fun i => huc.fderiv_apply (𝕜 := ℝ) _
  have hDz : ∀ i x ξ, ‖ξ‖ < a → D i (x, ξ) = 0 := fun i x ξ hξ =>
    dd_eq_zero_of_annulus hz _ hξ
  set A : Fin 3 → ℕ → ℝ := fun i k =>
    ∫ q, Real.exp (μ q.1) * (‖q.2‖ ^ 2) ^ 2 * fibreProj k (D i) q ^ 2
  -- step 1: `T k ≤ ∫ e^{3μ} |ξ|² (X v_k)²`
  have hTJ : ∀ k, T k ≤
      ∫ q, Real.exp (3 * μ q.1) * ‖q.2‖ ^ 2 * geoX μ (v k) q ^ 2 := by
    intro k
    obtain ⟨hvk, hvkc, -, b, hb, hbz⟩ := pestovAdmissible_fibreProj hA k
    have hG := contDiff_geoX hμ (hvk.of_le (by norm_num))
    have hGc := hasCompactSupport_geoX μ hvkc
    have hGz := geoX_eq_zero_of_annulus μ hbz
    have hX := modeRegular_fibreProj hμ Ω u hA k
    have hB := sum_integral_weight_fibreProj_sq_le hω3 (fun x => (Real.exp_pos _).le) hφ2
      (fun r => sq_nonneg r) {k + 1} hG.continuous hGc hb hGz
    rw [Finset.sum_singleton] at hB
    refine le_trans ?_ hB
    simp only [T, wNormSq, modeXplus, nsq_eq_norm_sq]
    refine setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun q => by positivity)
    exact (by fun_prop : Continuous fun q : Phase 3 => Real.exp (3 * μ q.1) * ‖q.2‖ ^ 2).mul
      (hX.1.pow 2) |>.integrable_of_hasCompactSupport (hasCompactSupport_mul_sq hX.2)
  -- step 2: `∫ e^{3μ} |ξ|² (X v_k)² ≤ 2 Σᵢ A i k + 2 E(v_k)`
  have hJR : ∀ k, ∫ q, Real.exp (3 * μ q.1) * ‖q.2‖ ^ 2 * geoX μ (v k) q ^ 2 ≤
      2 * (∑ i, A i k) + 2 * vEnergy w 1 (v k) (v k) := by
    intro k
    obtain ⟨hvk, hvkc, -, b, hb, hbz⟩ := pestovAdmissible_fibreProj hA k
    have hG := contDiff_geoX hμ (hvk.of_le (by norm_num))
    have hGc := hasCompactSupport_geoX μ hvkc
    have hI : ∀ i, Integrable fun q : Phase 3 =>
        Real.exp (μ q.1) * (‖q.2‖ ^ 2) ^ 2 * fibreProj k (D i) q ^ 2 := fun i =>
      (by fun_prop : Continuous fun q : Phase 3 => Real.exp (μ q.1) * (‖q.2‖ ^ 2) ^ 2).mul
        ((continuous_fibreProj (hD i) ha (hDz i) k).pow 2) |>.integrable_of_hasCompactSupport
        (hasCompactSupport_mul_sq (hasCompactSupport_fibreProj (hDc i) k))
    have hV := integrable_vEnergy hw.continuous 1 (hv1 k) (hvc k) (hv1 k)
    have hE : ∀ q : Phase 3, Real.exp (3 * μ q.1) * Real.exp (-μ q.1) ^ 2 = Real.exp (μ q.1) :=
      fun q => by rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hR : 2 * (∑ i, A i k) + 2 * vEnergy w 1 (v k) (v k) = ∫ q, (2 * (∑ i,
        Real.exp (μ q.1) * (‖q.2‖ ^ 2) ^ 2 * fibreProj k (D i) q ^ 2) +
        2 * (w q.1 * nsq q.2 ^ 1 * ∑ j, vgrad (v k) q j * vgrad (v k) q j)) := by
      rw [integral_add ((integrable_finsetSum _ fun i _ => hI i).const_mul 2) (hV.const_mul 2),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hI i]
      rfl
    rw [hR]
    refine integral_mono ((by fun_prop : Continuous fun q : Phase 3 =>
        Real.exp (3 * μ q.1) * ‖q.2‖ ^ 2).mul (hG.continuous.pow 2)
        |>.integrable_of_hasCompactSupport (hasCompactSupport_mul_sq hGc))
      (((integrable_finsetSum _ fun i _ => hI i).const_mul 2).add (hV.const_mul 2))
      fun q => ?_
    have hg := geoX_sq_le μ (v k) q
    simp only [v, dd_ex_fibreProj hu1 ha hz] at hg
    have hpos : 0 ≤ Real.exp (3 * μ q.1) * ‖q.2‖ ^ 2 := by positivity
    have key := mul_le_mul_of_nonneg_left hg hpos
    refine le_trans key (le_of_eq ?_)
    simp only [w, dq, D, v, nsq_eq_norm_sq, Fin.sum_univ_three]
    rw [← hE q]
    ring
  -- step 3: the partial sums of `T` are bounded
  have hsum : ∀ N, ∑ k ∈ Finset.range N, T k ≤ 2 * (∑ i, ∫ q, Real.exp (μ q.1) *
      (‖q.2‖ ^ 2) ^ 2 * D i q ^ 2) + 2 * vEnergy w 1 u u := by
    intro N
    refine (Finset.sum_le_sum fun k _ => (hTJ k).trans (hJR k)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ i, ∑ k ∈ Finset.range N, A i k ≤
        ∑ i, ∫ q, Real.exp (μ q.1) * (‖q.2‖ ^ 2) ^ 2 * D i q ^ 2 :=
      Finset.sum_le_sum fun i _ => sum_integral_weight_fibreProj_sq_le hω
        (fun x => (Real.exp_pos _).le) hφ4 (fun r => by positivity) _ (hD i) (hDc i) ha (hDz i)
    have h2 : ∑ k ∈ Finset.range N, vEnergy w 1 (v k) (v k) ≤ vEnergy w 1 u u :=
      sum_vEnergy_fibreProj_le hw hw0 1 _ hu huc ha hz
    linarith
  exact (summable_of_sum_range_le hT0 hsum).tendsto_atTop_zero

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
