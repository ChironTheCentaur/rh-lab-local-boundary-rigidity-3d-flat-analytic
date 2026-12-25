/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsOrth3D
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Harmonic decomposition and completeness of spherical harmonics (AH84 rung 5, piece H1)

* `polyL2_mem_harmUpTo`: the restriction to `S²` of a polynomial of total degree `≤ m` lies in
  `harmUpTo m = ⨆_{j ≤ m} harmL2 j`. Route: strong induction on the degree of a homogeneous `P`;
  `Q ↦ Δ(|x|² Q)` is injective on degree `k - 2` (a harmonic `|x|² Q` restricts to `Q`, which by
  induction is orthogonal to degree `k`), hence surjective, so `P = H + |x|² Q` with `H` harmonic.
* `iSup_harmL2_topologicalClosure`: `⨆ₖ harmL2 k` is dense in `L²(S²)` (Stone–Weierstrass and
  density of `C(S²)` in `L²`).
* `hasSum_starProjection_harmL2`, `hasSum_polyL2_sphProjPoly`: every `f ∈ L²(S²)` is the
  `L²`-convergent sum of its spherical-harmonic components; for `h : Ed 3 → ℝ`,
  `Σₖ sphProj k h = h|S²` in `L²(sphMeas)` (`tendsto_sum_polyL2_sphProjPoly`).
* `integral_sphProj_mul_sphProj_eq_zero`: components of different degrees are orthogonal.
* `sphProjPoly_eq_zero_of_totalDegree_lt`: polynomials of degree `≤ m` have no components of
  degree `> m`; `toL2_eq_sum_of_sphProjPoly_eq_zero`: conversely.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

open MeasureTheory MvPolynomial Metric Set Module Filter Topology

/-! ### `|x|²` and the Laplacian on homogeneous polynomials -/

/-- The polynomial `|x|² = Σᵢ xᵢ²`. -/
def nsqPoly : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, X i ^ 2

lemma nsqPoly_isHomogeneous : nsqPoly.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

lemma evalE_nsqPoly (x : Ed 3) : evalE nsqPoly x = ‖x‖ ^ 2 := by
  rw [nsqPoly, evalE_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [evalE]

lemma nsqPoly_ne_zero : nsqPoly ≠ 0 := by
  intro h
  have := evalE_nsqPoly (EuclideanSpace.single 0 1)
  rw [h] at this
  simp [evalE] at this

lemma polyL2_nsqPoly_mul (Q : MvPolynomial (Fin 3) ℝ) : polyL2 (nsqPoly * Q) = polyL2 Q := by
  rw [polyL2_apply, polyL2_apply]
  congr 1
  ext s
  simp [evalE_mul, evalE_nsqPoly, norm_eq_of_mem_sphere]

lemma pderiv_eq_zero_of_isHomogeneous_zero {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous 0)
    (i : Fin 3) : pderiv i P = 0 := by
  have : P.totalDegree = 0 := Nat.le_zero.mp (hP.totalDegree_le)
  rw [totalDegree_eq_zero_iff_eq_C.mp this, pderiv_C]

lemma polyLap_isHomogeneous {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous k) :
    (polyLap P).IsHomogeneous (k - 2) := by
  rw [polyLap_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hP.pderiv (i := i)).pderiv (i := i)
  rwa [Nat.sub_sub] at this

lemma polyLap_eq_zero_of_lt_two {k : ℕ} (hk : k < 2) {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous k) : polyLap P = 0 := by
  rw [polyLap_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (pderiv i P).IsHomogeneous 0 := by
    have := hP.pderiv (i := i); rwa [show k - 1 = 0 by omega] at this
  simp [pderiv_eq_zero_of_isHomogeneous_zero h1]

/-! ### Spherical harmonics up to degree `m` -/

/-- `⨆_{j ≤ m} harmL2 j`. -/
def harmUpTo (m : ℕ) : Submodule ℝ (Lp ℝ 2 sphMeas) := ⨆ (j : ℕ) (_ : j ≤ m), harmL2 j

lemma harmL2_le_harmUpTo {j m : ℕ} (h : j ≤ m) : harmL2 j ≤ harmUpTo m :=
  le_iSup₂_of_le (f := fun j (_ : j ≤ m) => harmL2 j) j h le_rfl

lemma harmUpTo_mono {m n : ℕ} (h : m ≤ n) : harmUpTo m ≤ harmUpTo n :=
  iSup₂_le fun _ hj => harmL2_le_harmUpTo (hj.trans h)

lemma harmUpTo_le_iSup (m : ℕ) : harmUpTo m ≤ ⨆ k, harmL2 k :=
  iSup₂_le fun j _ => le_iSup (fun k => harmL2 k) j

lemma harmUpTo_orthogonal {m k : ℕ} (h : m < k) : harmUpTo m ⟂ harmL2 k := by
  unfold harmUpTo
  rw [Submodule.isOrtho_iSup_left]
  intro j
  rw [Submodule.isOrtho_iSup_left]
  intro hj
  exact harmL2_orthogonal (by omega)

lemma mem_harmonicPoly_of {k : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous k)
    (hL : polyLap P = 0) : P ∈ harmonicPoly k :=
  mem_harmonicPoly.mpr ⟨hP, by rwa [polyLap_apply] at hL⟩

/-- **Harmonic decomposition.** The restriction to `S²` of a homogeneous polynomial of degree `k`
lies in `⨆_{j ≤ k} harmL2 j`. -/
theorem polyL2_mem_harmUpTo_of_isHomogeneous :
    ∀ (k : ℕ) {P : MvPolynomial (Fin 3) ℝ}, P.IsHomogeneous k → polyL2 P ∈ harmUpTo k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro P hP
  by_cases hk : k < 2
  · exact harmL2_le_harmUpTo le_rfl
      (polyL2_mem_harmL2 (mem_harmonicPoly_of hP (polyLap_eq_zero_of_lt_two hk hP)))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  -- the endomorphism `Q ↦ Δ(|x|² Q)` of degree-`m` homogeneous polynomials
  set V := homogeneousSubmodule (Fin 3) ℝ m
  have hmapsto : ∀ Q : V, polyLap (nsqPoly * Q) ∈ V := by
    intro Q
    have := polyLap_isHomogeneous
      (nsqPoly_isHomogeneous.mul ((mem_homogeneousSubmodule _ _).mp Q.2))
    rw [mem_homogeneousSubmodule]
    simpa using this
  set L : V →ₗ[ℝ] V := LinearMap.codRestrict V
    (polyLap ∘ₗ LinearMap.mulLeft ℝ nsqPoly ∘ₗ V.subtype) hmapsto
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    have hQ' : polyLap (nsqPoly * Q) = 0 := congrArg Subtype.val hQ
    have hQh : (Q : MvPolynomial (Fin 3) ℝ).IsHomogeneous m := (mem_homogeneousSubmodule _ _).mp Q.2
    have hH : nsqPoly * (Q : MvPolynomial (Fin 3) ℝ) ∈ harmonicPoly (m + 2) :=
      mem_harmonicPoly_of (by simpa [add_comm] using nsqPoly_isHomogeneous.mul hQh) hQ'
    have h1 : polyL2 (nsqPoly * (Q : MvPolynomial (Fin 3) ℝ)) ∈ harmUpTo m := by
      rw [polyL2_nsqPoly_mul]; exact IH m (by omega) hQh
    have h2 := polyL2_mem_harmL2 hH
    have h0 : polyL2 (nsqPoly * (Q : MvPolynomial (Fin 3) ℝ)) = 0 :=
      (Submodule.disjoint_def.mp (harmUpTo_orthogonal (by omega : m < m + 2)).disjoint) _ h1 h2
    rw [polyL2_eq_zero_iff (by simpa [add_comm] using nsqPoly_isHomogeneous.mul hQh)] at h0
    exact Subtype.ext ((mul_eq_zero.mp h0).resolve_left nsqPoly_ne_zero)
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  have hLP : polyLap P ∈ V := by
    rw [mem_homogeneousSubmodule]; simpa using polyLap_isHomogeneous hP
  obtain ⟨Q, hQ⟩ := hsurj ⟨polyLap P, hLP⟩
  have hQ' : polyLap (nsqPoly * Q) = polyLap P := congrArg Subtype.val hQ
  have hQh : (Q : MvPolynomial (Fin 3) ℝ).IsHomogeneous m := (mem_homogeneousSubmodule _ _).mp Q.2
  have hH : P - nsqPoly * (Q : MvPolynomial (Fin 3) ℝ) ∈ harmonicPoly (m + 2) :=
    mem_harmonicPoly_of (hP.sub (by simpa [add_comm] using nsqPoly_isHomogeneous.mul hQh))
      (by rw [map_sub, hQ', sub_self])
  have hP' : P = (P - nsqPoly * (Q : MvPolynomial (Fin 3) ℝ)) + nsqPoly * Q := by ring
  rw [hP', map_add, polyL2_nsqPoly_mul]
  exact add_mem (harmL2_le_harmUpTo le_rfl (polyL2_mem_harmL2 hH))
    (harmUpTo_mono (by omega) (IH m (by omega) hQh))

/-- **Harmonic decomposition.** The restriction to `S²` of a polynomial of total degree `≤ m`
lies in `⨆_{j ≤ m} harmL2 j`. -/
theorem polyL2_mem_harmUpTo {m : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree ≤ m) :
    polyL2 P ∈ harmUpTo m := by
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd' : d ≤ m := by rw [Finset.mem_range] at hd; omega
  exact harmUpTo_mono hd' (polyL2_mem_harmUpTo_of_isHomogeneous d
    (homogeneousComponent_isHomogeneous d P))

/-! ### Density -/

/-- The coordinate functions on the sphere. -/
def coordC (i : Fin 3) : C(sphere (0 : Ed 3) 1, ℝ) :=
  ⟨fun s => (s : Ed 3) i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val⟩

@[simp] lemma coordC_apply (i : Fin 3) (s : sphere (0 : Ed 3) 1) : coordC i s = (s : Ed 3) i := rfl

/-- Polynomials as continuous functions on the sphere, as an algebra map. -/
def restrictAlg : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] C(sphere (0 : Ed 3) 1, ℝ) := aeval coordC

lemma restrictAlg_apply' (P : MvPolynomial (Fin 3) ℝ) (s : sphere (0 : Ed 3) 1) :
    restrictAlg P s = evalE P s := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [restrictAlg, evalE]
  | add p q hp hq => rw [map_add, ContinuousMap.add_apply, hp, hq, evalE_add]
  | mul_X p n hp =>
    rw [map_mul, ContinuousMap.mul_apply, hp, restrictAlg, aeval_X, coordC_apply, evalE_mul,
      evalE_X]

lemma restrictAlg_apply (P : MvPolynomial (Fin 3) ℝ) : restrictAlg P = restrictC P := by
  ext s; rw [restrictAlg_apply', restrictC_apply]

lemma restrictAlg_separatesPoints : restrictAlg.range.SeparatesPoints := by
  intro x y hxy
  have : (x : Ed 3) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, (x : Ed 3) i ≠ (y : Ed 3) i := by
    by_contra hc
    push Not at hc
    exact this (PiLp.ext hc)
  refine ⟨_, ⟨restrictAlg (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
  simpa [restrictAlg] using hi

lemma range_restrictC_topologicalClosure :
    (LinearMap.range restrictC).topologicalClosure = ⊤ := by
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    restrictAlg_separatesPoints
  rw [SetLike.ext'_iff] at hA ⊢
  rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
  rw [Subalgebra.topologicalClosure_coe, Algebra.coe_top] at hA
  convert hA using 2
  ext f
  simp [restrictAlg_apply]

/-- **Completeness.** Spherical harmonics are dense in `L²(S²)`. -/
theorem iSup_harmL2_topologicalClosure : (⨆ k, harmL2 k).topologicalClosure = ⊤ := by
  have hd := DenseRange.topologicalClosure_map_submodule
    (ContinuousMap.toLp_denseRange ℝ sphMeas ℝ (p := 2) ENNReal.ofNat_ne_top)
    range_restrictC_topologicalClosure
  refine eq_top_iff.mpr (hd.symm.le.trans (Submodule.topologicalClosure_mono ?_))
  rintro f ⟨g, ⟨P, rfl⟩, rfl⟩
  exact harmUpTo_le_iSup _ (polyL2_mem_harmUpTo le_rfl)

lemma orthogonalFamily_harmL2 :
    OrthogonalFamily ℝ (fun k => harmL2 k) fun k => (harmL2 k).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.mpr fun _ _ h => harmL2_orthogonal h

/-- `L²(S²)` is the Hilbert sum of the `harmL2 k`. -/
theorem isHilbertSum_harmL2 :
    IsHilbertSum ℝ (fun k => harmL2 k) fun k => (harmL2 k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ orthogonalFamily_harmL2 iSup_harmL2_topologicalClosure.ge

/-- **Mode expansion in `L²(S²)`.** -/
theorem hasSum_starProjection_harmL2 (f : Lp ℝ 2 sphMeas) :
    HasSum (fun k => (harmL2 k).starProjection f) f := by
  set hV := isHilbertSum_harmL2
  set w := hV.linearIsometryEquiv f
  have hs := hV.hasSum_linearIsometryEquiv_symm w
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  have hw : ∀ k, (harmL2 k).starProjection f = w k := by
    intro k
    have h1 := hs.mapL (harmL2 k).starProjection
    have h2 : (fun i => (harmL2 k).starProjection ((harmL2 i).subtypeₗᵢ (w i))) =
        fun i => if i = k then ((w k : harmL2 k) : Lp ℝ 2 sphMeas) else 0 := by
      funext i
      split_ifs with hik
      · subst hik
        exact Submodule.starProjection_eq_self_iff.mpr (w i).2
      · exact (Submodule.starProjection_apply_eq_zero_iff (harmL2 k)).mpr
          ((harmL2_orthogonal hik) (w i).2)
    rw [h2] at h1
    exact h1.unique (hasSum_ite_eq k _)
  simp only [hw]
  simpa using hs

/-- **Mode expansion of a function on the sphere.** For any `h`, `Σₖ sphProj k h = h|S²` in
`L²(sphMeas)` (the restriction is taken to be `0` if it is not in `L²`). -/
theorem hasSum_polyL2_sphProjPoly (h : Ed 3 → ℝ) :
    HasSum (fun k => polyL2 (sphProjPoly k h)) (toL2 h) := by
  simpa only [polyL2_sphProjPoly] using hasSum_starProjection_harmL2 (toL2 h)

/-- The partial mode sums converge to `h|S²` in `L²(sphMeas)`. -/
theorem tendsto_sum_polyL2_sphProjPoly (h : Ed 3 → ℝ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, polyL2 (sphProjPoly k h)) atTop (𝓝 (toL2 h)) :=
  (hasSum_polyL2_sphProjPoly h).tendsto_sum_nat

/-- Components of different degrees are orthogonal. -/
theorem integral_sphProj_mul_sphProj_eq_zero {j k : ℕ} (hjk : j ≠ k) (h h' : Ed 3 → ℝ) :
    ∫ s, sphProj j h s * sphProj k h' s ∂sphMeas = 0 :=
  integral_harmonic_mul_eq_zero hjk (sphProjPoly_mem j h) (sphProjPoly_mem k h')

/-- A polynomial of total degree `≤ m` has no components of degree `> m`. -/
theorem sphProjPoly_eq_zero_of_totalDegree_lt {m k : ℕ} (hmk : m < k)
    {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree ≤ m) {h : Ed 3 → ℝ}
    (hh : ∀ s ∈ sphere (0 : Ed 3) 1, h s = evalE P s) : sphProjPoly k h = 0 := by
  have hm : MemLp (fun s : sphere (0 : Ed 3) 1 => h s) 2 sphMeas := by
    have : (fun s : sphere (0 : Ed 3) 1 => h s) = fun s : sphere (0 : Ed 3) 1 => evalE P s :=
      funext fun s => hh s s.2
    rw [this]; exact memLp_of_continuousOn (continuous_evalE P).continuousOn
  have hL : toL2 h = polyL2 P := by
    rw [toL2_of_memLp hm]
    refine Lp.ext_iff.mpr (hm.coeFn_toLp.trans ?_)
    filter_upwards [coeFn_polyL2 P] with s hs
    rw [hs, hh s s.2]
  have h0 : (harmL2 k).starProjection (toL2 h) = 0 := by
    rw [hL]
    exact (Submodule.starProjection_apply_eq_zero_iff (harmL2 k)).mpr
      ((harmUpTo_orthogonal hmk) (polyL2_mem_harmUpTo hP))
  rw [← polyL2_sphProjPoly] at h0
  exact (polyL2_eq_zero_iff (sphProjPoly_isHomogeneous k h)).mp h0

/-- Conversely, if all components of degree `> m` vanish, `h|S²` is (in `L²`) the polynomial
`Σ_{k ≤ m} sphProjPoly k h`, of total degree `≤ m`. -/
theorem toL2_eq_sum_of_sphProjPoly_eq_zero {m : ℕ} {h : Ed 3 → ℝ}
    (h0 : ∀ k, m < k → sphProjPoly k h = 0) :
    toL2 h = polyL2 (∑ k ∈ Finset.range (m + 1), sphProjPoly k h) := by
  rw [map_sum]
  refine (hasSum_polyL2_sphProjPoly h).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [h0 k (by omega), map_zero]

lemma totalDegree_sum_sphProjPoly_le (m : ℕ) (h : Ed 3 → ℝ) :
    (∑ k ∈ Finset.range (m + 1), sphProjPoly k h).totalDegree ≤ m := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [Finset.mem_range] at hk
  exact (sphProjPoly_isHomogeneous k h).totalDegree_le.trans (by omega)

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
