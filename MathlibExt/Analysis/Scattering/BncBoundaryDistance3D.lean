/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
public import MathlibExt.Analysis.ODE.BncAnalyticRigidity
public import MathlibExt.Analysis.ODE.BncChordReparam

/-!
# Local rigidity from boundary distances, for real-analytic boundary normal forms (BR2 J6)

A metric in boundary normal form on `ℝ³ = ℝ² × ℝ` is `g = dx₃² + ⟪H(x', x₃) ·, ·⟫`
(`IsBncMetric H`, `V = ℝ²`); as a matrix field on `ℝ³` it is `bncMat H`, with the normal coordinate
`x₃` of the boundary normal form placed FIRST (`emb a x = (x, a₀, a₁)`). Its **boundary distance**
between boundary points `(a, 0)`, `(b, 0)` is `bdist Ω H a b = riemDist Ω (bncMat H) (a, 0) (b, 0)`
(infimum of lengths of `C¹` curves in `Ω`) for a convex set `Ω` containing the boundary patch.

* **Piece 1** (`boundary_eq_of_bdist_eq`): equal boundary distances on `U × U`, `U ⊆ ℝ²` open,
  give equal induced boundary metrics `Ĥ(a, 0) = H(a, 0)` on `U`. Uses G5b C1
  (`quadF_eq_of_riemDist_eq`, atlas-lean #1149).
* **Piece 2** (`returnTimesAgree_of_bdist_eq`): equal boundary distances give agreeing return
  times (`ReturnTimesAgree`), **assuming** `LocalChordsMinimize` for both metrics (a named
  hypothesis, not proved here): short chords from `(a, 0)` minimize length, every pair of nearby
  boundary points is joined by a minimizing chord, and the first variation formula
  `∇_a d(a, b) = -⟪H(a,0) w, ·⟫ / |(w, λ)|_g` holds along minimizing chords.
* **J3'' ** (`eq_near_of_analytic_of_bdist_eq`): with strict convexity of the boundary for `g` and
  real-analytic boundary normal forms (a **hypothesis**), equal boundary distances give `Ĥ = H`
  near the boundary point. This is the boundary-distance form of the local rigidity of
  Lassas–Sharafutdinov–Uhlmann (2003) for analytic metrics; it is a known result, machine-checked
  here under the stated hypotheses.

Still assumed: `LocalChordsMinimize` for both metrics; that both metrics are already in boundary
normal form in the same coordinates (existence of boundary normal coordinates is not used here).
-/

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap Matrix
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.BncBoundaryDistance3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
  MathlibExt.Analysis.ODE.BncGeodesicField MathlibExt.Analysis.ODE.BncJetDetermination
  MathlibExt.Analysis.ODE.BncAnalyticRigidity MathlibExt.Analysis.ODE.BncChordReparam
  MathlibExt.Analysis.Calculus.HadamardDivision

/-- The tangential space `ℝ²`. -/
abbrev V2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, x) ∈ ℝ² × ℝ` as the point `(x, a₀, a₁)` of `ℝ³` (normal coordinate first, as in
the semigeodesic gauge of `SemigeodesicGauge3D`). -/
def emb (a : V2) (x : ℝ) : Rd 3 := WithLp.toLp 2 ![x, a 0, a 1]

/-- The tangential part `(p₁, p₂)` of `p ∈ ℝ³`. -/
def tanPart (p : Rd 3) : V2 := WithLp.toLp 2 ![p 1, p 2]

/-- The standard basis of `ℝ²`. -/
noncomputable def e2 (i : Fin 2) : V2 := EuclideanSpace.single i 1

/-- Entries of the tangential block. -/
noncomputable def hEnt (H : V2 → ℝ → (V2 →L[ℝ] V2)) (p : Rd 3) (i j : Fin 2) : ℝ :=
  ⟪H (tanPart p) (p 0) (e2 j), e2 i⟫

/-- The matrix field of `dx₃² + ⟪H(x', x₃) ·, ·⟫` on `ℝ³`. -/
noncomputable def bncMat (H : V2 → ℝ → (V2 →L[ℝ] V2)) : AnisoMatR 3 := fun p =>
  !![1, 0, 0; 0, hEnt H p 0 0, hEnt H p 0 1; 0, hEnt H p 1 0, hEnt H p 1 1]

/-- Boundary distance between `(a, 0)` and `(b, 0)` for paths in `Ω`. -/
noncomputable def bdist (Ω : Set (Rd 3)) (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a b : V2) : ℝ :=
  riemDist Ω (bncMat H) (emb a 0) (emb b 0)

@[simp] theorem tanPart_emb (a : V2) (x : ℝ) : tanPart (emb a x) = a := by
  ext i; fin_cases i <;> simp [tanPart, emb]

@[simp] theorem emb_zero (a : V2) (x : ℝ) : emb a x 0 = x := by simp [emb]

theorem emb_add_smul (a w : V2) (t : ℝ) : emb a 0 + t • emb w 0 = emb (a + t • w) 0 := by
  ext i; fin_cases i <;> simp [emb]

theorem tanPart_eq (u : Rd 3) : tanPart u = u 1 • e2 0 + u 2 • e2 1 := by
  ext i; fin_cases i <;> simp [tanPart, e2]

theorem quadF_bncMat (H : V2 → ℝ → (V2 →L[ℝ] V2)) (p u : Rd 3) :
    quadF (bncMat H) p u = ⟪H (tanPart p) (p 0) (tanPart u), tanPart u⟫ + u 0 ^ 2 := by
  rw [tanPart_eq u]
  simp [quadF, bncMat, hEnt, dotProduct, mulVec, Fin.sum_univ_three, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right]
  ring

theorem quadF_bncMat_emb (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a w : V2) :
    quadF (bncMat H) (emb a 0) (emb w 0) = ⟪H a 0 w, w⟫ := by
  rw [quadF_bncMat]; simp

theorem quadF_bncMat_pos {H : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H) (p u : Rd 3)
    (hu : u ≠ 0) : 0 < quadF (bncMat H) p u := by
  rw [quadF_bncMat]
  by_cases ht : tanPart u = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0; apply hu
      have h1 : u 1 = 0 := by simpa [tanPart] using congrFun (congrArg WithLp.ofLp ht) 0
      have h2 : u 2 = 0 := by simpa [tanPart] using congrFun (congrArg WithLp.ofLp ht) 1
      ext i; fin_cases i <;> simp [h0, h1, h2]
    rw [ht, map_zero, inner_zero_left, zero_add]; positivity
  · have := hH.pos (tanPart p) (p 0) _ ht; positivity

theorem continuous_tanPart : Continuous tanPart := by
  unfold tanPart
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : Rd 3 => p 1; fun_prop
  · change Continuous fun p : Rd 3 => p 2; fun_prop

theorem continuous_bncMat {H : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H) :
    Continuous (bncMat H) := by
  have hc : Continuous (fun p : Rd 3 => unc2 H (tanPart p, p 0)) :=
    hH.smooth.continuous.comp (continuous_tanPart.prodMk (by fun_prop))
  have he : ∀ i j : Fin 2, Continuous (fun p => hEnt H p i j) := fun i j =>
    ((hc.clm_apply continuous_const).inner continuous_const)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> first | exact he _ _ | exact continuous_const

/-- Polarization: symmetric operators with the same quadratic form are equal. -/
theorem eq_of_quad_eq {T S : V2 →L[ℝ] V2} (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) (h : ∀ u, ⟪T u, u⟫ = ⟪S u, u⟫) : T = S := by
  ext1 u
  have key : ∀ v, ⟪T u - S u, v⟫ = 0 := by
    intro v
    have h1 := h (u + v)
    simp only [map_add, inner_add_left, inner_add_right] at h1
    have e1 : ⟪T v, u⟫ = ⟪T u, v⟫ := by rw [hT, real_inner_comm]
    have e2 : ⟪S v, u⟫ = ⟪S u, v⟫ := by rw [hS, real_inner_comm]
    rw [inner_sub_left]; linarith [h u, h v]
  have := key (T u - S u)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-! ## Piece 1: the boundary metric -/

/-- **Piece 1: equal boundary distances give equal boundary metrics.** If `Ω` is convex, contains
the boundary patch `U × {0}` (`U ⊆ ℝ²` open) and the boundary distances of two metrics in boundary
normal form agree on `U × U`, then `Ĥ(a, 0) = H(a, 0)` for every `a ∈ U`. -/
theorem boundary_eq_of_bdist_eq {Ω : Set (Rd 3)} (hΩ : Convex ℝ Ω) {U : Set V2} (hU : IsOpen U)
    (hUΩ : ∀ a ∈ U, emb a 0 ∈ Ω) {H Hh : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H)
    (hHh : IsBncMetric Hh) (hdist : ∀ a ∈ U, ∀ b ∈ U, bdist Ω H a b = bdist Ω Hh a b) :
    ∀ a ∈ U, Hh a 0 = H a 0 := by
  intro a ha
  set B := (fun a : V2 => emb a 0) '' U
  have hBΩ : B ⊆ Ω := by rintro _ ⟨b, hb, rfl⟩; exact hUΩ b hb
  have hdB : ∀ x ∈ B, ∀ y ∈ B, riemDist Ω (bncMat H) x y = riemDist Ω (bncMat Hh) x y := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩; exact hdist b hb c hc
  have hq : ∀ w : V2, ⟪H a 0 w, w⟫ = ⟪Hh a 0 w, w⟫ := by
    intro w
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), emb a 0 + t • emb w 0 ∈ B := by
      have hct : Continuous (fun t : ℝ => a + t • w) := by fun_prop
      have h0 : (fun t : ℝ => a + t • w) 0 ∈ U := by simpa using ha
      filter_upwards [nhdsWithin_le_nhds (hct.continuousAt.preimage_mem_nhds
        (hU.mem_nhds h0))] with t ht
      rw [emb_add_smul]; exact ⟨_, ht, rfl⟩
    have := quadF_eq_of_riemDist_eq hΩ hBΩ (continuous_bncMat hH) (continuous_bncMat hHh) hdB
      ⟨a, ha, rfl⟩ hev (quadF_bncMat_pos hH _) (quadF_bncMat_pos hHh _)
    rwa [quadF_bncMat_emb, quadF_bncMat_emb] at this
  exact eq_of_quad_eq (hHh.symm a 0) (hH.symm a 0) fun u => (hq u).symm

/-! ## Piece 2: return times from boundary distances, given minimizing chords -/

/-- The `g`-length `|(w, λ)|_g = √(⟪H(a, 0) w, w⟫ + λ²)` of the velocity `(w, λ)` at `(a, 0)`. -/
noncomputable def bSpeed (H : V2 → ℝ → (V2 →L[ℝ] V2)) (a w : V2) (lam : ℝ) : ℝ :=
  Real.sqrt (⟪H a 0 w, w⟫ + lam ^ 2)

/-- `γ` is a **chord** on `[0, s]`: a geodesic of `H` (state `(x', ẋ', x₃, ẋ₃)`) starting on the
boundary and pointing inward, inside `{x₃ > 0}` on `(0, s)` and back on the boundary at `s`. -/
def IsChord (H : V2 → ℝ → (V2 →L[ℝ] V2)) (γ : ℝ → V2 × V2 × ℝ × ℝ) (s : ℝ) : Prop :=
  0 < s ∧ IsGeodesicOn H γ s ∧ (γ 0).2.2.1 = 0 ∧ 0 < (γ 0).2.2.2 ∧ (γ s).2.2.1 = 0 ∧
    ∀ t ∈ Ioo 0 s, 0 < (γ t).2.2.1

/-- The chord `γ` on `[0, s]`, from `(a, 0)` with velocity `(w, λ)` to `(b, 0)`, **minimizes**:
its length `s |(w, λ)|_g` is the boundary distance `d(a, b)`, and the **first variation formula**
holds at its start: `a' ↦ d(a', b)` is differentiable at `a` with derivative
`z ↦ -⟪H(a, 0) w, z⟫ / |(w, λ)|_g` (minus the tangential part of the unit initial covector). -/
def ChordMinimizes (Ω : Set (Rd 3)) (H : V2 → ℝ → (V2 →L[ℝ] V2)) (γ : ℝ → V2 × V2 × ℝ × ℝ)
    (s : ℝ) : Prop :=
  bdist Ω H (γ 0).1 (γ s).1 = s * bSpeed H (γ 0).1 (γ 0).2.1 (γ 0).2.2.2 ∧
    HasFDerivAt (fun a' => bdist Ω H a' (γ s).1)
      (-(bSpeed H (γ 0).1 (γ 0).2.1 (γ 0).2.2.2)⁻¹ • innerSL ℝ (H (γ 0).1 0 (γ 0).2.1)) (γ 0).1

/-- **Named hypothesis: local chords minimize** (on the boundary patch `U`). Standard for a metric
near a strictly convex boundary point and `U` small; NOT proved here.
* `short`: for `a ∈ U` and `w ≠ 0`, for all small `λ > 0`, the chord from `(a, 0)` with velocity
  `(w, λ)` ends in `U` and minimizes (`ChordMinimizes`);
* `reach`: any two distinct points of `U` are joined by a minimizing chord. -/
structure LocalChordsMinimize (Ω : Set (Rd 3)) (H : V2 → ℝ → (V2 →L[ℝ] V2)) (U : Set V2) :
    Prop where
  short : ∀ a ∈ U, ∀ w : V2, w ≠ 0 → ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ γ s, IsChord H γ s →
    γ 0 = (a, w, 0, lam) → (γ s).1 ∈ U ∧ ChordMinimizes Ω H γ s
  reach : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ γ s, IsChord H γ s ∧ (γ 0).1 = a ∧ (γ s).1 = b ∧
    ChordMinimizes Ω H γ s

theorem bdist_self_le {Ω : Set (Rd 3)} (hΩ : Convex ℝ Ω) (H : V2 → ℝ → (V2 →L[ℝ] V2)) {a : V2}
    (ha : emb a 0 ∈ Ω) : bdist Ω H a a ≤ 0 := by
  have := riemDist_le_segment hΩ (bncMat H) (le_refl (0 : ℝ)) (v := (0 : Rd 3)) ha
    (by simpa using ha)
  simpa [bdist] using this

theorem bSpeed_pos {H : V2 → ℝ → (V2 →L[ℝ] V2)} (hH : IsBncMetric H) (a w : V2) {lam : ℝ}
    (hlam : 0 < lam) : 0 < bSpeed H a w lam := by
  have : 0 ≤ ⟪H a 0 w, w⟫ := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hH.pos a 0 w hw).le
  exact Real.sqrt_pos.2 (by positivity)

/-- **Piece 2: equal boundary distances give agreeing return times**, assuming
`LocalChordsMinimize` for both metrics on `U` (only `short` for `H` and `reach` for `Ĥ` are used).
Route: the `H`-chord from `a` with velocity `(w, λ)` ends at some `b ∈ U` and minimizes; the
`Ĥ`-chord from `a` to `b` minimizes too; equal distances near `(a, b)` give equal first variations,
so (with `Ĥ(a, 0) = H(a, 0)`) the two chords start in the same direction and have the same length;
the `Ĥ`-chord, reparametrized to start with velocity `(w, λ)`, is on the boundary at time `s`. -/
theorem returnTimesAgree_of_bdist_eq {Ω : Set (Rd 3)} (hΩ : Convex ℝ Ω) {U : Set V2}
    (hU : IsOpen U) (hUΩ : ∀ a ∈ U, emb a 0 ∈ Ω) {H Hh : V2 → ℝ → (V2 →L[ℝ] V2)}
    (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, bdist Ω H a b = bdist Ω Hh a b)
    (hcH : LocalChordsMinimize Ω H U) (hcHh : LocalChordsMinimize Ω Hh U) {a : V2} (ha : a ∈ U)
    {w : V2} (hw : w ≠ 0) : ReturnTimesAgree H Hh a w := by
  have h0 := boundary_eq_of_bdist_eq hΩ hU hUΩ hH hHh hdist a ha
  filter_upwards [hcH.short a ha w hw, self_mem_nhdsWithin] with lam hlam hlam0
  intro s hs γ γh hγ0 hγh0 hγ hγh hγs hpos
  have hch : IsChord H γ s := ⟨hs, hγ, by simp [hγ0], by simpa [hγ0] using hlam0, hγs, hpos⟩
  obtain ⟨hbU, hmin1, hder1⟩ := hlam γ s hch hγ0
  set b := (γ s).1 with hb
  rw [hγ0] at hmin1 hder1
  simp only at hmin1 hder1
  set σ := bSpeed H a w lam with hσ
  have hσ0 : 0 < σ := bSpeed_pos hH a w hlam0
  have hab : a ≠ b := by
    rintro hab
    have h1 := bdist_self_le hΩ H (hUΩ a ha)
    rw [← hab] at hmin1
    rw [hmin1] at h1
    nlinarith [mul_pos hs hσ0]
  obtain ⟨γ', s', hch', h'a, h'b, hmin2, hder2⟩ := hcHh.reach a ha b hbU hab
  set w' := (γ' 0).2.1
  set lam' := (γ' 0).2.2.2
  have hlam' : 0 < lam' := hch'.2.2.2.1
  have hγ'0 : γ' 0 = (a, w', 0, lam') := Prod.ext h'a (Prod.ext rfl (Prod.ext hch'.2.2.1 rfl))
  rw [h'a, h'b] at hmin2 hder2
  set σ' := bSpeed Hh a w' lam' with hσ'
  have hσ'0 : 0 < σ' := bSpeed_pos hHh a w' hlam'
  -- equal first variations
  have hev : (fun a' => bdist Ω H a' b) =ᶠ[𝓝 a] (fun a' => bdist Ω Hh a' b) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds ha) fun a' ha' => hdist a' ha' b hbU
  have hder2' := hder2.congr_of_eventuallyEq hev
  have hL := hder1.unique hder2'
  rw [h0] at hL
  have hunit : σ'⁻¹ • w' = σ⁻¹ • w := by
    have hz : ∀ z : V2, ⟪H a 0 (σ'⁻¹ • w' - σ⁻¹ • w), z⟫ = 0 := by
      intro z
      have := congrArg (fun L : V2 →L[ℝ] ℝ => L z) hL
      simp only [smul_apply, neg_smul, neg_apply, innerSL_apply_apply, smul_eq_mul] at this
      rw [map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]; linarith
    have hzero : H a 0 (σ'⁻¹ • w' - σ⁻¹ • w) = 0 := inner_self_eq_zero.1 (hz _)
    by_contra hne
    have := hH.pos a 0 _ (sub_ne_zero.2 hne)
    rw [hzero, inner_zero_left] at this
    exact lt_irrefl _ this
  have hσ'H : σ' = Real.sqrt (⟪H a 0 w', w'⟫ + lam' ^ 2) := by
    simp only [hσ', bSpeed, h0]
  have hpsd : ∀ u, 0 ≤ ⟪H a 0 u, u⟫ := fun u => by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hH.pos a 0 u hu).le
  rw [hσ'H] at hunit
  obtain ⟨hw', hl'⟩ := dir_eq_of_unit_eq hpsd hlam0 hlam' hunit
  rw [← hσ'H] at hw' hl'
  set μ := σ' / σ
  have hμ : 0 < μ := div_pos hσ'0 hσ0
  -- equal lengths
  have hlen : s * σ = s' * σ' := by rw [← hmin1, ← hmin2, hdist a ha b hbU]
  have hss : s = μ * s' := by
    simp only [μ]; field_simp; linarith
  rw [hss] at hγh ⊢
  refine depth_eq_zero_of_reparam hHh hμ hch'.1.le hch'.2.1 ?_ hch'.2.2.2.2.1 hγh hγh0
  rw [hγ'0, hw', hl']; rfl

/-! ## J3'': local rigidity from boundary distances (analytic boundary normal forms) -/

/-- **Local rigidity from equal boundary distances, for real-analytic boundary normal forms.**
Let `g = dx₃² + H` and `ĝ = dx₃² + Ĥ` be metrics in boundary normal form on `ℝ² × ℝ`, `Ω` convex
containing the boundary patch `U × {0}` (`U` open), and `y ∈ U`. Assume:
* equal boundary distances `d_g = d_ĝ` on `U × U` (paths in `Ω`);
* the boundary is strictly convex for `g` on `U`;
* `LocalChordsMinimize` for both metrics on `U` (**named hypothesis**);
* `H` and `Ĥ` are real-analytic at `(y, 0)` (**hypothesis**).
Then `Ĥ = H` on a neighbourhood of `(y, 0)`. Known result (Lassas–Sharafutdinov–Uhlmann 2003). -/
theorem eq_near_of_analytic_of_bdist_eq {Ω : Set (Rd 3)} (hΩ : Convex ℝ Ω) {U : Set V2}
    (hU : IsOpen U) (hUΩ : ∀ a ∈ U, emb a 0 ∈ Ω) {H Hh : V2 → ℝ → (V2 →L[ℝ] V2)}
    (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    (hdist : ∀ a ∈ U, ∀ b ∈ U, bdist Ω H a b = bdist Ω Hh a b)
    (hconv : ∀ a ∈ U, ∀ w : V2, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hcH : LocalChordsMinimize Ω H U) (hcHh : LocalChordsMinimize Ω Hh U) {y : V2} (hy : y ∈ U)
    (hHa : AnalyticAt ℝ (unc2 H) (y, 0)) (hHha : AnalyticAt ℝ (unc2 Hh) (y, 0)) :
    ∃ r > 0, ∀ a : V2, dist a y < r → ∀ x : ℝ, |x| < r → Hh a x = H a x :=
  eq_near_of_analytic_of_returnTimes hH hHh hU (boundary_eq_of_bdist_eq hΩ hU hUΩ hH hHh hdist)
    hconv (fun _ ha _ hw => returnTimesAgree_of_bdist_eq hΩ hU hUΩ hH hHh hdist hcH hcHh ha hw)
    hy hHa hHha

end MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
