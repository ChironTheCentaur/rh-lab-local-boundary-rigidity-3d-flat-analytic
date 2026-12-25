/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.BncGeodesicField
public import MathlibExt.Analysis.ODE.TubeExistence
public import MathlibExt.Analysis.ODE.BaseJetStep
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Boundary jets of a metric from return times (boundary normal form)

Piece J3e-3 of the boundary jet determination (BR2 rung J). Two metrics `g = dx₃² + ⟪H ·, ·⟫`
and `ĝ = dx₃² + ⟪Ĥ ·, ·⟫` in boundary normal form on `V × ℝ` (`IsBncMetric`), the boundary
`{x₃ = 0}`, the inside `{x₃ > 0}`.

**Data** (`ReturnTimesAgree H Ĥ y w`): for all small `λ > 0`, whenever the `g`-geodesic from
`(y, 0)` with velocity `(w, λ)` first returns to the boundary at time `s`, the `ĝ`-geodesic with the
same initial data is on the boundary at time `s`. Equal lens data (equal exit times) imply it.

**Result** (`jetCoeff_eq_zero_of_returnTimes`): on an open set `U` of boundary points where
`H(·, 0) = Ĥ(·, 0)` (equal induced boundary metrics, assumed), the boundary is strictly convex for
`g` (`⟪∂ₓ₃H(a, 0) w, w⟫ < 0` for `w ≠ 0`), and the return times agree for every direction, every
normal jet coefficient of `Ĥ - H` vanishes at every `a ∈ U`.

The data are used only near each boundary point: the `x₃^k` remainder is cut off in the
tangential variable (`cutoffMetric`), and the rescaled geodesics stay in the region where the
cut-off metric is `Ĥ` (`exists_return_cutoff`).

## Main results

* `hasDerivAt_unrescale`: the inverse of the parabolic rescaling, on a time interval.
* `base_eq_zero_of_return`: the base step `k = 1` with constructed solutions.
* `quadForm_eq_zero_of_returnTimes`: one step of the induction.
* `jetCoeff_eq_zero_of_returnTimes`: all normal jets agree on `U`.
-/

@[expose] public section

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.ODE.BncJetDetermination

open MathlibExt.Analysis.Calculus.HadamardDivision MathlibExt.Analysis.ODE.RescaledJetStep
  MathlibExt.Analysis.ODE.RescaledSecondOrder MathlibExt.Analysis.ODE.TubeExistence
  MathlibExt.Analysis.ODE.BaseJetStep MathlibExt.Analysis.ODE.BncGeodesicField
  MathlibExt.Analysis.ODE.UniformLinearization

section Rescale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inverse of the parabolic rescaling: `(a, b, u, U)(s/λ) ↦ (a, b, λ² u, λ U)`. -/
noncomputable def unrescale (lam : ℝ) (X : ℝ → V × V × ℝ × ℝ) (s : ℝ) : V × V × ℝ × ℝ :=
  ((X (s / lam)).1, (X (s / lam)).2.1, lam ^ 2 * (X (s / lam)).2.2.1, lam * (X (s / lam)).2.2.2)

/-- **Unrescaling.** A solution of the rescaled system with parameter `λ > 0` on `[0, T]` gives a
solution of the original system (`λ = 1`) on `[0, λ T]`. -/
theorem hasDerivAt_unrescale {A : V → ℝ → V → ℝ → V} {P : V → ℝ → V → ℝ → ℝ} {lam T : ℝ}
    (hlam : 0 < lam) {X : ℝ → V × V × ℝ × ℝ}
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (rescaledField A P lam (X t)) t) :
    ∀ s ∈ Icc 0 (lam * T), HasDerivAt (unrescale lam X)
      (rescaledField A P 1 (unrescale lam X s)) s := by
  intro s hs
  have hl0 : lam ≠ 0 := hlam.ne'
  have hst : s / lam ∈ Icc 0 T := by
    refine ⟨div_nonneg hs.1 hlam.le, ?_⟩
    rw [div_le_iff₀ hlam]; linarith [hs.2]
  have hlin : HasDerivAt (fun s : ℝ => s / lam) (1 / lam) s := by
    simpa using (hasDerivAt_id s).div_const lam
  have hc : HasDerivAt (fun s => X (s / lam)) ((1 / lam) • rescaledField A P lam (X (s / lam))) s :=
    (hX _ hst).scomp s hlin
  set M : (V × V × ℝ × ℝ) →L[ℝ] (V × V × ℝ × ℝ) :=
    (ContinuousLinearMap.id ℝ V).prodMap ((ContinuousLinearMap.id ℝ V).prodMap
      (((lam ^ 2) • ContinuousLinearMap.id ℝ ℝ).prodMap (lam • ContinuousLinearMap.id ℝ ℝ))) with hM
  have hd := M.hasFDerivAt.comp_hasDerivAt s hc
  have hfun : unrescale lam X = M ∘ fun s => X (s / lam) := by
    funext s'; simp [unrescale, hM, coe_prodMap', Prod.map]
  rw [hfun]
  convert hd using 1
  simp only [hM, Function.comp_apply, rescaledField, coe_prodMap', Prod.map, id_apply, smul_apply,
    Prod.smul_mk, smul_eq_mul, one_pow, one_mul, one_smul]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [smul_smul, hl0]
  · simp [smul_smul, hl0]
  · simp only; field_simp
  · simp only; field_simp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem unrescale_zero (lam : ℝ) {X : ℝ → V × V × ℝ × ℝ} {y w : V} (h : X 0 = (y, w, 0, 1)) :
    unrescale lam X 0 = (y, w, 0, lam) := by
  simp [unrescale, h]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem depth_unrescale {lam : ℝ} (hlam : 0 < lam) (X : ℝ → V × V × ℝ × ℝ) (t : ℝ) :
    (unrescale lam X (lam * t)).2.2.1 = lam ^ 2 * (X t).2.2.1 := by
  simp [unrescale, hlam.ne']

end Rescale

section Base

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The base step (`k = 1`) with constructed base solutions**, the analogue of
`forcing_eq_zero_of_return` for `jetCoeff_eq_zero_base`. -/
theorem base_eq_zero_of_return [FiniteDimensional ℝ V]
    {A B : V → ℝ → V → ℝ → V} {P Q : V → ℝ → V → ℝ → ℝ} {y w : V} {T : ℝ}
    (hA : ContDiff ℝ 1 (unc4 A)) (hP : ContDiff ℝ 1 (unc4 P)) (hB : ContDiff ℝ 1 (unc4 B))
    (hQ : ContDiff ℝ 1 (unc4 Q)) (hκ : P y 0 w 0 < 0) (hT : 2 / (-P y 0 w 0) < T)
    (hret : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ X : ℝ → V × V × ℝ × ℝ, X 0 = (y, w, 0, 1) →
      (∀ t ∈ Icc 0 T, HasDerivAt X (rescaledField A P lam (X t)) t) →
      ∀ τ, 0 < τ → τ < T → (X τ).2.2.1 = 0 → (∀ t ∈ Ioo 0 τ, 0 < (X t).2.2.1) →
      ∃ Xh : ℝ → V × V × ℝ × ℝ, Xh 0 = (y, w, 0, 1) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt Xh
          (rescaledField (fun a x b v => A a x b v + B a x b v)
            (fun a x b v => P a x b v + Q a x b v) lam (Xh t)) t) ∧
        (Xh τ).2.2.1 = 0) :
    Q y 0 w 0 = 0 := by
  classical
  set Ah : V → ℝ → V → ℝ → V := fun a x b v => A a x b v + B a x b v
  set Ph : V → ℝ → V → ℝ → ℝ := fun a x b v => P a x b v + Q a x b v
  let S : ℝ → (ℝ → V × V × ℝ × ℝ) × ℝ × (ℝ → V × V × ℝ × ℝ) → Prop := fun lam q =>
    (q.1 0 = (y, w, 0, 1) ∧ ∀ t ∈ Icc 0 T, HasDerivAt q.1 (rescaledField A P lam (q.1 t)) t) ∧
    (q.2.2 0 = (y, w, 0, 1) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt q.2.2 (rescaledField Ah Ph lam (q.2.2 t)) t) ∧
    (0 < q.2.1 ∧ (q.1 q.2.1).2.2.1 = 0 ∧ (q.2.2 q.2.1).2.2.1 = 0 ∧
      ∀ t ∈ Ioo 0 q.2.1, 0 < (q.1 t).2.2.1)
  have hE : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ q, S lam q := by
    filter_upwards [(eventually_firstReturn_rescaled hA hP hκ hT).filter_mono nhdsWithin_le_nhds,
      hret] with lam ⟨X, hX0, hX, τ, hτ0, hτT, hXτ, hpos⟩ hr
    obtain ⟨Xh, hXh0, hXh, hXhτ⟩ := hr X hX0 hX τ hτ0 hτT hXτ hpos
    exact ⟨(X, τ, Xh), ⟨hX0, hX⟩, ⟨hXh0, hXh⟩, hτ0, hXτ, hXhτ, hpos⟩
  have hpick : ∀ lam : ℝ, ∃ q, (∃ q', S lam q') → S lam q := by
    intro lam
    by_cases h : ∃ q', S lam q'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(fun _ => 0, 0, fun _ => 0), fun h' => absurd h' h⟩
  choose! q hq using hpick
  have hS : ∀ᶠ lam in 𝓝[>] (0 : ℝ), S lam (q lam) := by
    filter_upwards [hE] with lam hl using hq lam hl
  exact jetCoeff_eq_zero_base hA hP hB hQ hκ hT (X := fun lam => (q lam).1)
    (Xh := fun lam => (q lam).2.2) (τ := fun lam => (q lam).2.1)
    (by filter_upwards [hS] with lam hl using hl.1)
    (by filter_upwards [hS] with lam hl using hl.2.1)
    (by filter_upwards [hS] with lam hl using hl.2.2)

end Base

section Jets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Local return-time data** at the boundary point `y` in the direction `w`: for all small
`λ > 0`, whenever the `H`-geodesic from `(y, 0)` with velocity `(w, λ)` first returns to the
boundary `{x₃ = 0}` at time `s`, every `Ĥ`-geodesic with the same initial data (defined on
`[0, s]`) is on the boundary at time `s`. The geodesic system is the case `λ = 1` of
`rescaledField` (state `(x', ẋ', x₃, ẋ₃)`). -/
def ReturnTimesAgree (H Hh : V → ℝ → (V →L[ℝ] V)) (y w : V) : Prop :=
  ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ s : ℝ, 0 < s → ∀ γ γh : ℝ → V × V × ℝ × ℝ,
    γ 0 = (y, w, 0, lam) → γh 0 = (y, w, 0, lam) →
    (∀ t ∈ Icc 0 s, HasDerivAt γ (rescaledField (geoA H) (geoP H) 1 (γ t)) t) →
    (∀ t ∈ Icc 0 s, HasDerivAt γh (rescaledField (geoA Hh) (geoP Hh) 1 (γh t)) t) →
    (γ s).2.2.1 = 0 → (∀ t ∈ Ioo 0 s, 0 < (γ t).2.2.1) → (γh s).2.2.1 = 0

/-- Fields of two metrics agree where the metrics agree on an open set. -/
theorem geo_eq_of_eqOn {H1 H2 : V → ℝ → (V →L[ℝ] V)} {O : Set (V × ℝ)} (hO : IsOpen O)
    (h : EqOn (unc2 H1) (unc2 H2) O) {a : V} {x : ℝ} (hax : (a, x) ∈ O) (b : V) (v : ℝ) :
    geoA H1 a x b v = geoA H2 a x b v ∧ geoP H1 a x b v = geoP H2 a x b v := by
  have hev : unc2 H1 =ᶠ[𝓝 (a, x)] unc2 H2 := Filter.eventuallyEq_of_mem (hO.mem_nhds hax) h
  have hd := hev.fderiv_eq (𝕜 := ℝ)
  have hH : H1 a x = H2 a x := h hax
  refine ⟨?_, ?_⟩
  · simp only [geoA, dTan, dNor, normalDeriv, hd, hH]
  · simp only [geoP, dNor, normalDeriv, hd]

/-- **Return of the cut-off system.** Let `H̃` agree with `Ĥ` on `ball y ρ × ℝ`. If the return
times of `H` and `Ĥ` agree at `(y, w)`, then for all small `λ > 0` and every rescaled `H`-solution
from `(y, w, 0, 1)` with first return `τ < T`, some rescaled `H̃`-solution from `(y, w, 0, 1)`
exists on `[0, T]` and has depth `0` at `τ`. -/
theorem exists_return_cutoff {H Hh Ht : V → ℝ → (V →L[ℝ] V)} (hHt : IsBncMetric Ht) {y w : V}
    {ρ T : ℝ} (hρ : 0 < ρ) (hT0 : 0 ≤ T)
    (hagree : EqOn (unc2 Ht) (unc2 Hh) (ball y ρ ×ˢ univ)) (hlens : ReturnTimesAgree H Hh y w) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ X : ℝ → V × V × ℝ × ℝ, X 0 = (y, w, 0, 1) →
      (∀ t ∈ Icc 0 T, HasDerivAt X (rescaledField (geoA H) (geoP H) lam (X t)) t) →
      ∀ τ, 0 < τ → τ < T → (X τ).2.2.1 = 0 → (∀ t ∈ Ioo 0 τ, 0 < (X t).2.2.1) →
      ∃ Xh : ℝ → V × V × ℝ × ℝ, Xh 0 = (y, w, 0, 1) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt Xh (rescaledField (geoA Ht) (geoP Ht) lam (Xh t)) t) ∧
        (Xh τ).2.2.1 = 0 := by
  have hA : ContDiff ℝ 1 (unc4 (geoA Ht)) := (contDiff_geoA hHt).of_le (by exact_mod_cast le_top)
  have hP : ContDiff ℝ 1 (unc4 (geoP Ht)) :=
    (contDiff_geoP hHt.smooth).of_le (by exact_mod_cast le_top)
  set κ := -geoP Ht y 0 w 0
  set Y : ℝ → V × V × ℝ × ℝ := fun t => (y, w, t - κ * t ^ 2 / 2, 1 - κ * t) with hYdef
  have hYc : Continuous Y := by simp only [hYdef]; fun_prop
  have htube := eventually_exists_solution_tube (contDiff_rescaledField hA hP) hT0 hYc
    (fun t _ => hasDerivAt_parabola (geoA Ht) (geoP Ht) y w t) (ρ / 2) (by linarith)
  filter_upwards [htube.filter_mono nhdsWithin_le_nhds, hlens, self_mem_nhdsWithin] with
    lam ⟨Xh, hXh0, hXh⟩ hl hlam X hX0 hX τ hτ0 hτT hXτ hpos
  have hlam : 0 < lam := hlam
  have hXh0' : Xh 0 = (y, w, 0, 1) := by rw [hXh0]; simp [hYdef]
  refine ⟨Xh, hXh0', fun t ht => (hXh t ht).1, ?_⟩
  -- the cut-off solution stays where `H̃ = Ĥ`
  have hin : ∀ t ∈ Icc 0 T, ((Xh t).1, lam ^ 2 * (Xh t).2.2.1) ∈ ball y ρ ×ˢ (univ : Set ℝ) := by
    intro t ht
    refine ⟨?_, mem_univ _⟩
    have h := (hXh t ht).2
    have h1 : dist (Xh t).1 y ≤ ρ / 2 := by
      rw [dist_eq_norm] at h ⊢
      exact (norm_fst_le _).trans (by simpa [hYdef] using h)
    rw [mem_ball]; linarith
  have hXh' : ∀ t ∈ Icc 0 T, HasDerivAt Xh (rescaledField (geoA Hh) (geoP Hh) lam (Xh t)) t := by
    intro t ht
    have he := geo_eq_of_eqOn (isOpen_ball.prod isOpen_univ) hagree (hin t ht) (Xh t).2.1
      (lam * (Xh t).2.2.2)
    have : rescaledField (geoA Ht) (geoP Ht) lam (Xh t) =
        rescaledField (geoA Hh) (geoP Hh) lam (Xh t) := by
      simp only [rescaledField, he.1, he.2]
    rw [← this]; exact (hXh t ht).1
  -- unrescale both and apply the return-time data at `s = λ τ`
  have hsT : lam * τ ≤ lam * T := by nlinarith
  have hγ := hasDerivAt_unrescale hlam hX
  have hγh := hasDerivAt_unrescale hlam hXh'
  have key := hl (lam * τ) (by positivity) (unrescale lam X) (unrescale lam Xh)
    (unrescale_zero lam hX0) (unrescale_zero lam hXh0')
    (fun t ht => hγ t ⟨ht.1, ht.2.trans hsT⟩) (fun t ht => hγh t ⟨ht.1, ht.2.trans hsT⟩)
    (by rw [depth_unrescale hlam, hXτ, mul_zero])
    (by
      intro t ht
      have ht' : t / lam ∈ Ioo 0 τ := ⟨div_pos ht.1 hlam, by rw [div_lt_iff₀ hlam]; linarith [ht.2]⟩
      have := hpos _ ht'
      have he : t = lam * (t / lam) := by field_simp
      rw [he, depth_unrescale hlam]; positivity)
  rw [depth_unrescale hlam] at key
  have hl2 : lam ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp key).resolve_left hl2

omit [FiniteDimensional ℝ V] in
/-- `F(a, x)` is symmetric when `x^k F(a, x)` is a difference of symmetric operators. -/
theorem symm_of_pow_smul {H Hh : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H) (hHh : IsBncMetric Hh)
    {k : ℕ} {F : V × ℝ → (V →L[ℝ] V)} (hF : Continuous F) {a : V}
    (hΔ : ∀ x, Hh a x = H a x + x ^ k • F (a, x)) (x : ℝ) (u v : V) :
    ⟪F (a, x) u, v⟫ = ⟪u, F (a, x) v⟫ := by
  have hc : Continuous fun x : ℝ => ⟪F (a, x) u, v⟫ - ⟪u, F (a, x) v⟫ := by
    have : Continuous fun x : ℝ => F (a, x) := hF.comp (by fun_prop)
    fun_prop
  have h0 : ∀ x ∈ ({0}ᶜ : Set ℝ), ⟪F (a, x) u, v⟫ - ⟪u, F (a, x) v⟫ = 0 := by
    intro x hx
    have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
    have e1 := hHh.symm a x u v
    rw [hΔ x] at e1
    simp only [add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hH.symm a x u v] at e1
    have : x ^ k * (⟪F (a, x) u, v⟫ - ⟪u, F (a, x) v⟫) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hxk
  have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc continuous_const h0
  have hx := congrFun this x
  linarith

/-- **One step of the induction.** Let `Ĥ = H + x₃^k F` over `U × ℝ` (`k ≥ 1`, `F` smooth),
`y ∈ U`, `P(y, 0, w, 0) < 0`, and the return times agree at `(y, w)`. Then
`⟪F(y, 0) w, w⟫ = 0`. -/
theorem quadForm_eq_zero_of_returnTimes {H Hh : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H)
    (hHh : IsBncMetric Hh) {U : Set V} (hU : IsOpen U) {y : V} (hy : y ∈ U) {k : ℕ} (hk : 1 ≤ k)
    {F : V × ℝ → (V →L[ℝ] V)} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hΔ : ∀ a ∈ U, ∀ x, Hh a x = H a x + x ^ k • F (a, x)) {w : V}
    (hκ : geoP H y 0 w 0 < 0) (hlens : ReturnTimesAgree H Hh y w) :
    ⟪F (y, 0) w, w⟫ = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  let χ : ContDiffBump y := ⟨ε / 2, ε, by linarith, by linarith⟩
  have hχU : ∀ a, χ a ≠ 0 → a ∈ U := by
    intro a ha
    apply hball
    rw [← χ.support_eq]; exact ha
  set R : V → ℝ → (V →L[ℝ] V) := fun a x => χ a • F (a, x) with hRdef
  set Ht : V → ℝ → (V →L[ℝ] V) := fun a x => H a x + x ^ k • R a x with hHtdef
  have hRs : ContDiff ℝ (⊤ : ℕ∞) (unc2 R) :=
    (χ.contDiff.comp contDiff_fst).smul hF
  have hFs := fun a (ha : a ∈ U) => symm_of_pow_smul hH hHh hF.continuous (hΔ a ha)
  have hHt : IsBncMetric Ht := by
    refine ⟨?_, ?_, ?_⟩
    · exact hH.smooth.add ((contDiff_snd.pow k).smul hRs)
    · intro a x u v
      by_cases ha : χ a = 0
      · simp [hHtdef, hRdef, ha, hH.symm a x u v]
      · simp only [hHtdef, hRdef, add_apply, smul_apply, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial, hH.symm a x u v,
          hFs a (hχU a ha) x u v]
    · intro a x u hu
      have hp := hH.pos a x u hu
      by_cases ha : χ a = 0
      · simpa [hHtdef, hRdef, ha] using hp
      · have hq := hHh.pos a x u hu
        rw [hΔ a (hχU a ha)] at hq
        simp only [add_apply, smul_apply, inner_add_left, inner_smul_left, conj_trivial] at hq
        simp only [hHtdef, hRdef, add_apply, smul_apply, inner_add_left, inner_smul_left,
          conj_trivial]
        have h0 : 0 ≤ χ a := χ.nonneg
        have h1 : χ a ≤ 1 := χ.le_one
        have e : ⟪H a x u, u⟫ + x ^ k * (χ a * ⟪F (a, x) u, u⟫) =
            (1 - χ a) * ⟪H a x u, u⟫ + χ a * (⟪H a x u, u⟫ + x ^ k * ⟪F (a, x) u, u⟫) := by ring
        rw [e]
        rcases h1.lt_or_eq with h | h
        · have := mul_pos (sub_pos.2 h) hp
          have := mul_nonneg h0 hq.le
          linarith
        · rw [h]; simpa using hq
  have hagree : EqOn (unc2 Ht) (unc2 Hh) (ball y (ε / 2) ×ˢ univ) := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    have h1 : χ a = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall ha)
    simp [unc2, hHtdef, hRdef, h1, hΔ a (hball ((ball_subset_ball (by linarith)) ha))]
  have hχy : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
  set T := 2 / (-geoP H y 0 w 0) + 1 with hTdef
  have hT : 2 / (-geoP H y 0 w 0) < T := by linarith
  have hT0 : 0 ≤ T := by
    have : 0 < 2 / (-geoP H y 0 w 0) := div_pos two_pos (by linarith)
    linarith
  have hret := exists_return_cutoff (H := H) hHt (half_pos hε) hT0 hagree hlens
  have hA : ContDiff ℝ 1 (unc4 (geoA H)) := (contDiff_geoA hH).of_le (by exact_mod_cast le_top)
  have hP : ContDiff ℝ 1 (unc4 (geoP H)) :=
    (contDiff_geoP hH.smooth).of_le (by exact_mod_cast le_top)
  have heq : ∀ a x, Ht a x = H a x + x ^ k • R a x := fun _ _ => rfl
  have hQy : geoQ R k y 0 w 0 = (k / 2 : ℝ) * ⟪F (y, 0) w, w⟫ := by
    rw [geoQ_zero]; simp [hRdef, hχy]
  have hk0 : (k / 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`: the base step
    have hk1 : k = 1 := by omega
    subst hk1
    set B : V → ℝ → V → ℝ → V := fun a x b v => geoA Ht a x b v - geoA H a x b v
    set Q : V → ℝ → V → ℝ → ℝ := fun a x b v => geoP Ht a x b v - geoP H a x b v
    have hB : ContDiff ℝ 1 (unc4 B) :=
      ((contDiff_geoA hHt).sub (contDiff_geoA hH)).of_le (by exact_mod_cast le_top)
    have hQ : ContDiff ℝ 1 (unc4 Q) :=
      ((contDiff_geoP hHt.smooth).sub (contDiff_geoP hH.smooth)).of_le
        (by exact_mod_cast le_top)
    have hfA : (fun a x b v => geoA H a x b v + B a x b v) = geoA Ht := by
      funext a x b v; simp [B]
    have hfP : (fun a x b v => geoP H a x b v + Q a x b v) = geoP Ht := by
      funext a x b v; simp [Q]
    have key := base_eq_zero_of_return hA hP hB hQ hκ hT (by rw [hfA, hfP]; exact hret)
    have hPQ := geoP_add_pow hH.smooth hRs le_rfl heq y 0 w 0
    simp only [Q, hPQ, Nat.sub_self, pow_zero, one_mul, add_sub_cancel_left, hQy] at key
    exact (mul_eq_zero.mp key).resolve_left hk0
  · -- `k ≥ 2`: the forcing step
    have hfA : (fun a x b v => geoA H a x b v + x ^ (k - 1) • geoB H Ht R k a x b v) = geoA Ht := by
      funext a x b v; rw [geoA_add_pow hH hHt hRs hk heq]
    have hfP : (fun a x b v => geoP H a x b v + x ^ (k - 1) * geoQ R k a x b v) = geoP Ht := by
      funext a x b v; rw [geoP_add_pow hH.smooth hRs hk heq]
    have key := forcing_eq_zero_of_return hk2 hA hP (continuous_geoB hH hHt hRs k)
      (contDiff_geoQ hRs k).continuous hκ hT (by rw [hfA, hfP]; exact hret)
    rw [hQy] at key
    exact (mul_eq_zero.mp key).resolve_left hk0

/-- **Boundary jet determination from return times** (boundary normal form). Let `g = dx₃² + H`
and `ĝ = dx₃² + Ĥ` be metrics in boundary normal form on `V × ℝ`, and `U ⊆ V` open. Assume on `U`:
equal induced boundary metrics `Ĥ(a, 0) = H(a, 0)`, strict convexity of the boundary for `g`
(`⟪∂ₓ₃H(a, 0) w, w⟫ < 0` for `w ≠ 0`), and agreeing return times (`ReturnTimesAgree`) for every
direction `w ≠ 0`. Then every normal jet coefficient of `Ĥ - H` vanishes on `U`. -/
theorem jetCoeff_eq_zero_of_returnTimes {H Hh : V → ℝ → (V →L[ℝ] V)} (hH : IsBncMetric H)
    (hHh : IsBncMetric Hh) {U : Set V} (hU : IsOpen U) (h0 : ∀ a ∈ U, Hh a 0 = H a 0)
    (hconv : ∀ a ∈ U, ∀ w : V, w ≠ 0 → ⟪dNor H a 0 w, w⟫ < 0)
    (hlens : ∀ a ∈ U, ∀ w : V, w ≠ 0 → ReturnTimesAgree H Hh a w) :
    ∀ k : ℕ, ∀ a ∈ U, jetCoeff (unc2 Hh - unc2 H) k a = 0 := by
  set Δ := unc2 Hh - unc2 H with hΔdef
  have hΔs : ContDiff ℝ (⊤ : ℕ∞) Δ := hHh.smooth.sub hH.smooth
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [jetCoeff_zero, hΔdef, unc2, h0 a ha]
    set F := hdiv^[k] Δ with hFdef
    have hFs : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_iterate_hdiv hΔs k
    have hpow := eq_pow_smul_of_jetCoeff hΔs (U := U) (k := k) ih
    have hrel : ∀ a ∈ U, ∀ x, Hh a x = H a x + x ^ k • F (a, x) := by
      intro a ha x
      have := hpow a ha x
      simp only [hΔdef, Pi.sub_apply, unc2] at this
      rw [← this]; abel
    have hq : ∀ w : V, ⟪F (a, 0) w, w⟫ = 0 := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · have hκ : geoP H a 0 w 0 < 0 := by
          have := hconv a ha w hw
          simp only [geoP]; linarith
        exact quadForm_eq_zero_of_returnTimes hH hHh hU ha hk hFs hrel hκ (hlens a ha w hw)
    have hsym : (F (a, 0) : V →ₗ[ℝ] V).IsSymmetric := fun u v =>
      symm_of_pow_smul hH hHh hFs.continuous (hrel a ha) 0 u v
    have hzero : (F (a, 0) : V →ₗ[ℝ] V) = 0 := (hsym.inner_map_self_eq_zero).mp hq
    have : F (a, 0) = 0 := by
      ext u; exact congrArg (fun L : V →ₗ[ℝ] V => L u) hzero
    exact this

end Jets

end MathlibExt.Analysis.ODE.BncJetDetermination
