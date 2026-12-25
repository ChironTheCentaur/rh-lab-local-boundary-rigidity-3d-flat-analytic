/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalSimpleCalibration3D
public import MathlibExt.Analysis.Scattering.ConformalExpOrigin3D
public import MathlibExt.Topology.Maps.ProperLocalHomeomorph
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected

/-!
# No Conjugate Points ⇒ the Exponential Map Is a Diffeomorphism (AH66E, rungs E3-E4)

For `g = e^{2μ} I` on an open set `U ⊆ closedBall 0 R`, the condition `IsSimpleOn` of rung C4
(`exp_p` a bijection from its punctured domain onto `U \ {p}` with onto derivative) follows from

* **no conjugate points** (`NoConjugatePointsOn`): `D exp_p(v)` is onto for every `v` in the
  domain (this is the `surj` field of `IsSimpleOn` itself);
* **convexity** (`IsPolarConvexOn`): a geodesic segment from `p ∈ U` that stays in `closure U`
  and ends in `U` stays in `U` (no geodesic of `U` touches `∂U` from inside and comes back:
  the consequence of a strictly convex boundary used in the classical proof);
* **non-trapping** (`IsNonTrappingOn`): every unit-speed geodesic from `p ∈ U` leaves `U` by
  time `T`;
* `U` **simply connected** (for instance convex: `isSimpleOn_of_noConjugatePoints_of_convex`).

The proof: `exp_p` on `D_p = {0} ∪ polarDomain p U` is a local diffeomorphism (rung E2 at `0`,
no conjugate points elsewhere), `D_p` is star-shaped (so connected) and bounded, and convexity
makes `exp_p : D_p → U` proper. A proper local homeomorphism onto a simply connected space is
bijective (rung E1, `MathlibExt.Topology.ProperLocalHomeomorph`); since `exp_p` is injective on
`D_p` and `exp_p 0 = p`, it carries `polarDomain p U` bijectively onto `U \ {p}`.

## Main results
* `expDomain`, `isOpen_expDomain`, `starConvex_expDomain`, `isBounded_expDomain`,
  `isCompact_expDomain_inter_preimage`.
* `bijOn_expPolar_expDomain`: `exp_p` is a bijection from `D_p` onto `U`.
* `isSimpleOn_of_noConjugatePoints`: no conjugate points + convexity + non-trapping +
  simply connected ⇒ `IsSimpleOn`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalMukhometov3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Topology.ProperLocalHomeomorph

section ExpDiffeo

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- **No conjugate points on `U`** (hypothesis): `D exp_p(v)` is onto on the whole domain. -/
def NoConjugatePointsOn (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ v ∈ polarDomain hμ hR p U, Surjective (fderiv ℝ (expPolar hμ hR p) v)

/-- **Geodesic convexity of `U`** (hypothesis): a polar geodesic segment from `p ∈ U` lying in
`closure U` with endpoint in `U` lies in `U`. -/
def IsPolarConvexOn (U : Set (Ed d)) : Prop :=
  ∀ p ∈ U, ∀ v : Ed d, v ≠ 0 → (∀ s ∈ Ioc (0 : ℝ) 1, expPolar hμ hR p (s • v) ∈ closure U) →
    expPolar hμ hR p v ∈ U → ∀ s ∈ Ioc (0 : ℝ) 1, expPolar hμ hR p (s • v) ∈ U

/-- **Non-trapping on `U`** (hypothesis): every unit-speed geodesic from a point of `U` leaves
`U` by time `T`. -/
def IsNonTrappingOn (U : Set (Ed d)) (T : ℝ) : Prop :=
  ∀ p ∈ U, ∀ θ : Ed d, conformalEnergy μ (p, θ) = 1 → ∃ t ∈ Ioc (0 : ℝ) T, (φ t (p, θ)).1 ∉ U

/-- The full domain of `exp_p` in `U`: the origin and the punctured domain. -/
def expDomain (p : Ed d) (U : Set (Ed d)) : Set (Ed d) := insert 0 (polarDomain hμ hR p U)

lemma smul_mem_polarDomain {p : Ed d} {U : Set (Ed d)} {v : Ed d}
    (hv : v ∈ polarDomain hμ hR p U) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    r • v ∈ polarDomain hμ hR p U := by
  refine ⟨smul_ne_zero hr.1.ne' hv.1, fun s hs => ?_⟩
  rw [smul_smul]
  exact hv.2 _ ⟨mul_pos hs.1 hr.1, by nlinarith [hs.1, hs.2, hr.1, hr.2]⟩

lemma starConvex_expDomain (p : Ed d) (U : Set (Ed d)) :
    StarConvex ℝ 0 (expDomain hμ hR p U) := by
  intro v hv a b ha hb hab
  rw [smul_zero, zero_add]
  rcases hb.eq_or_lt with rfl | hb'
  · rw [zero_smul]; exact mem_insert _ _
  rcases hv with rfl | hv
  · rw [smul_zero]; exact mem_insert _ _
  exact mem_insert_of_mem _ (smul_mem_polarDomain hμ hR hv ⟨hb', by linarith⟩)

lemma isOpen_polarDomain_of_isOpen {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U) :
    IsOpen (polarDomain hμ hR p U) := by
  set X := {v : Ed d // v ≠ 0}
  set G : X × ℝ → Ed d := fun z => (φ (z.2 * polarRadius μ p z.1) (p, polarDir μ p z.1)).1
  have hdir : Continuous fun x : X => polarDir μ p x.1 :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_polarDir x.2).comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => polarRadius μ p x.1 :=
    continuous_const.mul (continuous_norm.comp continuous_subtype_val)
  have hG : Continuous G := by
    have hin : Continuous fun z : X × ℝ =>
        (((p, polarDir μ p z.1.1) : Phase d), z.2 * polarRadius μ p z.1.1) :=
      (continuous_const.prodMk (hdir.comp continuous_fst)).prodMk
        (continuous_snd.mul (hrad.comp continuous_fst))
    exact continuous_fst.comp ((continuous_jointFlow hμ hR).comp hin)
  have hA := isOpen_setOf_forall_Icc hG hUo 0 1
  have heq : polarDomain hμ hR p U =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, G (x, l) ∈ U} := by
    ext v
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨⟨v, hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [expPolar_smul_eq hμ hR h] at this
      · simp only [G, ← h, zero_mul, conformalGeodesicFlow_zero]; exact hp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, fun s hs => ?_⟩
      rw [expPolar_smul_eq hμ hR hs.1]
      exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact isOpen_ne.isOpenMap_subtype_val _ hA

/-- A small ball around the origin lies in `D_p`. -/
lemma ball_subset_expDomain {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ ≤ R) : ∃ r > 0, ball (0 : Ed d) r ⊆ expDomain hμ hR p U := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hUo p hp
  obtain ⟨δ, hδ, hb⟩ := fderiv_expPolar_near_zero hμ hR hpR (ε := 1) one_pos
  set c := Real.exp (μ p)
  have hc : 0 < c := Real.exp_pos _
  set r := min (δ / c) (ρ / (2 * (1 + c)))
  have hr : 0 < r := lt_min (div_pos hδ hc) (by positivity)
  refine ⟨r, hr, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · rw [hv0]; exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨hv0, fun s hs => ?_⟩
  have hsv : s • v ≠ 0 := smul_ne_zero hs.1.ne' hv0
  have hnorm : ‖s • v‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    rw [mem_ball_zero_iff] at hv
    calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < r := by rw [one_mul]; exact hv
  have hN : polarRadius μ p (s • v) ≤ δ := by
    have : ‖s • v‖ ≤ δ / c := hnorm.le.trans (min_le_left _ _)
    rw [le_div_iff₀ hc] at this
    simp only [polarRadius]; linarith [mul_comm c ‖s • v‖]
  have h2 := (hb _ hsv hN).2
  refine hρU ?_
  rw [mem_ball, dist_eq_norm]
  have hle : ‖expPolar hμ hR p (s • v) - p‖ ≤ ‖s • v‖ + c * ‖s • v‖ := by
    calc _ = ‖(expPolar hμ hR p (s • v) - p - s • v) + s • v‖ := by congr 1; abel
      _ ≤ ‖expPolar hμ hR p (s • v) - p - s • v‖ + ‖s • v‖ := norm_add_le _ _
      _ ≤ 1 * polarRadius μ p (s • v) + ‖s • v‖ := by gcongr
      _ = ‖s • v‖ + c * ‖s • v‖ := by simp only [polarRadius, one_mul, c]; ring
  have : ‖s • v‖ < ρ / (2 * (1 + c)) := hnorm.trans_le (min_le_right _ _)
  have h1c : 0 < 1 + c := by linarith
  calc _ ≤ ‖s • v‖ + c * ‖s • v‖ := hle
    _ = (1 + c) * ‖s • v‖ := by ring
    _ < (1 + c) * (ρ / (2 * (1 + c))) := mul_lt_mul_of_pos_left this h1c
    _ < ρ := by
      rw [show (1 + c) * (ρ / (2 * (1 + c))) = ρ / 2 by field_simp]; linarith

lemma isOpen_expDomain {U : Set (Ed d)} (hUo : IsOpen U) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ ≤ R) : IsOpen (expDomain hμ hR p U) := by
  rw [isOpen_iff_mem_nhds]
  rintro v (rfl | hv)
  · obtain ⟨r, hr, hsub⟩ := ball_subset_expDomain hμ hR hUo hp hpR
    exact mem_of_superset (ball_mem_nhds _ hr) hsub
  · exact mem_of_superset ((isOpen_polarDomain_of_isOpen hμ hR hUo hp).mem_nhds hv)
      (subset_insert _ _)

lemma mapsTo_expPolar_expDomain {U : Set (Ed d)} {p : Ed d} (hp : p ∈ U) :
    MapsTo (expPolar hμ hR p) (expDomain hμ hR p U) U := by
  rintro v (rfl | hv)
  · rw [expPolar_zero]; exact hp
  · simpa using hv.2 1 ⟨one_pos, le_rfl⟩

/-- Non-trapping bounds the domain: `N(v) < T` on `polarDomain p U`. -/
lemma polarRadius_lt_of_nonTrapping {U : Set (Ed d)} {T : ℝ}
    (hNT : IsNonTrappingOn hμ hR U T) {p : Ed d} (hp : p ∈ U) {v : Ed d}
    (hv : v ∈ polarDomain hμ hR p U) : polarRadius μ p v < T := by
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, hout⟩ := hNT p hp (polarDir μ p v) (conformalEnergy_polarDir hv.1)
  have hN := polarRadius_pos (μ := μ) (p := p) hv.1
  have hs : t / polarRadius μ p v ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hN, (div_le_one hN).2 (ht.2.trans hle)⟩
  have := hv.2 _ hs
  rw [expPolar_smul_eq hμ hR hs.1, div_mul_cancel₀ _ hN.ne'] at this
  exact hout this

lemma isBounded_expDomain {U : Set (Ed d)} {T : ℝ} (hNT : IsNonTrappingOn hμ hR U T)
    {p : Ed d} (hp : p ∈ U) : Bornology.IsBounded (expDomain hμ hR p U) := by
  refine ((isBounded_closedBall (x := (0 : Ed d)) (r := T * Real.exp (-μ p))).subset ?_).insert 0
  intro v hv
  have h := polarRadius_lt_of_nonTrapping hμ hR hNT hp hv
  rw [mem_closedBall, dist_zero_right]
  simp only [polarRadius] at h
  rw [show ‖v‖ = Real.exp (μ p) * ‖v‖ * Real.exp (-μ p) by
    rw [mul_comm (Real.exp (μ p)), mul_assoc, ← Real.exp_add]; simp]
  exact mul_le_mul_of_nonneg_right h.le (Real.exp_pos _).le

lemma continuous_expPolar {p : Ed d} (hpR : ‖p‖ ≤ R) : Continuous (expPolar hμ hR p) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv; exact (hasStrictFDerivAt_expPolar_zero hμ hR hpR).continuousAt
  · exact (contDiffAt_expPolar hμ hR hv).continuousAt

/-- **Properness (E3).** Convexity and non-trapping make `D_p ∩ exp_p⁻¹ K` compact for every
compact `K ⊆ U`. -/
lemma isCompact_expDomain_inter_preimage {U : Set (Ed d)} {T : ℝ}
    (hconv : IsPolarConvexOn hμ hR U) (hNT : IsNonTrappingOn hμ hR U T) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ ≤ R) {K : Set (Ed d)} (hKU : K ⊆ U) (hK : IsCompact K) :
    IsCompact (expDomain hμ hR p U ∩ expPolar hμ hR p ⁻¹' K) := by
  have hc := continuous_expPolar hμ hR hpR
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isBounded_expDomain hμ hR hNT hp).subset inter_subset_left)
  refine isClosed_of_closure_subset fun v hv => ?_
  obtain ⟨x, hx, hxv⟩ := mem_closure_iff_seq_limit.1 hv
  have hfv : expPolar hμ hR p v ∈ K :=
    hK.isClosed.mem_of_tendsto ((hc.tendsto v).comp hxv) (Eventually.of_forall fun n => (hx n).2)
  refine ⟨?_, hfv⟩
  by_cases hv0 : v = 0
  · rw [hv0]; exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨hv0, hconv p hp v hv0 (fun s hs => ?_) (hKU hfv)⟩
  have hseg : ∀ n, expPolar hμ hR p (s • x n) ∈ U := fun n => by
    rcases (hx n).1 with h0 | hn
    · rw [h0, smul_zero, expPolar_zero]; exact hp
    · exact hn.2 s hs
  exact mem_closure_of_tendsto
    (((hc.tendsto (s • v)).comp ((tendsto_const_nhds.smul hxv) : Tendsto (fun n => s • x n)
      atTop (𝓝 (s • v))))) (Eventually.of_forall hseg)

/-- `exp_p` has an invertible strict derivative at every point of `D_p`: at `0` by rung E2,
elsewhere by no conjugate points. -/
lemma exists_hasStrictFDerivAt_expPolar {U : Set (Ed d)} (hconj : NoConjugatePointsOn hμ hR U)
    {p : Ed d} (hp : p ∈ U) (hpR : ‖p‖ ≤ R) :
    ∀ v ∈ expDomain hμ hR p U, ∃ f' : Ed d ≃L[ℝ] Ed d,
      HasStrictFDerivAt (expPolar hμ hR p) (f' : Ed d →L[ℝ] Ed d) v := by
  rintro v (rfl | hv)
  · exact ⟨ContinuousLinearEquiv.refl ℝ (Ed d), hasStrictFDerivAt_expPolar_zero hμ hR hpR⟩
  · have hsurj := hconj p hp v hv
    set A := fderiv ℝ (expPolar hμ hR p) v
    have hinj : Injective A :=
      LinearMap.injective_iff_surjective.2 (by exact hsurj)
    refine ⟨(LinearEquiv.ofBijective (A : Ed d →ₗ[ℝ] Ed d) ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ?_⟩
    have hd := contDiffAt_expPolar hμ hR (p := p) hv.1
    have h := hd.hasStrictFDerivAt (hd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
    have heq : ((LinearEquiv.ofBijective (A : Ed d →ₗ[ℝ] Ed d)
        ⟨hinj, hsurj⟩).toContinuousLinearEquiv : Ed d →L[ℝ] Ed d) = A := by
      ext x; rfl
    rw [heq]; exact h

/-- **`exp_p` is a bijection from `D_p` onto `U`** under no conjugate points, convexity,
non-trapping and simple connectivity. -/
theorem bijOn_expPolar_expDomain {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUs : IsSimplyConnected U) (hconj : NoConjugatePointsOn hμ hR U)
    (hconv : IsPolarConvexOn hμ hR U) (hNT : IsNonTrappingOn hμ hR U T) {p : Ed d} (hp : p ∈ U)
    (hpR : ‖p‖ ≤ R) : BijOn (expPolar hμ hR p) (expDomain hμ hR p U) U :=
  bijOn_of_hasStrictFDerivAt_of_proper (isOpen_expDomain hμ hR hUo hp hpR)
    ((StarConvex.isPathConnected (starConvex_expDomain hμ hR p U)
      (mem_insert _ _)).isConnected.isPreconnected) ⟨0, mem_insert _ _⟩ hUo hUs
    (mapsTo_expPolar_expDomain hμ hR hp) (exists_hasStrictFDerivAt_expPolar hμ hR hconj hp hpR)
    (fun _ hKU hK => isCompact_expDomain_inter_preimage hμ hR hconv hNT hp hpR hKU hK)

/-- **No conjugate points ⇒ simple (AH66E).** On an open simply connected `U ⊆ closedBall 0 R`,
no conjugate points, geodesic convexity and non-trapping give `IsSimpleOn`: `exp_p` is a
bijection from its punctured domain onto `U \ {p}` with onto derivative, for every `p ∈ U`. -/
theorem isSimpleOn_of_noConjugatePoints {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUs : IsSimplyConnected U) (hconj : NoConjugatePointsOn hμ hR U)
    (hconv : IsPolarConvexOn hμ hR U) (hNT : IsNonTrappingOn hμ hR U T) :
    IsSimpleOn hμ hR U where
  isOpen := hUo
  subset_ball := hUb
  bijOn p hp := by
    have hpR : ‖p‖ ≤ R := by simpa using hUb hp
    have hB := bijOn_expPolar_expDomain hμ hR hUo hUs hconj hconv hNT hp hpR
    have hne : ∀ v ∈ polarDomain hμ hR p U, expPolar hμ hR p v ≠ p := fun v hv h => by
      have := hB.injOn (mem_insert_of_mem _ hv) (mem_insert _ _)
        (by rw [h, expPolar_zero])
      exact hv.1 this
    refine ⟨fun v hv => ⟨hB.mapsTo (mem_insert_of_mem _ hv), hne v hv⟩,
      hB.injOn.mono (subset_insert _ _), fun y hy => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hB.surjOn hy.1
    rcases hv with rfl | hv
    · exact absurd (expPolar_zero hμ hR p) hy.2
    · exact ⟨v, hv, rfl⟩
  surj := hconj

/-- Convex form: on an open convex nonempty `U ⊆ closedBall 0 R`, no conjugate points, geodesic
convexity and non-trapping give `IsSimpleOn`. -/
theorem isSimpleOn_of_noConjugatePoints_of_convex {U : Set (Ed d)} {T : ℝ} (hUo : IsOpen U)
    (hUb : U ⊆ closedBall 0 R) (hUc : Convex ℝ U) (hUne : U.Nonempty)
    (hconj : NoConjugatePointsOn hμ hR U) (hconv : IsPolarConvexOn hμ hR U)
    (hNT : IsNonTrappingOn hμ hR U T) : IsSimpleOn hμ hR U := by
  have : ContractibleSpace U := hUc.contractibleSpace hUne
  exact isSimpleOn_of_noConjugatePoints hμ hR hUo hUb
    (show SimplyConnectedSpace U from inferInstance)
    hconj hconv hNT

end ExpDiffeo

end MathlibExt.Analysis.Scattering.ConformalMukhometov3D
