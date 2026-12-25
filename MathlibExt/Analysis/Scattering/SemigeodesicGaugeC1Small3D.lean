/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
public import MathlibExt.Analysis.Scattering.ConformalExitTime3D
public import MathlibExt.Analysis.Scattering.MetricFieldDifference
public import MathlibExt.Analysis.ODE.FlowDifference

/-!
# The semigeodesic gauge of a nearly flat metric is nearly the identity (BR1 smallness)

Flat background `m = 0`, plane `x₀ = c = -L/2`, open cube `Q_L = openCube 3 L`, and a cometric
`G` that is `C^2`-close to the identity. Then on `Q_L`:

* (S1) `‖Dψ_G(x) - id‖ ≤ ε` for the semigeodesic gauge map `ψ_G = gaugeMap hG hR 0 c`;
* (S3) `|f_ij(x)| ≤ ε` for the gauged tensor `f = gaugeTensor hG hR g 0 c`, `g = G⁻¹`.

Route: `ψ_flat = id` on the cube (`gaugeMap_eq_self_of_segment`), so `Dψ_G - id = Dψ_G - Dψ_flat`,
and by the chain rule this is bounded by the difference of the joint derivatives of the two flows
(`norm_fderiv_jointFlow_sub_le`), i.e. by the order-1 and order-0 flow differences
(`flowDiffBound 1`) plus the field difference (`exists_fieldDiff`).

## Main results
* `norm_fderiv_jointFlow_sub_le` (generic flows).
* `norm_fderiv_gaugeMap_sub_le`, `fderiv_gaugeMap_flat`.
* `exists_gaugeSmall_C1`: (S1) and (S3).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D

open Real Metric Set Filter Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.ODE.FlowDifference
open MathlibExt.Analysis.Calculus.CompDifference

noncomputable section

/-! ## Joint derivative of a flow in `(q, t)` -/

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- A linear map on `E × ℝ` is controlled by its two partial maps. -/
theorem norm_clm_prod_le (A : E × ℝ →L[ℝ] E) :
    ‖A‖ ≤ ‖A.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + ‖A ((0 : E), (1 : ℝ))‖ := by
  refine A.opNorm_le_bound (by positivity) fun p => ?_
  have hp : A p = A.comp (ContinuousLinearMap.inl ℝ E ℝ) p.1 + p.2 • A ((0 : E), (1 : ℝ)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  rw [hp]
  refine (norm_add_le _ _).trans ?_
  have h1 := (A.comp (ContinuousLinearMap.inl ℝ E ℝ)).le_opNorm p.1
  have h2 : ‖p.2 • A ((0 : E), (1 : ℝ))‖ ≤ ‖A ((0 : E), (1 : ℝ))‖ * ‖p‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)
  have h3 : ‖A.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ * ‖p.1‖ ≤
      ‖A.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ * ‖p‖ :=
    mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
  nlinarith

/-- The two partials of the joint flow `F(q, t) = φ_t q`. -/
theorem fderiv_jointFlow_partials {V : E → E} {M K : ℝ≥0} (hM : ∀ x, ‖V x‖ ≤ M)
    (hK : LipschitzWith K V) (hV : IsBoundedContDiff 1 V) (q : E) (t : ℝ) :
    (fderiv ℝ (fun p : E × ℝ => odeGlobalFlow hM hK p.2 p.1) (q, t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ) = fderiv ℝ (odeGlobalFlow hM hK t) q ∧
      fderiv ℝ (fun p : E × ℝ => odeGlobalFlow hM hK p.2 p.1) (q, t) ((0 : E), (1 : ℝ)) =
        V (odeGlobalFlow hM hK t q) := by
  have hF : Differentiable ℝ (fun p : E × ℝ => odeGlobalFlow hM hK p.2 p.1) :=
    (odeGlobalFlow_contDiff 1 le_rfl hV hM hK).differentiable (by simp)
  constructor
  · have h := (hF (q, t)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t)
    exact (h.fderiv).symm
  · have hl : HasDerivAt (fun s : ℝ => ((q, s) : E × ℝ)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
    have h1 := (hF (q, t)).hasFDerivAt.comp_hasDerivAt t hl
    exact h1.unique (odeGlobalFlow_hasDerivAt hM hK q t)

/-- **The joint derivatives of two flows differ by at most the spatial-derivative difference
plus the velocity difference.** -/
theorem norm_fderiv_jointFlow_sub_le {V W : E → E} {MV KV MW KW : ℝ≥0}
    (hMV : ∀ x, ‖V x‖ ≤ MV) (hKV : LipschitzWith KV V) (hMW : ∀ x, ‖W x‖ ≤ MW)
    (hKW : LipschitzWith KW W) (hV : IsBoundedContDiff 1 V) (hW : IsBoundedContDiff 1 W)
    (q : E) (t : ℝ) :
    ‖fderiv ℝ (fun p : E × ℝ => odeGlobalFlow hMV hKV p.2 p.1) (q, t) -
        fderiv ℝ (fun p : E × ℝ => odeGlobalFlow hMW hKW p.2 p.1) (q, t)‖ ≤
      ‖fderiv ℝ (odeGlobalFlow hMV hKV t) q - fderiv ℝ (odeGlobalFlow hMW hKW t) q‖ +
        ‖V (odeGlobalFlow hMV hKV t q) - W (odeGlobalFlow hMW hKW t q)‖ := by
  obtain ⟨hV1, hV2⟩ := fderiv_jointFlow_partials hMV hKV hV q t
  obtain ⟨hW1, hW2⟩ := fderiv_jointFlow_partials hMW hKW hW q t
  refine (norm_clm_prod_le _).trans_eq ?_
  rw [ContinuousLinearMap.sub_comp, hV1, hW1, sub_apply, hV2, hW2]

end Joint

/-! ## The gauge map at `m = 0` -/

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-- The flat gauge function `m = 0`. -/
abbrev m0 : ℝ → ℝ := fun _ => 0

lemma gaugeTime_m0 (c s : ℝ) : gaugeTime m0 c s = s - c := by
  simp [gaugeTime]

lemma norm_gaugeInDeriv_le (x : E3) : ‖gaugeInDeriv m0 x‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  rw [gaugeInDeriv_apply]
  have hw0 : ‖w 0‖ ≤ ‖w‖ := PiLp.norm_apply_le w 0
  have he : ‖e0‖ = 1 := by simp [e0]
  have h1 : ‖w - w 0 • e0‖ ≤ 2 * ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, he, mul_one]; linarith
  simp only [Prod.norm_def, norm_zero, Real.exp_zero, one_mul]
  refine max_le (max_le h1 (by positivity)) ?_
  have : ‖w 0‖ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]
  simpa using this

/-- The `G`-dependent factor of `ψ_G`: the joint flow `F(q, t) = φ_t q`. -/
def jointFlow {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R) (p : P3 × ℝ) : P3 :=
  metricFlow hG hR p.2 p.1

/-- **Chain rule for the gauge map.** -/
theorem fderiv_gaugeMap_eq {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
    {m : ℝ → ℝ} (hm : Continuous m) (c : ℝ) (x : E3) :
    fderiv ℝ (gaugeMap hG hR m c) x =
      ((ContinuousLinearMap.fst ℝ E3 E3).comp
        (fderiv ℝ (jointFlow hG hR) (gaugeDatum m c x, gaugeTime m c (x 0)))).comp
          (gaugeInDeriv m x) := by
  have hF : Differentiable ℝ (jointFlow hG hR) :=
    (metricFlow_contDiff hG hR 1).differentiable (by simp)
  have h := ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp _
    (hF _).hasFDerivAt).comp x (hasFDerivAt_gaugeIn hm c x)
  exact h.fderiv

theorem norm_fderiv_gaugeMap_sub_le {G G' : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    (hG' : IsCometric G') {R : ℝ} (hR : 0 < R) (c : ℝ) (x : E3) :
    ‖fderiv ℝ (gaugeMap hG hR m0 c) x - fderiv ℝ (gaugeMap hG' hR m0 c) x‖ ≤
      2 * ‖fderiv ℝ (jointFlow hG hR) (gaugeDatum m0 c x, gaugeTime m0 c (x 0)) -
        fderiv ℝ (jointFlow hG' hR) (gaugeDatum m0 c x, gaugeTime m0 c (x 0))‖ := by
  rw [fderiv_gaugeMap_eq hG hR continuous_const, fderiv_gaugeMap_eq hG' hR continuous_const,
    ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul (norm_gaugeInDeriv_le x) ?_ (norm_nonneg _) (by norm_num)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E3 E3)

/-- A point of the closed cube `[-L/2, L/2]³` has norm `≤ L`. -/
lemma norm_le_of_abs_le {L : ℝ} (hL : 0 ≤ L) {y : E3} (hy : ∀ i, |y i| ≤ L / 2) : ‖y‖ ≤ L := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨hL, ?_⟩
  rw [Fin.sum_univ_three]
  have h : ∀ i, ‖y i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  nlinarith [h 0, h 1, h 2]

/-- **The flat gauge is the identity on the cube.** -/
theorem gaugeMap_flat_eq_self {L R : ℝ} (hR : 0 < R) (hRL : L ≤ R) {x : E3}
    (hx : ∀ i, |x i| ≤ L / 2) :
    gaugeMap (isCometric_flat 3) hR m0 (-(L / 2)) x = x := by
  have hL : 0 ≤ L := by have := (abs_nonneg (x 0)).trans (hx 0); linarith
  refine (gaugeMap_eq_self_of_segment (isCometric_flat 3) hR contDiff_const ?_ ?_ ?_).2
  · have := (abs_le.mp (hx 0)).1; linarith
  · intro s _
    refine Eventually.of_forall fun z => ?_
    simp only [flatCometric, heightCometric, conformalCometric, neg_mul]
    exact (by simp : Real.exp (-(2 * (0 : ℝ))) • ContinuousLinearMap.id ℝ E3 =
      ContinuousLinearMap.id ℝ E3).symm
  · intro s hs
    refine (norm_le_of_abs_le hL fun i => ?_).trans hRL
    simp only [linePoint, gaugeBase, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, e0_apply,
      smul_eq_mul]
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true, mul_one]
      have h0 := abs_le.mp (hx 0)
      rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
    · simp [hi, hx i]

theorem fderiv_gaugeMap_flat {L R : ℝ} (hR : 0 < R) (hRL : L ≤ R) {x : E3}
    (hx : x ∈ openCube 3 L) :
    fderiv ℝ (gaugeMap (isCometric_flat 3) hR m0 (-(L / 2))) x = ContinuousLinearMap.id ℝ E3 := by
  have hev : gaugeMap (isCometric_flat 3) hR m0 (-(L / 2)) =ᶠ[nhds x] fun y => y := by
    filter_upwards [(isOpen_openCube L).mem_nhds hx] with y hy
    exact gaugeMap_flat_eq_self hR hRL fun i => (hy i).le
  rw [hev.fderiv_eq, fderiv_fun_id]

/-! ## (S1) the `C¹` bound -/

section S1

/-- The bounds of the cut-off field used to build `metricFlow`. -/
lemma metricFlow_eq_odeGlobalFlow {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) (t : ℝ) (q : P3) :
    metricFlow hG hR t q = odeGlobalFlow
      (hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR
        (isCoerciveOn_metricHam hG R)).choose_spec.choose_spec.1
      (hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR
        (isCoerciveOn_metricHam hG R)).choose_spec.choose_spec.2 t q := rfl

lemma isBoundedContDiff_cutField {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) (n : ℕ) : IsBoundedContDiff n (cutField G hR) :=
  isBoundedContDiff_hamCutoffField (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) n

end S1

/-- **(S1) `C¹` smallness of the semigeodesic gauge.** For a cube of side `L ≤ R` and every
`ε > 0` there is `δ > 0` such that every cometric `G` with `‖D^k (G - id)‖ ≤ δ` for `k ≤ 2` has
`‖Dψ_G(x) - id‖ ≤ ε` on the open cube, `ψ_G` the semigeodesic gauge from the plane `x₀ = -L/2`. -/
theorem exists_fderiv_gaugeMap_sub_id_le {L R : ℝ} (_hL : 0 < L) (hR : 0 < R) (hRL : L ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G,
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      ∀ x ∈ openCube 3 L,
        ‖fderiv ℝ (gaugeMap hG hR m0 (-(L / 2))) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε := by
  -- field layer at order 1
  obtain ⟨CF, BF, hCF, hBF, hfield⟩ := exists_fieldDiff (d := 3) hR 1
  -- the flat field up to order 2
  have h0b := isBoundedContDiff_cutField (isCometric_flat 3) hR 2
  obtain ⟨B0, hB00, hB0⟩ := exists_uniform_bound h0b.2
  set B : ℝ := max BF B0 with hBdef
  obtain ⟨Cφ, hCφ, hflow⟩ := flowDiffBound 1 le_rfl P3 L B
  set K : ℝ := 2 * (Cφ + 1 + max B 0 * Cφ) * CF with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (1 / 4) (ε / (K + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun G hG hGb x hx => ?_⟩
  set δ := min (1 / 4) (ε / (K + 1))
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  obtain ⟨hdiff, hVGb⟩ := hfield G hG δ hδ4 hGb
  set η := CF * δ
  have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hη0 : 0 ≤ η := by positivity
  -- the bounds of the two flows
  set bG := hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
  set b0 := hamCutoffField_bounds (contDiff_metricHam (isCometric_flat 3).smooth) hR
    (isCoerciveOn_metricHam (isCometric_flat 3) R)
  have hMG := bG.choose_spec.choose_spec.1
  have hKG := bG.choose_spec.choose_spec.2
  have hM0 := b0.choose_spec.choose_spec.1
  have hK0' := b0.choose_spec.choose_spec.2
  -- time and datum
  set q := gaugeDatum m0 (-(L / 2)) x
  set t := gaugeTime m0 (-(L / 2)) (x 0)
  have ht : t ∈ Icc 0 L := by
    have := abs_lt.mp (hx 0)
    simp only [t, gaugeTime_m0]; constructor <;> linarith
  have hfl := hflow (cutField G hR) (cutField (flatCometric 3) hR) _ _ _ _ hMG hKG hM0 hK0' η
    ((contDiff_cutField hG hR).of_le (by exact_mod_cast le_top))
    (contDiff_infty.mp (contDiff_cutField (isCometric_flat 3) hR) _)
    (fun j _ hj y => (hVGb j hj y).trans (le_max_left _ _))
    (fun j _ hj y => (hB0 j hj y).trans (le_max_right _ _))
    hdiff t ht
  -- order 1 and order 0 differences
  have hD1 : ‖fderiv ℝ (metricFlow hG hR t) q - fderiv ℝ (metricFlow (isCometric_flat 3) hR t) q‖
      ≤ Cφ * η := by
    have := hfl 1 le_rfl q
    rwa [norm_iteratedFDeriv_succ_sub 0, norm_iteratedFDeriv_zero_sub] at this
  have hD0 : ‖metricFlow hG hR t q - metricFlow (isCometric_flat 3) hR t q‖ ≤ Cφ * η := by
    have := hfl 0 (Nat.zero_le _) q
    rwa [norm_iteratedFDeriv_zero_sub] at this
  -- velocity difference
  have hLip : LipschitzWith (⟨max B 0, le_max_right _ _⟩ : ℝ≥0) (cutField (flatCometric 3) hR) :=
    lipschitzWith_of_iteratedFDeriv_one_le
      ((contDiff_cutField (isCometric_flat 3) hR).of_le (by exact_mod_cast le_top))
      (fun y => (hB0 1 (by norm_num) y).trans (le_max_right _ _))
  have hvel : ‖cutField G hR (metricFlow hG hR t q) -
      cutField (flatCometric 3) hR (metricFlow (isCometric_flat 3) hR t q)‖ ≤
        η + max B 0 * (Cφ * η) := by
    set a := metricFlow hG hR t q
    set b := metricFlow (isCometric_flat 3) hR t q
    have e1 : ‖cutField G hR a - cutField (flatCometric 3) hR a‖ ≤ η := by
      have := hdiff 0 (Nat.zero_le _) a
      rwa [norm_iteratedFDeriv_zero] at this
    have e2 : ‖cutField (flatCometric 3) hR a - cutField (flatCometric 3) hR b‖ ≤
        max B 0 * (Cφ * η) := by
      have := hLip.dist_le_mul a b
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hD0 (le_max_right _ _))
    calc _ = ‖(cutField G hR a - cutField (flatCometric 3) hR a) +
          (cutField (flatCometric 3) hR a - cutField (flatCometric 3) hR b)‖ := by
            congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)
  -- joint derivative
  have hjoint := norm_fderiv_jointFlow_sub_le hMG hKG hM0 hK0'
    (isBoundedContDiff_cutField hG hR 1) (isBoundedContDiff_cutField (isCometric_flat 3) hR 1) q t
  have hψ := norm_fderiv_gaugeMap_sub_le hG (isCometric_flat 3) hR (-(L / 2)) x
  rw [fderiv_gaugeMap_flat hR hRL hx] at hψ
  have hJ : ‖fderiv ℝ (jointFlow hG hR) (q, t) -
      fderiv ℝ (jointFlow (isCometric_flat 3) hR) (q, t)‖ ≤ Cφ * η + (η + max B 0 * (Cφ * η)) :=
    hjoint.trans (add_le_add hD1 hvel)
  refine hψ.trans ?_
  calc 2 * ‖fderiv ℝ (jointFlow hG hR) (q, t) - fderiv ℝ (jointFlow (isCometric_flat 3) hR) (q, t)‖
      ≤ 2 * (Cφ * η + (η + max B 0 * (Cφ * η))) := by gcongr
    _ = K * δ := by simp only [η, hK]; ring
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-! ## (S3) the `C⁰` bound on the gauged tensor -/

/-- A left inverse of a map close to the identity is close to the identity. -/
theorem norm_inv_sub_id_le {A g : E3 →L[ℝ] E3} (hgA : g.comp A = ContinuousLinearMap.id ℝ E3)
    (hA : ‖A - ContinuousLinearMap.id ℝ E3‖ ≤ 1 / 2) :
    ‖g‖ ≤ 2 ∧ ‖g - ContinuousLinearMap.id ℝ E3‖ ≤ 2 * ‖A - ContinuousLinearMap.id ℝ E3‖ := by
  set a := ‖A - ContinuousLinearMap.id ℝ E3‖
  have heq : g - ContinuousLinearMap.id ℝ E3 = -(g.comp (A - ContinuousLinearMap.id ℝ E3)) := by
    rw [ContinuousLinearMap.comp_sub, hgA, ContinuousLinearMap.comp_id]; abel
  have hle : ‖g - ContinuousLinearMap.id ℝ E3‖ ≤ ‖g‖ * a := by
    rw [heq, norm_neg]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hg : ‖g‖ ≤ 1 + ‖g‖ * a := by
    have h1 : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := norm_le_norm_add_norm_sub' g (ContinuousLinearMap.id ℝ E3)
    have h2 : ‖g‖ ≤ ‖ContinuousLinearMap.id ℝ E3‖ + ‖g - ContinuousLinearMap.id ℝ E3‖ := by
      have := norm_add_le (ContinuousLinearMap.id ℝ E3) (g - ContinuousLinearMap.id ℝ E3)
      simpa using this
    linarith
  have ha0 : 0 ≤ a := norm_nonneg _
  have hg2 : ‖g‖ ≤ 2 := by nlinarith [norm_nonneg g]
  exact ⟨hg2, hle.trans (mul_le_mul_of_nonneg_right hg2 ha0)⟩

/-- `|⟨g P a, P b⟩ - ⟨a, b⟩| ≤ ‖g - id‖ ‖P‖² + 3 ‖P - id‖` for unit `a, b` and `‖P - id‖ ≤ 1`. -/
theorem abs_inner_pullback_sub_le (g P : E3 →L[ℝ] E3) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hP : ‖P - ContinuousLinearMap.id ℝ E3‖ ≤ 1) :
    |⟪g (P a), P b⟫ - ⟪a, b⟫| ≤
      ‖g - ContinuousLinearMap.id ℝ E3‖ * ‖P‖ ^ 2 + 3 * ‖P - ContinuousLinearMap.id ℝ E3‖ := by
  set D := P - ContinuousLinearMap.id ℝ E3
  set h := g - ContinuousLinearMap.id ℝ E3
  have hPa : P a = a + D a := by simp [D]
  have hPb : P b = b + D b := by simp [D]
  have hga : g (P a) = P a + h (P a) := by simp [h]
  have hsplit : ⟪g (P a), P b⟫ - ⟪a, b⟫ =
      ⟪h (P a), P b⟫ + (⟪D a, b⟫ + ⟪a, D b⟫ + ⟪D a, D b⟫) := by
    rw [hga, inner_add_left]
    rw [show ⟪P a, P b⟫ = ⟪a + D a, b + D b⟫ by rw [← hPa, ← hPb]]
    simp only [inner_add_left, inner_add_right]
    ring
  rw [hsplit]
  have e1 : |⟪h (P a), P b⟫| ≤ ‖h‖ * ‖P‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖h (P a)‖ ≤ ‖h‖ * ‖P‖ := by
      refine (h.le_opNorm _).trans ?_
      have := P.le_opNorm a; rw [ha, mul_one] at this
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have h2 : ‖P b‖ ≤ ‖P‖ := by have := P.le_opNorm b; rwa [hb, mul_one] at this
    calc _ ≤ ‖h‖ * ‖P‖ * ‖P‖ := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hDa : ‖D a‖ ≤ ‖D‖ := by have := D.le_opNorm a; rwa [ha, mul_one] at this
  have hDb : ‖D b‖ ≤ ‖D‖ := by have := D.le_opNorm b; rwa [hb, mul_one] at this
  have e2 : |⟪D a, b⟫| ≤ ‖D‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [hb, mul_one]; exact hDa)
  have e3 : |⟪a, D b⟫| ≤ ‖D‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [ha, one_mul]; exact hDb)
  have e4 : |⟪D a, D b⟫| ≤ ‖D‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖D a‖ * ‖D b‖ ≤ ‖D‖ * ‖D‖ := mul_le_mul hDa hDb (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖D‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖D‖ := mul_one _
  refine (abs_add_le _ _).trans (add_le_add e1 ?_)
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le ⟪D a, b⟫ ⟪a, D b⟫)
  linarith

lemma norm_ev (i : Fin 3) : ‖ev i‖ = 1 := by simp [ev]

lemma inner_ev (i j : Fin 3) : ⟪ev i, ev j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [ev]
  · simp [ev, EuclideanSpace.inner_single_left, h]

/-- **(S1) + (S3): `C¹` smallness of the gauge map and `C⁰` smallness of the gauged tensor.**
On the open cube of side `L ≤ R`, for every `ε > 0` there is `δ > 0` such that every cometric
`G = g⁻¹` with `‖D^k (G - id)‖ ≤ δ` (`k ≤ 2`) has `‖Dψ - id‖ ≤ ε` and `|f_ij| ≤ ε`. -/
theorem exists_gaugeSmall_C1 {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hRL : L ≤ R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ g : E3 → E3 →L[ℝ] E3,
      (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ) →
      ∀ x ∈ openCube 3 L,
        ‖fderiv ℝ (gaugeMap hG hR m0 (-(L / 2))) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε ∧
        ∀ i j : Fin 3, |gaugeTensor hG hR g m0 (-(L / 2)) i j x| ≤ ε := by
  set e : ℝ := min ε (min 1 (ε / 6)) with he
  have he0 : 0 < e := lt_min hε (lt_min one_pos (by positivity))
  obtain ⟨δ₁, hδ₁, hδ₁4, hS1⟩ := exists_fderiv_gaugeMap_sub_id_le hL hR hRL he0
  refine ⟨min δ₁ (ε / 16), lt_min hδ₁ (by positivity), fun G hG g hgG hGb x hx => ?_⟩
  set δ := min δ₁ (ε / 16)
  have hGb₁ : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k
      (fun y => G y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ₁ :=
    fun k hk x => (hGb k hk x).trans (min_le_left _ _)
  have hP := hS1 G hG hGb₁ x hx
  have hPe : ‖fderiv ℝ (gaugeMap hG hR m0 (-(L / 2))) x - ContinuousLinearMap.id ℝ E3‖ ≤ e := hP
  refine ⟨hPe.trans (min_le_left _ _), fun i j => ?_⟩
  set P := fderiv ℝ (gaugeMap hG hR m0 (-(L / 2))) x
  set y := gaugeMap hG hR m0 (-(L / 2)) x
  have hGy : ‖G y - ContinuousLinearMap.id ℝ E3‖ ≤ δ := by
    have := hGb 0 (Nat.zero_le _) y; rwa [norm_iteratedFDeriv_zero] at this
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans hδ₁4
  obtain ⟨-, hg⟩ := norm_inv_sub_id_le (hgG y) (hGy.trans (by linarith))
  have hP1 : ‖P - ContinuousLinearMap.id ℝ E3‖ ≤ 1 :=
    hPe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hPn : ‖P‖ ≤ 2 := by
    have := norm_add_le (ContinuousLinearMap.id ℝ E3) (P - ContinuousLinearMap.id ℝ E3)
    have h1 : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simp only [add_sub_cancel] at this
    linarith
  have hT : gaugeTensor hG hR g m0 (-(L / 2)) i j x = ⟪g y (P (ev i)), P (ev j)⟫ - ⟪ev i, ev j⟫ :=
      by
    simp only [gaugeTensor, gaugePullback, inner_ev, m0, mul_zero, Real.exp_zero]
    rfl
  rw [hT]
  refine (abs_inner_pullback_sub_le (g y) P (norm_ev i) (norm_ev j) hP1).trans ?_
  have e1 : ‖g y - ContinuousLinearMap.id ℝ E3‖ * ‖P‖ ^ 2 ≤ 2 * δ * 4 := by
    have : ‖P‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg P]
    exact mul_le_mul (hg.trans (by linarith)) this (by positivity) (by positivity)
  have e2 : 3 * ‖P - ContinuousLinearMap.id ℝ E3‖ ≤ 3 * (ε / 6) :=
    mul_le_mul_of_nonneg_left (hPe.trans ((min_le_right _ _).trans (min_le_right _ _))) (by
        norm_num)
  have hδε : δ ≤ ε / 16 := min_le_right _ _
  linarith

end

end MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
