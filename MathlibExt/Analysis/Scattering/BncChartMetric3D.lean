/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BncCoordinates3D
public import MathlibExt.Analysis.Scattering.BncBoundaryDistance3D

/-!
# The metric in boundary normal coordinates is a bnc metric (BR2, handoff J8a)

`BncCoordinates3D` builds the boundary normal chart `ψ` of a smooth metric `g` and shows
`(ψ^*g)(∂₀, w) = w₀` near a boundary point. Here the rest of `ψ^*g`, its tangential block, is
packaged as a field `H : ℝ² → ℝ → (ℝ² →L ℝ²)` of the kind the boundary-distance theorems take:

* `chartTan`: the tangential block `⟪chartTan a t u, v⟫ = (ψ^*g)(ι u, ι v)` at `(t, a)`, with
  `ι u = (0, u₀, u₁)` (`inner_chartTan`); smooth in `(a, t)`, symmetric, positive semidefinite, and
  positive definite wherever `Dψ` is injective.
* `exists_bncMetric_of_chart`: there is an `IsBncMetric H` (smooth, symmetric, positive definite
  everywhere) such that, near `(y, 0)`,

    `(ψ^*g)(u, u) = quadF (bncMat H) (t, a) u`,

  i.e. in the chart, `g` is exactly the boundary normal form metric `bncMat H` of
  `BncBoundaryDistance3D`. `H` is `chartTan` near `(y, 0)`, blended into the identity far away by a
  smooth bump so that it is a global `IsBncMetric`.

A machine check of a classical construction; nothing here is new mathematics.

## What is not here
Boundary distances are not yet transported through `ψ` (handoff J8b).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BncChartMetric3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.BncCoordinates3D
open MathlibExt.Analysis.Scattering.BncBoundaryDistance3D
open MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
open MathlibExt.Analysis.ODE.BncGeodesicField

noncomputable section

local notation "E3" => Ed 3

/-! ## The tangential inclusion -/

/-- `ι u = (0, u₀, u₁)`. -/
def tanIncl : V2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (ev 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (ev 2)

lemma tanIncl_apply (a : V2) : tanIncl a = emb a 0 := by
  ext i; fin_cases i <;> simp [tanIncl, emb, ev_apply]

lemma decomp (u : E3) : u = u 0 • e0 + tanIncl (tanPart u) := by
  ext i; fin_cases i <;> simp [tanIncl, tanPart, e0_apply, ev_apply]

lemma decomp2 (u : V2) : u = u 0 • e2 0 + u 1 • e2 1 := by
  ext i; fin_cases i <;> simp [e2]

lemma tanIncl_zero (u : V2) : tanIncl u 0 = 0 := by simp [tanIncl, ev_apply]

lemma tanIncl_injective : Injective tanIncl := fun u v h => by
  have := congrArg tanPart h
  simpa [tanIncl_apply] using this

lemma emb_eq (z : V2 × ℝ) : emb z.1 z.2 = tanIncl z.1 + z.2 • e0 := by
  ext i; fin_cases i <;> simp [tanIncl, emb, e0_apply, ev_apply]

lemma contDiff_emb : ContDiff ℝ (⊤ : ℕ∞) (fun z : V2 × ℝ => emb z.1 z.2) := by
  simp_rw [emb_eq]
  exact (tanIncl.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

/-! ## The pulled-back metric -/

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- `(ψ^*g)_x(u, v) = g(ψ x)(Dψ(x) u, Dψ(x) v)`. -/
def pb (g : E3 → E3 →L[ℝ] E3) (x u v : E3) : ℝ :=
  ⟪g (bncMap hG hR x) (fderiv ℝ (bncMap hG hR) x u), fderiv ℝ (bncMap hG hR) x v⟫

/-- Entries of the tangential block. -/
def chartEnt (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) (i j : Fin 2) : ℝ :=
  pb hG hR g (emb a t) (tanIncl (e2 j)) (tanIncl (e2 i))

/-- The tangential block of `ψ^*g` at `(t, a)` as an operator on `ℝ²`. -/
def chartTan (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) : V2 →L[ℝ] V2 :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    chartEnt hG hR g a t i j • (EuclideanSpace.proj j).smulRight (e2 i)

lemma inner_chartTan (g : E3 → E3 →L[ℝ] E3) (a : V2) (t : ℝ) (u v : V2) :
    ⟪chartTan hG hR g a t u, v⟫ = pb hG hR g (emb a t) (tanIncl u) (tanIncl v) := by
  conv_rhs => rw [decomp2 u, decomp2 v]
  simp only [chartTan, chartEnt, pb, Fin.sum_univ_two]
  simp [e2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, map_add, map_smul]
  ring

include hG in
lemma contDiff_bncMap_top : ContDiff ℝ (⊤ : ℕ∞) (bncMap hG hR) :=
  contDiff_infty.2 fun n => contDiff_bncMap hG hR n

include hG in
lemma contDiff_fderiv_bncMap : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (bncMap hG hR)) :=
  (contDiff_bncMap_top hG hR).fderiv_right (by simp)

include hG in
lemma contDiff_pb {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (u v : E3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : V2 × ℝ => pb hG hR g (emb z.1 z.2) u v) := by
  have hE := contDiff_emb
  have hψ := (contDiff_bncMap_top hG hR).comp hE
  have hD := (contDiff_fderiv_bncMap hG hR).comp hE
  exact ((hg.smooth.comp hψ).clm_apply (hD.clm_apply contDiff_const)).inner ℝ
    (hD.clm_apply contDiff_const)

include hG in
lemma contDiff_chartTan {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) :
    ContDiff ℝ (⊤ : ℕ∞) (unc2 (chartTan hG hR g)) := by
  unfold unc2 chartTan chartEnt
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact (contDiff_pb hG hR hg _ _).smul contDiff_const

lemma pb_symm {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (x u v : E3) :
    pb hG hR g x u v = pb hG hR g x v u := by
  unfold pb; rw [hg.symm, real_inner_comm]

lemma pb_self_nonneg {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (x u : E3) :
    0 ≤ pb hG hR g x u u := by
  unfold pb
  by_cases h : fderiv ℝ (bncMap hG hR) x u = 0
  · rw [h]; simp
  · rw [real_inner_comm]; exact (hg.pos _ _ h).le

lemma pb_self_pos {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) {x : E3}
    (hx : Injective (fderiv ℝ (bncMap hG hR) x)) {u : E3} (hu : u ≠ 0) :
    0 < pb hG hR g x u u := by
  unfold pb
  rw [real_inner_comm]
  exact hg.pos _ _ fun h => hu (hx (by rw [h, map_zero]))

/-! ## The full pulled-back form from its tangential block -/

lemma pb_decomp {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) (x u : E3)
    (he : ∀ w, pb hG hR g x e0 w = w 0) :
    pb hG hR g x u u = u 0 ^ 2 + pb hG hR g x (tanIncl (tanPart u)) (tanIncl (tanPart u)) := by
  set w := tanIncl (tanPart u)
  have hu : u = u 0 • e0 + w := decomp u
  have key : ∀ c : ℝ, pb hG hR g x (c • e0 + w) (c • e0 + w) =
      c ^ 2 * pb hG hR g x e0 e0 + c * pb hG hR g x e0 w + c * pb hG hR g x w e0 +
        pb hG hR g x w w := fun c => by
    unfold pb
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    ring
  have h1 : pb hG hR g x u u = pb hG hR g x (u 0 • e0 + w) (u 0 • e0 + w) := by rw [← hu]
  have hw0 : w 0 = 0 := tanIncl_zero _
  rw [h1, key, he, he, pb_symm hG hR hg x w e0, he, hw0]
  simp [e0_apply]

/-! ## A global bnc metric -/

/-- `chartTan` blended into the identity: `H = chartTan + (1 - χ) id`. -/
def blendTan (g : E3 → E3 →L[ℝ] E3) (χ : V2 × ℝ → ℝ) (a : V2) (t : ℝ) : V2 →L[ℝ] V2 :=
  chartTan hG hR g a t + (1 - χ (a, t)) • ContinuousLinearMap.id ℝ V2

include hG in
/-- If `χ ≤ 1` is smooth and `Dψ` is injective wherever `χ ≠ 0`, the blend is a bnc metric:
smooth, symmetric, and positive definite everywhere. -/
theorem isBncMetric_blendTan {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) {χ : V2 × ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (h1 : ∀ z, χ z ≤ 1)
    (hinj : ∀ z, χ z ≠ 0 → Injective (fderiv ℝ (bncMap hG hR) (emb z.1 z.2))) :
    IsBncMetric (blendTan hG hR g χ) where
  smooth := by
    have : unc2 (blendTan hG hR g χ) =
        fun z => unc2 (chartTan hG hR g) z + (1 - χ z) • ContinuousLinearMap.id ℝ V2 := by
      funext z; rfl
    rw [this]
    exact (contDiff_chartTan hG hR hg).add ((contDiff_const.sub hχ).smul contDiff_const)
  symm := fun a x u v => by
    simp only [blendTan, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    congr 1
    rw [inner_chartTan, real_inner_comm (chartTan hG hR g a x v) u, inner_chartTan,
      pb_symm hG hR hg]
  pos := fun a x u hu => by
    simp only [blendTan, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, inner_chartTan]
    have hιu : tanIncl u ≠ 0 := fun h => hu (tanIncl_injective (by rw [h, map_zero]))
    have hpsd := pb_self_nonneg hG hR hg (emb a x) (tanIncl u)
    have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
    by_cases hlt : χ (a, x) < 1
    · have := mul_pos (sub_pos.2 hlt) huu
      linarith
    · have heq : χ (a, x) = 1 := le_antisymm (h1 _) (not_lt.1 hlt)
      have hpos := pb_self_pos hG hR hg (hinj (a, x) (by rw [heq]; norm_num)) hιu
      rw [heq, sub_self, zero_mul, add_zero]; exact hpos

/-! ## In boundary normal coordinates, `g` is a bnc metric -/

include hG in
/-- **The metric in boundary normal coordinates is a bnc metric.** Let `g` be a smooth metric with
cometric `G` (`g ∘ G = id`) and `y` a boundary point with `‖(0, y)‖ < R`. There is a global
`IsBncMetric H` such that, near `(y, 0)`, the pull-back of `g` by the boundary normal chart is the
boundary normal form `bncMat H`: `(ψ^*g)(u, u) = quadF (bncMat H) (t, a) u`. -/
theorem exists_bncMetric_of_chart {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g)
    (hgG : ∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) {y : V2} (hy : ‖emb y 0‖ < R) :
    ∃ H : V2 → ℝ → (V2 →L[ℝ] V2), IsBncMetric H ∧ ∃ ρ > 0, ∀ a : V2, ∀ t : ℝ,
      dist a y < ρ → |t| < ρ → ∀ u : E3,
        pb hG hR g (emb a t) u u = quadF (bncMat H) (emb a t) u := by
  set p := emb y 0
  have hp0 : p 0 = 0 := emb_zero y 0
  obtain ⟨δ, hδ, hconf⟩ := exists_ball_confined hG hR hp0 hy
  set E : V2 × ℝ → E3 := fun z => emb z.1 z.2
  have hEc : Continuous E := contDiff_emb.continuous
  have hDc : Continuous fun z => fderiv ℝ (bncMap hG hR) (E z) :=
    (contDiff_fderiv_bncMap hG hR).continuous.comp hEc
  set O : Set (V2 × ℝ) := ((fun z => fderiv ℝ (bncMap hG hR) (E z)) ⁻¹'
    range ((↑) : (E3 ≃L[ℝ] E3) → E3 →L[ℝ] E3)) ∩ E ⁻¹' ball p δ
  have hO : IsOpen O :=
    (ContinuousLinearEquiv.isOpen.preimage hDc).inter (isOpen_ball.preimage hEc)
  have hyO : ((y, 0) : V2 × ℝ) ∈ O := by
    refine ⟨⟨bncDerivEquiv hG hR hp0 hy.le, ContinuousLinearMap.ext fun w => rfl⟩, ?_⟩
    change dist p p < δ
    simpa using hδ
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hyO
  let χ : ContDiffBump ((y, 0) : V2 × ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hinj : ∀ z, χ z ≠ 0 → Injective (fderiv ℝ (bncMap hG hR) (emb z.1 z.2)) := fun z hz => by
    have hzs : z ∈ support χ := hz
    rw [χ.support_eq] at hzs
    have hzO := hrO (ball_subset_ball (by change r / 2 ≤ r; linarith) hzs)
    obtain ⟨e, he⟩ := hzO.1
    have he' : (e : E3 →L[ℝ] E3) = fderiv ℝ (bncMap hG hR) (E z) := he
    change Injective (fderiv ℝ (bncMap hG hR) (E z))
    rw [← he']; exact e.injective
  refine ⟨blendTan hG hR g χ, isBncMetric_blendTan hG hR hg χ.contDiff (fun z => χ.le_one)
    hinj, r / 4, by positivity, fun a t ha ht u => ?_⟩
  have hz : ((a, t) : V2 × ℝ) ∈ closedBall ((y, 0) : V2 × ℝ) (r / 4) := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le ha.le ht.le
  have hχ1 : χ (a, t) = 1 := χ.one_of_mem_closedBall hz
  have hzO : ((a, t) : V2 × ℝ) ∈ O := hrO (closedBall_subset_ball (by linarith) hz)
  have he : ∀ w, pb hG hR g (emb a t) e0 w = w 0 := fun w =>
    bncMap_pullback_e0 hG hR hgG (hconf _ hzO.2) w
  have hH : ∀ w, blendTan hG hR g χ a t w = chartTan hG hR g a t w := fun w => by
    simp [blendTan, hχ1]
  rw [pb_decomp hG hR hg _ u he, quadF_bncMat, tanPart_emb, emb_zero, hH, inner_chartTan, add_comm]

end

end MathlibExt.Analysis.Scattering.BncChartMetric3D
