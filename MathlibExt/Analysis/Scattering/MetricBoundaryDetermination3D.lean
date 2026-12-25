/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D
public import MathlibExt.Analysis.Scattering.ConformalSantalo3D
public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/-!
# Boundary determination of the metric on the faces of a cube (G5b piece C1)

Boundary distances `d_g = riemDist (closure Q) g` on `∂Q × ∂Q` see the metric only up to
diffeomorphisms fixing `∂Q` (`boundary_rigidity_isometry_gauge_invariance`), so they cannot
determine `g` itself on `∂Q`. For small `ε`, `Φ(x) = x + ε f(x) e₀` with `f = ∏ⱼ (L²/4 - xⱼ²)` is a
diffeomorphism of the closed cube fixing `∂Q` pointwise, but `(Φ^* I)₀₀ = (1 + ε ∂₀ f)² ≠ 1` on
the open face `x₀ = L/2` (remark only; this example is not formalized here). What they DO
determine, with no convexity assumption on `g` (the cube's faces are flat, so strict convexity
fails), is the **tangential block** of `g` on every open face.

* `tendsto_riemDist_ray`: in any convex `Ω`, for a continuous metric field positive definite at
  `p ∈ Ω` and a direction `v` with `p + t v ∈ Ω` for small `t > 0`,
  `d_g(p, p + t v) / t → |v|_{g(p)}` as `t → 0⁺`. Upper bound: the straight segment. Lower bound:
  a tube-lemma comparison of `g` with `g(p)` near `p`, Cauchy–Schwarz against the covector of `v`,
  and a first-exit argument for curves leaving a small ball.
* `quadF_eq_of_riemDist_eq`: equal distances on `B × B` (`B ⊆ Ω`) give `|v|_{g₁(p)} = |v|_{g₂(p)}`
  for every direction `v` along which `p + t v` stays in `B`.
* `quadF_eq_of_riemDist_eq_face`, `faceTangential_eq_of_riemDist_eq`: on an open face `x_i = ±L/2`
  of the cube, `vᵀ g₁ v = vᵀ g₂ v` for all `v` with `v_i = 0`, hence `g₁ j k = g₂ j k` for
  `j, k ≠ i` (symmetric metrics).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D

open MeasureTheory Filter Topology Real Matrix Set Metric
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

/-- The quadratic form `uᵀ g(x) u`. -/
def quadF (g : AnisoMatR d) (x u : Rd d) : ℝ := dotProduct u.ofLp ((g x).mulVec u.ofLp)

/-- Symmetrised bilinear form `½ (uᵀ g(x) v + vᵀ g(x) u)`. -/
noncomputable def bilF (g : AnisoMatR d) (x u v : Rd d) : ℝ :=
  (dotProduct u.ofLp ((g x).mulVec v.ofLp) + dotProduct v.ofLp ((g x).mulVec u.ofLp)) / 2

lemma riemSpeed_eq (g : AnisoMatR d) (x u : Rd d) : riemSpeed g x u = Real.sqrt (quadF g x u) := rfl

lemma quadF_smul (g : AnisoMatR d) (x u : Rd d) (c : ℝ) :
    quadF g x (c • u) = c ^ 2 * quadF g x u := by
  simp only [quadF, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma bilF_self (g : AnisoMatR d) (x u : Rd d) : bilF g x u u = quadF g x u := by
  simp [bilF, quadF]

lemma quadF_sub_smul (g : AnisoMatR d) (x u v : Rd d) (l : ℝ) :
    quadF g x (u - l • v) = quadF g x u - 2 * l * bilF g x u v + l ^ 2 * quadF g x v := by
  simp only [quadF, bilF, WithLp.ofLp_sub, WithLp.ofLp_smul, mulVec_sub, mulVec_smul,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Cauchy–Schwarz for a positive semidefinite (not necessarily symmetric) matrix. -/
lemma bilF_le (g : AnisoMatR d) (x u v : Rd d) (hpsd : ∀ w, 0 ≤ quadF g x w)
    (hv : 0 < quadF g x v) :
    bilF g x u v ≤ Real.sqrt (quadF g x u) * Real.sqrt (quadF g x v) := by
  have h := hpsd (u - (bilF g x u v / quadF g x v) • v)
  rw [quadF_sub_smul] at h
  have hsq : bilF g x u v ^ 2 ≤ quadF g x u * quadF g x v := by
    have : 0 ≤ quadF g x u - bilF g x u v ^ 2 / quadF g x v := by
      have e : quadF g x u - 2 * (bilF g x u v / quadF g x v) * bilF g x u v +
          (bilF g x u v / quadF g x v) ^ 2 * quadF g x v =
          quadF g x u - bilF g x u v ^ 2 / quadF g x v := by
        field_simp; ring
      linarith
    rw [sub_nonneg, div_le_iff₀ hv] at this; linarith
  calc bilF g x u v ≤ |bilF g x u v| := le_abs_self _
    _ = Real.sqrt (bilF g x u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (quadF g x u * quadF g x v) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_mul (hpsd u) _

lemma riemSpeed_smul (g : AnisoMatR d) (x u : Rd d) (c : ℝ) :
    riemSpeed g x (c • u) = |c| * riemSpeed g x u := by
  rw [riemSpeed_eq, riemSpeed_eq, quadF_smul]
  by_cases h : 0 ≤ quadF g x u
  · rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  · replace h := lt_of_not_ge h
    rw [Real.sqrt_eq_zero'.2 h.le, Real.sqrt_eq_zero'.2]; · simp
    nlinarith [sq_nonneg c]

/-- The linear functional `u ↦ bilF g x u v`. -/
noncomputable def bilFL (g : AnisoMatR d) (x v : Rd d) : Rd d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => bilF g x u v
      map_add' := fun u w => by
        simp only [bilF, WithLp.ofLp_add, mulVec_add, dotProduct_add, add_dotProduct]; ring
      map_smul' := fun c u => by
        simp only [bilF, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, RingHom.id_apply]; ring }

@[simp] lemma bilFL_apply (g : AnisoMatR d) (x v u : Rd d) : bilFL g x v u = bilF g x u v := rfl

lemma continuous_quadF {g : AnisoMatR d} (hg : Continuous g) :
    Continuous (fun z : Rd d × Rd d => quadF g z.1 z.2) := by
  unfold quadF
  have h2 : Continuous (fun z : Rd d × Rd d => z.2.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  exact h2.dotProduct ((hg.comp continuous_fst).matrix_mulVec h2)

lemma continuous_riemSpeed {g : AnisoMatR d} (hg : Continuous g) :
    Continuous (fun z : Rd d × Rd d => riemSpeed g z.1 z.2) :=
  (continuous_quadF hg).sqrt


lemma exists_speed_lower {g : AnisoMatR d} (hg : Continuous g) {p : Rd d}
    (hpos : ∀ u, u ≠ 0 → 0 < quadF g p u) (hne : (sphere (0 : Rd d) 1).Nonempty) :
    ∃ c > 0, ∀ u ∈ sphere (0 : Rd d) 1, c < riemSpeed g p u := by
  have hc : Continuous (fun u : Rd d => riemSpeed g p u) :=
    (continuous_riemSpeed hg).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Rd d) 1).exists_isMinOn hne hc.continuousOn
  have hu₀0 : u₀ ≠ 0 := by
    intro h; rw [h] at hu₀; simp at hu₀
  have hpos₀ : 0 < riemSpeed g p u₀ := Real.sqrt_pos.2 (hpos u₀ hu₀0)
  refine ⟨riemSpeed g p u₀ / 2, by positivity, fun u hu => ?_⟩
  have := hmin hu
  simp only [mem_ofPred_eq] at this
  linarith

/-- Uniform comparison near `p` (tube lemma over the unit sphere, then homogeneity). -/
lemma exists_ball_speed {g : AnisoMatR d} (hg : Continuous g) (p : Rd d) {c η : ℝ}
    (hc : ∀ u ∈ sphere (0 : Rd d) 1, c < riemSpeed g p u) (hη : 0 < η) :
    ∃ r > 0, ∀ x ∈ closedBall p r, ∀ u : Rd d,
      c * ‖u‖ ≤ riemSpeed g x u ∧ riemSpeed g p u - η * ‖u‖ ≤ riemSpeed g x u := by
  have hS := continuous_riemSpeed hg
  have hev : ∀ᶠ x in 𝓝 p, ∀ u ∈ sphere (0 : Rd d) 1,
      c < riemSpeed g x u ∧ riemSpeed g p u - η < riemSpeed g x u := by
    refine (isCompact_sphere (0 : Rd d) 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have h1 : ∀ᶠ z : Rd d × Rd d in 𝓝 (p, u), c < riemSpeed g z.1 z.2 :=
      hS.continuousAt.eventually (lt_mem_nhds (hc u hu))
    have hD : Continuous (fun z : Rd d × Rd d => riemSpeed g z.1 z.2 - riemSpeed g p z.2) :=
      hS.sub (hS.comp (continuous_const.prodMk continuous_snd))
    have h2 : ∀ᶠ z : Rd d × Rd d in 𝓝 (p, u),
        -η < riemSpeed g z.1 z.2 - riemSpeed g p z.2 :=
      hD.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε / 2, by positivity, fun x hx u => ?_⟩
  have hxb : x ∈ ball p ε := by
    rw [mem_ball]; rw [mem_closedBall] at hx; linarith
  by_cases hu : u = 0
  · subst hu; simp [riemSpeed]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set w : Rd d := ‖u‖⁻¹ • u
  have hw : w ∈ sphere (0 : Rd d) 1 := by
    simp [w, norm_smul, hn.ne']
  have huw : u = ‖u‖ • w := by simp [w, smul_smul, hn.ne']
  obtain ⟨h1, h2⟩ := hball x hxb w hw
  have ex : riemSpeed g x u = ‖u‖ * riemSpeed g x w := by
    conv_lhs => rw [huw]
    rw [riemSpeed_smul, abs_of_pos hn]
  have ep : riemSpeed g p u = ‖u‖ * riemSpeed g p w := by
    conv_lhs => rw [huw]
    rw [riemSpeed_smul, abs_of_pos hn]
  rw [ex, ep]
  constructor <;> nlinarith


lemma hasDerivAt_clm_comp {γ : ℝ → Rd d} (hγ : ContDiff ℝ 1 γ) (Lf : Rd d →L[ℝ] ℝ) (s : ℝ) :
    HasDerivAt (fun t => Lf (γ t)) (Lf (deriv γ s)) s :=
  Lf.hasFDerivAt.comp_hasDerivAt s (hγ.differentiable one_ne_zero s).hasDerivAt

lemma integral_clm_deriv {γ : ℝ → Rd d} (hγ : ContDiff ℝ 1 γ) (Lf : Rd d →L[ℝ] ℝ) (a b : ℝ) :
    ∫ s in a..b, Lf (deriv γ s) = Lf (γ b) - Lf (γ a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_clm_comp hγ Lf s)
    ((Lf.continuous.comp (hγ.continuous_deriv le_rfl)).intervalIntegrable _ _)

lemma continuous_speed_curve {g : AnisoMatR d} (hg : Continuous g) {γ : ℝ → Rd d}
    (hγ : ContDiff ℝ 1 γ) : Continuous (fun s => riemSpeed g (γ s) (deriv γ s)) :=
  (continuous_riemSpeed hg).comp (hγ.continuous.prodMk (hγ.continuous_deriv le_rfl))

/-- **Lower bound for one admissible curve.** -/
lemma curve_lower {g : AnisoMatR d} (hg : Continuous g) {p v : Rd d} {c η r t : ℝ}
    (hpsd : ∀ w, 0 ≤ quadF g p w) (hS : 0 < riemSpeed g p v) (hc : 0 < c) (hη : 0 < η)
    (hr : 0 < r)
    (hball : ∀ x ∈ closedBall p r, ∀ u : Rd d,
      c * ‖u‖ ≤ riemSpeed g x u ∧ riemSpeed g p u - η * ‖u‖ ≤ riemSpeed g x u)
    (ht : 0 ≤ t) (htr : t * riemSpeed g p v ≤ c * r) {γ : ℝ → Rd d} (hγ0 : γ 0 = p)
    (hγ1 : γ 1 = p + t • v) (hγ : ContDiff ℝ 1 γ) :
    c / (c + η) * (t * riemSpeed g p v) ≤ riemCurveLen g γ 0 1 := by
  set S := riemSpeed g p v
  set f := fun s => riemSpeed g (γ s) (deriv γ s)
  have hf : Continuous f := continuous_speed_curve hg hγ
  have hf0 : ∀ s, 0 ≤ f s := fun s => Real.sqrt_nonneg _
  have hQv : 0 < quadF g p v := Real.sqrt_pos.1 hS
  have hκ1 : c / (c + η) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hκ0 : 0 ≤ c / (c + η) := by positivity
  by_cases hin : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ closedBall p r
  · -- the curve stays in the ball
    set ℓ : Rd d →L[ℝ] ℝ := (c / (c + η) / S) • bilFL g p v
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ℓ (deriv γ s) ≤ f s := by
      intro s hs
      obtain ⟨h1, h2⟩ := hball (γ s) (hin s hs) (deriv γ s)
      set u := deriv γ s
      have hcs : bilF g p u v ≤ riemSpeed g p u * S := bilF_le g p u v hpsd hQv
      have hb : bilF g p u v / S ≤ riemSpeed g p u := by rw [div_le_iff₀ hS]; linarith
      have hn : ‖u‖ ≤ f s / c := by rw [le_div_iff₀ hc]; linarith
      have key : bilF g p u v / S ≤ f s * ((c + η) / c) := by
        have : η * ‖u‖ ≤ η * (f s / c) := mul_le_mul_of_nonneg_left hn hη.le
        have e : f s * ((c + η) / c) = f s + η * (f s / c) := by field_simp
        rw [e]; linarith
      have hval : ℓ u = c / (c + η) * (bilF g p u v / S) := by
        simp [ℓ]; ring
      rw [hval]
      have hcη : 0 < c + η := by linarith
      calc c / (c + η) * (bilF g p u v / S) ≤ c / (c + η) * (f s * ((c + η) / c)) :=
            mul_le_mul_of_nonneg_left key hκ0
        _ = f s := by field_simp
    have hint := intervalIntegral.integral_mono_on (f := fun s => ℓ (deriv γ s)) zero_le_one
      ((ℓ.continuous.comp (hγ.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) _ _)
      (hf.intervalIntegrable _ _) hpt
    rw [integral_clm_deriv hγ ℓ, hγ0, hγ1] at hint
    have hval : ℓ (p + t • v) - ℓ p = c / (c + η) * (t * S) := by
      rw [← map_sub, add_sub_cancel_left]
      simp only [ℓ, smul_apply, bilFL_apply, map_smul, smul_eq_mul]
      rw [bilF_self]
      have : quadF g p v = S ^ 2 := (Real.sq_sqrt hQv.le).symm
      rw [this]; field_simp
    rw [hval] at hint
    exact hint
  · -- the curve leaves the ball: it is at least `c r` long
    push Not at hin
    obtain ⟨s₁, hs₁, hs₁out⟩ := hin
    set T := Icc (0 : ℝ) 1 ∩ {s | r ≤ ‖γ s - p‖}
    have hTc : IsClosed T := isClosed_Icc.inter
      (isClosed_le continuous_const ((hγ.continuous.sub continuous_const).norm))
    have hTne : T.Nonempty := ⟨s₁, hs₁, by
      rw [mem_closedBall, dist_eq_norm, not_le] at hs₁out; exact hs₁out.le⟩
    have hTb : BddBelow T := ⟨0, fun s hs => hs.1.1⟩
    set τ := sInf T
    have hτT : τ ∈ T := hTc.csInf_mem hTne hTb
    have hτr : r ≤ ‖γ τ - p‖ := hτT.2
    have hτ0 : 0 < τ := by
      rcases hτT.1.1.eq_or_lt with h | h
      · rw [← h, hγ0, sub_self, norm_zero] at hτr; linarith
      · exact h
    have hτ1 : τ ≤ 1 := hτT.1.2
    have hinτ : ∀ s ∈ Icc 0 τ, γ s ∈ closedBall p r := by
      have hsub : Ico 0 τ ⊆ {s | ‖γ s - p‖ ≤ r} := by
        intro s hs
        have : s ∉ T := notMem_of_lt_csInf hs.2 hTb
        simp only [T, mem_inter_iff, mem_Icc, mem_ofPred_eq, not_and, not_le] at this
        exact (this ⟨hs.1, hs.2.le.trans hτ1⟩).le
      have hC : IsClosed {s | ‖γ s - p‖ ≤ r} :=
        isClosed_le ((hγ.continuous.sub continuous_const).norm) continuous_const
      intro s hs
      rw [← closure_Ico hτ0.ne] at hs
      have := hC.closure_subset_iff.2 hsub hs
      rw [mem_closedBall, dist_eq_norm]; exact this
    set e : Rd d := ‖γ τ - p‖⁻¹ • (γ τ - p)
    have hnτ : 0 < ‖γ τ - p‖ := hr.trans_le hτr
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hnτ.ne']
    set ℓ : Rd d →L[ℝ] ℝ := c • innerSL ℝ e
    have hpt : ∀ s ∈ Icc (0 : ℝ) τ, ℓ (deriv γ s) ≤ f s := by
      intro s hs
      have h1 := (hball (γ s) (hinτ s hs) (deriv γ s)).1
      have : ⟪e, deriv γ s⟫ ≤ ‖deriv γ s‖ := by
        have := real_inner_le_norm e (deriv γ s); rwa [he, one_mul] at this
      simp only [ℓ, smul_apply, innerSL_apply_apply, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left this hc.le).trans h1
    have hint := intervalIntegral.integral_mono_on (f := fun s => ℓ (deriv γ s)) hτ0.le
      ((ℓ.continuous.comp (hγ.continuous_deriv le_rfl)).intervalIntegrable (μ := volume) _ _)
      (hf.intervalIntegrable _ _) hpt
    rw [integral_clm_deriv hγ ℓ, hγ0, ← map_sub] at hint
    have hval : ℓ (γ τ - p) = c * ‖γ τ - p‖ := by
      simp only [ℓ, e, smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [hval] at hint
    have hsplit : ∫ s in (0 : ℝ)..1, f s = (∫ s in (0 : ℝ)..τ, f s) + ∫ s in τ..1, f s :=
      (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)).symm
    have hrest : 0 ≤ ∫ s in τ..1, f s := intervalIntegral.integral_nonneg hτ1 fun s _ => hf0 s
    have hlen : riemCurveLen g γ 0 1 = ∫ s in (0 : ℝ)..1, f s := rfl
    have hSt : 0 ≤ t * S := mul_nonneg ht hS.le
    have : c * r ≤ c * ‖γ τ - p‖ := mul_le_mul_of_nonneg_left hτr hc.le
    calc c / (c + η) * (t * S) ≤ t * S := by nlinarith
      _ ≤ c * r := htr
      _ ≤ riemCurveLen g γ 0 1 := by rw [hlen, hsplit]; linarith


lemma psd_of_pos {g : AnisoMatR d} {p : Rd d} (hpos : ∀ u, u ≠ 0 → 0 < quadF g p u) (w : Rd d) :
    0 ≤ quadF g p w := by
  by_cases hw : w = 0
  · subst hw; simp [quadF]
  · exact (hpos w hw).le

lemma riemCurveLen_nonneg (g : AnisoMatR d) (γ : ℝ → Rd d) : 0 ≤ riemCurveLen g γ 0 1 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- The straight segment from `p` to `p + t • v`. -/
lemma admissible_segment {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) {p v : Rd d} {t : ℝ} (hp : p ∈ Ω)
    (hq : p + t • v ∈ Ω) :
    AdmissibleCurve Ω p (p + t • v) (fun s : ℝ => p + s • (t • v)) := by
  refine ⟨by simp, by simp, fun s hs => ?_, contDiff_const.add (contDiff_id.smul contDiff_const)⟩
  have := hΩ.add_smul_sub_mem hp hq hs
  simpa using this

lemma mem_admissible_segment {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) {p v : Rd d} {t : ℝ}
    (hp : p ∈ Ω) (hq : p + t • v ∈ Ω) :
    (fun s : ℝ => p + s • (t • v)) ∈ {γ | AdmissibleCurve Ω p (p + t • v) γ} :=
  admissible_segment hΩ hp hq

lemma deriv_segment (p w : Rd d) (s : ℝ) : deriv (fun s : ℝ => p + s • w) s = w := by
  have := ((hasDerivAt_id s).smul_const w).const_add p
  simpa using this.deriv

lemma riemDist_nonneg {Ω : Set (Rd d)} (g : AnisoMatR d) {p q : Rd d}
    (hne : {γ | AdmissibleCurve Ω p q γ}.Nonempty) : 0 ≤ riemDist Ω g p q :=
  le_csInf (hne.image _) (by rintro _ ⟨γ, _, rfl⟩; exact riemCurveLen_nonneg g γ)

lemma riemDist_le_segment {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) (g : AnisoMatR d) {p v : Rd d}
    {t : ℝ} (ht : 0 ≤ t) (hp : p ∈ Ω) (hq : p + t • v ∈ Ω) :
    riemDist Ω g p (p + t • v) ≤ t * ∫ s in (0 : ℝ)..1, riemSpeed g (p + s • (t • v)) v := by
  have h := csInf_le ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact riemCurveLen_nonneg g γ⟩
    (Set.mem_image_of_mem (fun γ => riemCurveLen g γ 0 1) (mem_admissible_segment hΩ hp hq))
  refine h.trans (le_of_eq ?_)
  simp only [riemCurveLen, deriv_segment, riemSpeed_smul, abs_of_nonneg ht]
  exact intervalIntegral.integral_const_mul _ _

lemma le_riemDist_of_forall {Ω : Set (Rd d)} (g : AnisoMatR d) {p q : Rd d} {m : ℝ}
    (hne : {γ | AdmissibleCurve Ω p q γ}.Nonempty)
    (h : ∀ γ, AdmissibleCurve Ω p q γ → m ≤ riemCurveLen g γ 0 1) : m ≤ riemDist Ω g p q :=
  le_csInf (hne.image _) (by rintro _ ⟨γ, hγ, rfl⟩; exact h γ hγ)

/-- **Distance along a ray from a boundary point.** In a convex set `Ω` (no strict convexity),
for a continuous metric field `g`, positive definite at `p`, and a direction `v` with
`p + t v ∈ Ω` for small `t > 0`: `d_g(p, p + t v) / t → |v|_{g(p)}` as `t → 0⁺`. -/
theorem tendsto_riemDist_ray {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) {g : AnisoMatR d}
    (hg : Continuous g) {p v : Rd d} (hp : p ∈ Ω) (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ Ω)
    (hpos : ∀ u, u ≠ 0 → 0 < quadF g p u) :
    Tendsto (fun t => riemDist Ω g p (p + t • v) / t) (𝓝[>] 0) (𝓝 (riemSpeed g p v)) := by
  set S := riemSpeed g p v
  have hpsd := psd_of_pos hpos
  have hpos_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases ha0 : a < 0
    · filter_upwards [hv, hpos_t] with t hvt ht
      exact ha0.trans_le
        (div_nonneg (riemDist_nonneg g ⟨_, mem_admissible_segment hΩ hp hvt⟩) ht.le)
    push Not at ha0
    have hS : 0 < S := ha0.trans_lt ha
    have hv0 : v ≠ 0 := by
      rintro rfl; simp [S, riemSpeed] at hS
    have hne : (sphere (0 : Rd d) 1).Nonempty :=
      ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv0]⟩
    obtain ⟨c, hc, hcS⟩ := exists_speed_lower hg hpos hne
    set η := c * (S - a) / (2 * S)
    have hη : 0 < η := by
      have : 0 < S - a := by linarith
      positivity
    obtain ⟨r, hr, hball⟩ := exists_ball_speed hg p hcS hη
    have hIoo : Ioo (0 : ℝ) (c * r / S) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hv, hIoo] with t hvt ht
    have htr : t * S ≤ c * r := by
      have := ht.2; rw [lt_div_iff₀ hS] at this; linarith
    have hlow : c / (c + η) * (t * S) ≤ riemDist Ω g p (p + t • v) :=
      le_riemDist_of_forall g ⟨_, mem_admissible_segment hΩ hp hvt⟩ fun γ hγ =>
        curve_lower hg hpsd hS hc hη hr hball ht.1.le htr hγ.1 hγ.2.1 hγ.2.2.2
    rw [lt_div_iff₀ ht.1]
    refine lt_of_lt_of_le ?_ hlow
    have hκ : a < c / (c + η) * S := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      have hη' : η * (2 * S) = c * (S - a) := by simp only [η]; field_simp
      have hpos3 : 0 < c * (2 * S - a) * (S - a) :=
        mul_pos (mul_pos hc (by linarith)) (by linarith)
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon (show 0 ≤ 2 * S by linarith)
      nlinarith
    nlinarith [ht.1]
  · set b' := (S + b) / 2
    have hcont : Continuous (fun x : Rd d => riemSpeed g x v) :=
      (continuous_riemSpeed hg).comp (continuous_id.prodMk continuous_const)
    have hev : ∀ᶠ x in 𝓝 p, riemSpeed g x v < b' :=
      hcont.continuousAt.eventually (gt_mem_nhds (by simp only [b']; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hIoo : Ioo (0 : ℝ) (δ / (‖v‖ + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hv, hIoo] with t hvt ht
    have hup := riemDist_le_segment hΩ g ht.1.le hp hvt
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, riemSpeed g (p + s • (t • v)) v ≤ b' := by
      intro s hs
      refine (hball _ ?_).le
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1.le]
      have h1 : t * ‖v‖ < δ := by
        have := ht.2; rw [lt_div_iff₀ (by positivity)] at this; nlinarith [norm_nonneg v]
      have h2 : s * (t * ‖v‖) ≤ 1 * (t * ‖v‖) :=
        mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht.1.le (norm_nonneg v))
      linarith
    have hint : ∫ s in (0 : ℝ)..1, riemSpeed g (p + s • (t • v)) v ≤ b' := by
      have := intervalIntegral.integral_mono_on zero_le_one
        ((hcont.comp (continuous_const.add
          (continuous_id.smul continuous_const))).intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable _ _) hpt
      simpa using this
    rw [div_lt_iff₀ ht.1]
    calc riemDist Ω g p (p + t • v) ≤ t * ∫ s in (0 : ℝ)..1, riemSpeed g (p + s • (t • v)) v := hup
      _ ≤ t * b' := mul_le_mul_of_nonneg_left hint ht.1.le
      _ < b * t := by simp only [b']; nlinarith [ht.1]


/-- **Boundary distances determine `|v|_g` along boundary directions.** If `d_{g₁} = d_{g₂}` on
`B × B` (`B ⊆ Ω`, `Ω` convex) and `p + t v ∈ B` for small `t > 0`, then
`|v|_{g₁(p)} = |v|_{g₂(p)}`. -/
theorem quadF_eq_of_riemDist_eq {Ω B : Set (Rd d)} (hΩ : Convex ℝ Ω) (hBΩ : B ⊆ Ω)
    {g₁ g₂ : AnisoMatR d} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdist : ∀ x ∈ B, ∀ y ∈ B, riemDist Ω g₁ x y = riemDist Ω g₂ x y) {p v : Rd d}
    (hp : p ∈ B) (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ B)
    (hpos₁ : ∀ u, u ≠ 0 → 0 < quadF g₁ p u) (hpos₂ : ∀ u, u ≠ 0 → 0 < quadF g₂ p u) :
    quadF g₁ p v = quadF g₂ p v := by
  have hvΩ : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ Ω := hv.mono fun t ht => hBΩ ht
  have h₁ := tendsto_riemDist_ray hΩ hg₁ (hBΩ hp) hvΩ hpos₁
  have h₂ := tendsto_riemDist_ray hΩ hg₂ (hBΩ hp) hvΩ hpos₂
  have h₁' : Tendsto (fun t => riemDist Ω g₂ p (p + t • v) / t) (𝓝[>] 0)
      (𝓝 (riemSpeed g₁ p v)) :=
    h₁.congr' (hv.mono fun t ht => by rw [hdist p hp _ ht])
  have := tendsto_nhds_unique h₁' h₂
  rw [riemSpeed_eq, riemSpeed_eq] at this
  exact (Real.sqrt_inj (psd_of_pos hpos₁ v) (psd_of_pos hpos₂ v)).1 this

lemma quadF_single (g : AnisoMatR d) (x : Rd d) (j : Fin d) :
    quadF g x (EuclideanSpace.single j 1) = g x j j := by
  simp [quadF, mulVec_single]

lemma quadF_single_add (g : AnisoMatR d) (x : Rd d) (j k : Fin d) :
    quadF g x (EuclideanSpace.single j 1 + EuclideanSpace.single k 1) =
      g x j j + g x j k + g x k j + g x k k := by
  simp only [quadF, WithLp.ofLp_add, mulVec_add, dotProduct_add, add_dotProduct]
  simp [mulVec_single]
  ring

/-- **Polarization**: symmetric matrices whose quadratic forms agree on a set of directions
closed under `e_j`, `e_j + e_k` agree in the `(j, k)` entry. -/
lemma entry_eq_of_quadF_eq {g₁ g₂ : AnisoMatR d} {x : Rd d} (hs₁ : (g₁ x).IsSymm)
    (hs₂ : (g₂ x).IsSymm) {j k : Fin d}
    (hj : quadF g₁ x (EuclideanSpace.single j 1) = quadF g₂ x (EuclideanSpace.single j 1))
    (hk : quadF g₁ x (EuclideanSpace.single k 1) = quadF g₂ x (EuclideanSpace.single k 1))
    (hjk : quadF g₁ x (EuclideanSpace.single j 1 + EuclideanSpace.single k 1) =
      quadF g₂ x (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)) :
    g₁ x j k = g₂ x j k := by
  rw [quadF_single, quadF_single] at hj hk
  rw [quadF_single_add, quadF_single_add] at hjk
  have e₁ : g₁ x k j = g₁ x j k := by simpa using congrFun (congrFun hs₁ j) k
  have e₂ : g₂ x k j = g₂ x j k := by simpa using congrFun (congrFun hs₂ j) k
  linarith


/-! ## The cube -/

lemma convex_openCube (L : ℝ) : Convex ℝ (openCube d L) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ < a * (L / 2) + b * (L / 2) :=
        add_lt_add (mul_lt_mul_of_pos_left hxj ha) (mul_lt_mul_of_pos_left hyj hb)
    _ = L / 2 := by rw [← add_mul, hab, one_mul]

lemma eventually_add_smul_mem_openFace {L : ℝ} {i : Fin d} {s : Bool} {y v : Rd d}
    (hy : y ∈ openFace L i s) (hv : v i = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • v ∈ openFace L i s := by
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin d, j ≠ i → |(y + t • v) j| < L / 2 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    have hc : Continuous (fun t : ℝ => |(y + t • v) j|) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
    have h0 : |(y + (0 : ℝ) • v) j| < L / 2 := by simpa using hy.2 j hj
    exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun t ht _ => ht
  filter_upwards [nhdsWithin_le_nhds hall] with t ht
  refine ⟨?_, ht⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, mul_zero, add_zero]
  exact hy.1

/-- **Tangential quadratic forms on an open face.** Equal boundary distances on the cube give
`vᵀ g₁(y) v = vᵀ g₂(y) v` at every point `y` of an open face `x_i = ±L/2` and every face-tangent
direction `v` (`v_i = 0`). Only continuity of `g₁, g₂` and positive definiteness at `y` are used. -/
theorem quadF_eq_of_riemDist_eq_face {L : ℝ} (hL : 0 < L) {g₁ g₂ : AnisoMatR d}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdist : ∀ x ∈ frontier (openCube d L), ∀ y ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ x y = riemDist (closure (openCube d L)) g₂ x y)
    {i : Fin d} {s : Bool} {y : Rd d} (hy : y ∈ openFace L i s)
    (hpos₁ : ∀ u, u ≠ 0 → 0 < quadF g₁ y u) (hpos₂ : ∀ u, u ≠ 0 → 0 < quadF g₂ y u)
    {v : Rd d} (hv : v i = 0) : quadF g₁ y v = quadF g₂ y v :=
  quadF_eq_of_riemDist_eq (convex_openCube L).closure frontier_subset_closure hg₁ hg₂ hdist
    (openFace_subset_frontier hL i s hy)
    ((eventually_add_smul_mem_openFace hy hv).mono fun _ h => openFace_subset_frontier hL i s h)
    hpos₁ hpos₂

/-- **Boundary determination of the tangential block (G5b piece C1).** If two continuous metric
fields on `ℝ^d`, symmetric and positive definite on the boundary, have the same boundary distance
function on the cube `Q_L` (`riemDist` in `closure Q_L`, between points of `∂Q_L`), then at every
point `y` of an open face `x_i = ±L/2` their tangential blocks agree: `g₁(y)_{jk} = g₂(y)_{jk}` for
all `j, k ≠ i`. (The normal entries are NOT determined: see the module docstring.) -/
theorem faceTangential_eq_of_riemDist_eq {L : ℝ} (hL : 0 < L) {g₁ g₂ : AnisoMatR d}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdist : ∀ x ∈ frontier (openCube d L), ∀ y ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ x y = riemDist (closure (openCube d L)) g₂ x y)
    {i : Fin d} {s : Bool} {y : Rd d} (hy : y ∈ openFace L i s)
    (hpos₁ : ∀ u, u ≠ 0 → 0 < quadF g₁ y u) (hpos₂ : ∀ u, u ≠ 0 → 0 < quadF g₂ y u)
    (hs₁ : (g₁ y).IsSymm) (hs₂ : (g₂ y).IsSymm) {j k : Fin d} (hj : j ≠ i) (hk : k ≠ i) :
    g₁ y j k = g₂ y j k := by
  have key : ∀ v : Rd d, v i = 0 → quadF g₁ y v = quadF g₂ y v := fun v hv =>
    quadF_eq_of_riemDist_eq_face hL hg₁ hg₂ hdist hy hpos₁ hpos₂ hv
  have hsj : (EuclideanSpace.single j (1 : ℝ) : Rd d) i = 0 := by simp [Ne.symm hj]
  have hsk : (EuclideanSpace.single k (1 : ℝ) : Rd d) i = 0 := by simp [Ne.symm hk]
  refine entry_eq_of_quadF_eq hs₁ hs₂ (key _ hsj) (key _ hsk) (key _ ?_)
  simp only [PiLp.add_apply, hsj, hsk, add_zero]

/-! ## Adapter: metrics given as inverses of cometrics (the G5b assembly's hypotheses) -/

section Cometric

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

variable {G : Ed d → Ed d →L[ℝ] Ed d} {g : AnisoMatR d}

lemma cometric_right_inv (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) (x : Rd d) (u : Rd d) :
    G x (WithLp.toLp 2 ((g x).mulVec u.ofLp)) = u := by
  have hsurj : Function.Surjective (g x).mulVec := fun w => ⟨(G x (WithLp.toLp 2 w)).ofLp, by
    simpa using hg x (WithLp.toLp 2 w)⟩
  have hinj : Function.Injective (g x).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (Matrix.mulVec_surjective_iff_isUnit.1 hsurj)
  have := hg x (WithLp.toLp 2 ((g x).mulVec u.ofLp))
  exact WithLp.ofLp_injective 2 (hinj this)

lemma cometric_dot (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (x u v : Rd d) :
    u.ofLp ⬝ᵥ (g x).mulVec v.ofLp = ⟪WithLp.toLp 2 ((g x).mulVec v.ofLp),
      G x (WithLp.toLp 2 ((g x).mulVec u.ofLp))⟫ := by
  rw [cometric_right_inv hg x u, EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma quadF_pos_of_cometric (hG : IsCometric G) (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (x : Rd d) (u : Rd d) (hu : u ≠ 0) : 0 < quadF g x u := by
  rw [quadF, cometric_dot hg]
  refine hG.pos x _ fun h => hu ?_
  rw [← cometric_right_inv hg x u, h, map_zero]

lemma isSymm_of_cometric (hG : IsCometric G) (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (x : Rd d) : (g x).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply]
  have h := fun a b : Fin d => cometric_dot hg x (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1)
  have e : ∀ a b : Fin d, (EuclideanSpace.single a (1 : ℝ) : Rd d).ofLp ⬝ᵥ
      (g x).mulVec (EuclideanSpace.single b (1 : ℝ) : Rd d).ofLp = g x a b := by
    intro a b; simp [mulVec_single]
  rw [← e, ← e, h, h, ← hG.symm, real_inner_comm]

lemma continuous_of_cometric (hG : IsCometric G)
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) : Continuous g := by
  have hmul : ∀ x, g x * clmToMat (G x) = 1 := by
    intro x; ext j k
    have := congrFun (hg x (EuclideanSpace.single k 1)) j
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, clmToMat, this]
    simp [Matrix.one_apply]
  have hM : Continuous (fun x => clmToMat (G x)) := by
    refine continuous_pi fun j => continuous_pi fun k => ?_
    simp only [clmToMat]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
      (hG.smooth.continuous.clm_apply continuous_const))
  have hgeq : g = fun x => (clmToMat (G x))⁻¹ :=
    funext fun x => (Matrix.inv_eq_left_inv (hmul x)).symm
  rw [hgeq, continuous_iff_continuousAt]
  intro x
  have hdet : (clmToMat (G x)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (hmul x)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine (continuousAt_matrix_inv _ ?_).comp hM.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hdet

/-- **C1 in the assembly's terms.** For metrics `g_k` inverse to smooth cometrics `G_k`
(`g_k · G_k = id`, the hypotheses `hg_k` of `unitTravelTime_eq_of_boundaryDist_eq_tangential`),
equal boundary distances on the cube give equal tangential blocks `g₁ j k = g₂ j k` (`j, k ≠ i`)
at every point of every open face `x_i = ±L/2`. -/
theorem faceTangential_eq_of_riemDist_eq_cometric {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {L : ℝ} (hL : 0 < L) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hdist : ∀ p ∈ frontier (openCube d L), ∀ p' ∈ frontier (openCube d L),
      riemDist (closure (openCube d L)) g₁ p p' = riemDist (closure (openCube d L)) g₂ p p')
    {i : Fin d} {s : Bool} {y : Rd d} (hy : y ∈ openFace L i s) {j k : Fin d} (hj : j ≠ i)
    (hk : k ≠ i) : g₁ y j k = g₂ y j k :=
  faceTangential_eq_of_riemDist_eq hL (continuous_of_cometric hG₁ hg₁)
    (continuous_of_cometric hG₂ hg₂) hdist hy (quadF_pos_of_cometric hG₁ hg₁ y)
    (quadF_pos_of_cometric hG₂ hg₂ y) (isSymm_of_cometric hG₁ hg₁ y)
    (isSymm_of_cometric hG₂ hg₂ y) hj hk

end Cometric

end MathlibExt.Analysis.Scattering.MetricBoundaryDetermination3D
