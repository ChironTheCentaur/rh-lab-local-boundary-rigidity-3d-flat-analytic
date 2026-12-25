/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
public import MathlibExt.Analysis.Calculus.CompDifference

/-!
# Two nearby vector fields have nearby flows (BR1 smallness, piece P1)

For two bounded Lipschitz vector fields `V`, `W` on a complete normed space, with global flows
`φ^V`, `φ^W` (`odeGlobalFlow`), Grönwall's inequality gives

  `‖φ^V_t x - φ^W_t x‖ ≤ gronwallBound 0 K η t = η · gronwallBound 0 K 1 t`,

where `η = sup ‖V - W‖` and `K` is a Lipschitz constant of `W` alone (the estimate is asymmetric:
only the background field `W` needs a Lipschitz bound). This is order `0` of the induction that
bounds `D^k(φ^V_t - φ^W_t)`; the induction step uses the tangent lift `(y, A) ↦ (V y, DV(y) A)`.

## Main results
* `gronwallBound_zero_eq_mul`: `gronwallBound 0 K ε t = ε * gronwallBound 0 K 1 t`.
* `gronwallBound_zero_one_mono`: monotone in `t ≥ 0`.
* `norm_odeGlobalFlow_sub_le`: the order-`0` flow difference bound.
* `norm_odeGlobalFlow_sub_le_mul`: the same, `≤ η * gronwallBound 0 K 1 T` for `0 ≤ t ≤ T`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.ODE.FlowDifference

open Set Filter Topology NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Calculus.CompDifference

noncomputable section

/-- With zero initial error, the Grönwall bound is linear in the forcing. -/
theorem gronwallBound_zero_eq_mul (K ε t : ℝ) :
    gronwallBound 0 K ε t = ε * gronwallBound 0 K 1 t := by
  by_cases hK : K = 0
  · subst hK; simp [gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

theorem gronwallBound_zero_one_nonneg {K : ℝ} (hK : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gronwallBound 0 K 1 t := by
  rcases hK.eq_or_lt with h | h
  · subst h; simp [gronwallBound_K0, ht]
  · rw [gronwallBound_of_K_ne_0 h.ne']
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg h.le ht)
    have h2 : 0 ≤ 1 / K * (Real.exp (K * t) - 1) := mul_nonneg (by positivity) (by linarith)
    linarith

theorem gronwallBound_zero_one_mono {K : ℝ} (hK : 0 ≤ K) {s t : ℝ} (hst : s ≤ t) :
    gronwallBound 0 K 1 s ≤ gronwallBound 0 K 1 t := by
  rcases hK.eq_or_lt with h | h
  · subst h; simpa [gronwallBound_K0] using hst
  · simp only [gronwallBound_of_K_ne_0 h.ne']
    have : Real.exp (K * s) ≤ Real.exp (K * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst h.le)
    gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Order `0`.** If `‖V - W‖ ≤ η` everywhere and `W` is `K`-Lipschitz, then the flows from
the same point stay within `gronwallBound 0 K η t` for `t ≥ 0`. -/
theorem norm_odeGlobalFlow_sub_le {V W : E → E} {MV KV MW KW : ℝ≥0}
    (hMV : ∀ x, ‖V x‖ ≤ MV) (hKV : LipschitzWith KV V)
    (hMW : ∀ x, ‖W x‖ ≤ MW) (hKW : LipschitzWith KW W) {L : ℝ≥0} (hL : LipschitzWith L W)
    {η : ℝ} (hη : ∀ x, ‖V x - W x‖ ≤ η) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖odeGlobalFlow hMV hKV t x - odeGlobalFlow hMW hKW t x‖ ≤ gronwallBound 0 L η t := by
  set e : ℝ → E := fun s => odeGlobalFlow hMV hKV s x - odeGlobalFlow hMW hKW s x with he
  have hd : ∀ s, HasDerivAt e
      (V (odeGlobalFlow hMV hKV s x) - W (odeGlobalFlow hMW hKW s x)) s := fun s =>
    (odeGlobalFlow_hasDerivAt hMV hKV x s).sub (odeGlobalFlow_hasDerivAt hMW hKW x s)
  have h0 : ‖e 0‖ ≤ 0 := by simp [he, odeGlobalFlow_zero]
  have hb : ∀ s ∈ Ico (0 : ℝ) t,
      ‖V (odeGlobalFlow hMV hKV s x) - W (odeGlobalFlow hMW hKW s x)‖ ≤
        L * ‖e s‖ + η := by
    intro s _
    set a := odeGlobalFlow hMV hKV s x
    set b := odeGlobalFlow hMW hKW s x
    have hsplit : V a - W b = (V a - W a) + (W a - W b) := by abel
    rw [hsplit]
    have hl : ‖W a - W b‖ ≤ L * ‖a - b‖ := by
      have := hL.dist_le_mul a b
      rwa [dist_eq_norm, dist_eq_norm] at this
    calc ‖(V a - W a) + (W a - W b)‖ ≤ ‖V a - W a‖ + ‖W a - W b‖ := norm_add_le _ _
      _ ≤ η + L * ‖a - b‖ := add_le_add (hη a) hl
      _ = L * ‖e s‖ + η := by simp only [he, a, b]; ring
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    h0 hb t ⟨ht, le_rfl⟩
  simpa [he] using this

/-- **Order `0`, uniform form:** `‖φ^V_t x - φ^W_t x‖ ≤ η · gronwallBound 0 K 1 T` for
`0 ≤ t ≤ T`. -/
theorem norm_odeGlobalFlow_sub_le_mul {V W : E → E} {MV KV MW KW : ℝ≥0}
    (hMV : ∀ x, ‖V x‖ ≤ MV) (hKV : LipschitzWith KV V)
    (hMW : ∀ x, ‖W x‖ ≤ MW) (hKW : LipschitzWith KW W) {L : ℝ≥0} (hL : LipschitzWith L W)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ x, ‖V x - W x‖ ≤ η) (x : E) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    ‖odeGlobalFlow hMV hKV t x - odeGlobalFlow hMW hKW t x‖ ≤
      η * gronwallBound 0 L 1 T := by
  refine (norm_odeGlobalFlow_sub_le hMV hKV hMW hKW hL hη x ht.1).trans ?_
  rw [gronwallBound_zero_eq_mul]
  exact mul_le_mul_of_nonneg_left (gronwallBound_zero_one_mono L.coe_nonneg ht.2) hη0

/-- The flow does not depend on which bounds were used to build it. -/
theorem odeGlobalFlow_congr {W : E → E} {M K M' K' : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W)
    (hM' : ∀ x, ‖W x‖ ≤ M') (hK' : LipschitzWith K' W) :
    odeGlobalFlow hM hK = odeGlobalFlow hM' hK' :=
  funext fun t => funext fun x =>
    odeGlobalFlow_unique hM' hK' (odeGlobalFlow_zero hM hK x) (odeGlobalFlow_hasDerivAt hM hK x) t

/-- A Lipschitz constant of `W` bounds the growth of the flow's derivative:
`‖Dφ_t x‖ ≤ exp (L |t|)`. -/
theorem norm_fderiv_odeGlobalFlow_le {W : E → E} {M K : ℝ≥0}
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) {L : ℝ≥0} (hL : LipschitzWith L W)
    (t : ℝ) (x : E) : ‖fderiv ℝ (odeGlobalFlow hM hK t) x‖ ≤ Real.exp (L * |t|) := by
  rw [odeGlobalFlow_congr hM hK hM hL]
  have hlip : LipschitzWith ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩ (odeGlobalFlow hM hL t) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm]
      exact odeGlobalFlow_dist_le hM hL t a b
  exact norm_fderiv_le_of_lipschitz ℝ hlip

section Variational

variable [FiniteDimensional ℝ E]

theorem differentiable_odeGlobalFlow {W : E → E} {M K : ℝ≥0} (hW : IsBoundedContDiff 1 W)
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (t : ℝ) :
    Differentiable ℝ (odeGlobalFlow hM hK t) := by
  have h := (odeGlobalFlow_contDiff 1 le_rfl hW hM hK).differentiable (by simp)
  exact h.comp (differentiable_id.prodMk (differentiable_const t))

/-- Chain rule for the group law: `Dφ_{s+t}(x) = Dφ_s(φ_t x) ∘ Dφ_t(x)`. -/
theorem fderiv_odeGlobalFlow_add {W : E → E} {M K : ℝ≥0} (hW : IsBoundedContDiff 1 W)
    (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (s t : ℝ) (x : E) :
    fderiv ℝ (odeGlobalFlow hM hK (s + t)) x =
      (fderiv ℝ (odeGlobalFlow hM hK s) (odeGlobalFlow hM hK t x)).comp
        (fderiv ℝ (odeGlobalFlow hM hK t) x) := by
  have : odeGlobalFlow hM hK (s + t) = odeGlobalFlow hM hK s ∘ odeGlobalFlow hM hK t :=
    funext (odeGlobalFlow_add hM hK s t)
  rw [this, fderiv_comp x (differentiable_odeGlobalFlow hW hM hK s _)
    (differentiable_odeGlobalFlow hW hM hK t x)]

/-- The variational equation at time `0`: `∂ₛ Dφₛ(p)|_{s=0} = DW(p)`. -/
theorem hasDerivAt_fderiv_odeGlobalFlow_zero {W : E → E} {M K : ℝ≥0}
    (hW : IsBoundedContDiff 1 W) (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (p : E) :
    HasDerivAt (fun s => fderiv ℝ (odeGlobalFlow hM hK s) p) (fderiv ℝ W p) 0 := by
  set δ : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hδdef
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hδ : 0 < δ := by positivity
  have hδK : (K : ℝ) * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A, hA0, hAd, hAf, -⟩ := odeGlobalFlow_hasFDerivAt_and_variational hW.1 hM hK hδ hδK
  have hmem : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hδ
  have h1 := (hAd p 0 ⟨by linarith, hδ.le⟩).hasDerivAt hmem
  rw [odeGlobalFlow_zero, hA0 p, ContinuousLinearMap.comp_id] at h1
  have heq : (fun s => fderiv ℝ (odeGlobalFlow hM hK s) p) =ᶠ[𝓝 0] A p := by
    filter_upwards [hmem] with s hs
    exact (hAf p s hs).fderiv
  exact h1.congr_of_eventuallyEq heq

/-- **The variational equation**, at every time:
`∂ₜ Dφₜ(x) = DW(φₜ x) ∘ Dφₜ(x)`. -/
theorem hasDerivAt_fderiv_odeGlobalFlow {W : E → E} {M K : ℝ≥0}
    (hW : IsBoundedContDiff 1 W) (hM : ∀ x, ‖W x‖ ≤ M) (hK : LipschitzWith K W) (x : E)
    (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (odeGlobalFlow hM hK s) x)
      ((fderiv ℝ W (odeGlobalFlow hM hK t x)).comp (fderiv ℝ (odeGlobalFlow hM hK t) x)) t := by
  set p := odeGlobalFlow hM hK t x
  set J := fderiv ℝ (odeGlobalFlow hM hK t) x
  have hG : (fun s => fderiv ℝ (odeGlobalFlow hM hK s) x) =
      fun s => (fderiv ℝ (odeGlobalFlow hM hK (s - t)) p).comp J := by
    funext s
    have hs : s = (s - t) + t := by ring
    conv_lhs => rw [hs]
    rw [fderiv_odeGlobalFlow_add hW hM hK]
  rw [hG]
  have h0 := hasDerivAt_fderiv_odeGlobalFlow_zero hW hM hK p
  rw [← sub_self t] at h0
  have h1 := h0.comp_sub_const t t
  have h2 := ((ContinuousLinearMap.compL ℝ E E E).flip J).hasFDerivAt.comp_hasDerivAt t h1
  simpa [Function.comp_def] using h2

/-- **Order `1`.** If `‖V - W‖ ≤ η`, `‖DV - DW‖ ≤ η`, `‖DV‖, ‖DW‖ ≤ B` and `DW` is
`B`-Lipschitz, then for `0 ≤ t ≤ T`

  `‖Dφ^V_t x - Dφ^W_t x‖ ≤ η · e^{BT} (1 + B G) G`,  `G = gronwallBound 0 B 1 T`.

The constant depends only on `B` and `T`. -/
theorem norm_fderiv_odeGlobalFlow_sub_le {V W : E → E} {MV KV MW KW : ℝ≥0}
    (hMV : ∀ x, ‖V x‖ ≤ MV) (hKV : LipschitzWith KV V)
    (hMW : ∀ x, ‖W x‖ ≤ MW) (hKW : LipschitzWith KW W)
    (hV : IsBoundedContDiff 1 V) (hW : IsBoundedContDiff 1 W) {B : ℝ≥0}
    (hDV : ∀ y, ‖fderiv ℝ V y‖ ≤ B) (hDW : ∀ y, ‖fderiv ℝ W y‖ ≤ B)
    (hD2W : LipschitzWith B (fderiv ℝ W)) {η : ℝ}
    (hη0 : ∀ y, ‖V y - W y‖ ≤ η) (hη1 : ∀ y, ‖fderiv ℝ V y - fderiv ℝ W y‖ ≤ η)
    (x : E) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (odeGlobalFlow hMV hKV t) x - fderiv ℝ (odeGlobalFlow hMW hKW t) x‖ ≤
      η * (Real.exp (B * T) * (1 + B * gronwallBound 0 B 1 T) * gronwallBound 0 B 1 T) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hη0 x)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hLV : LipschitzWith B V := lipschitzWith_of_nnNorm_fderiv_le
    (hV.1.differentiable (by simp)) fun y => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hDV y
  have hLW : LipschitzWith B W := lipschitzWith_of_nnNorm_fderiv_le
    (hW.1.differentiable (by simp)) fun y => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hDW y
  set G := gronwallBound 0 B 1 T with hGdef
  set r := Real.exp (B * T) with hr
  have hG0 : 0 ≤ G := gronwallBound_zero_one_nonneg B.coe_nonneg hT
  set yV : ℝ → E := fun s => odeGlobalFlow hMV hKV s x
  set yW : ℝ → E := fun s => odeGlobalFlow hMW hKW s x
  set AV : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (odeGlobalFlow hMV hKV s) x
  set AW : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (odeGlobalFlow hMW hKW s) x
  set e : ℝ → E →L[ℝ] E := fun s => AV s - AW s with he
  have hd : ∀ s, HasDerivAt e
      ((fderiv ℝ V (yV s)).comp (AV s) - (fderiv ℝ W (yW s)).comp (AW s)) s := fun s =>
    (hasDerivAt_fderiv_odeGlobalFlow hV hMV hKV x s).sub
      (hasDerivAt_fderiv_odeGlobalFlow hW hMW hKW x s)
  have h0 : ‖e 0‖ ≤ 0 := by
    have hV0 : odeGlobalFlow hMV hKV 0 = id := funext (odeGlobalFlow_zero hMV hKV)
    have hW0 : odeGlobalFlow hMW hKW 0 = id := funext (odeGlobalFlow_zero hMW hKW)
    simp [he, AV, AW, hV0, hW0]
  have hb : ∀ s ∈ Ico (0 : ℝ) t,
      ‖(fderiv ℝ V (yV s)).comp (AV s) - (fderiv ℝ W (yW s)).comp (AW s)‖ ≤
        B * ‖e s‖ + η * (r * (1 + B * G)) := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hAV : ‖AV s‖ ≤ r := by
      refine (norm_fderiv_odeGlobalFlow_le hMV hKV hLV s x).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hsT.2 B.coe_nonneg
    have hyy : ‖yV s - yW s‖ ≤ η * G :=
      norm_odeGlobalFlow_sub_le_mul hMV hKV hMW hKW hLW hη hη0 x hsT
    have hDWl : ‖fderiv ℝ W (yV s) - fderiv ℝ W (yW s)‖ ≤ B * ‖yV s - yW s‖ := by
      have := hD2W.dist_le_mul (yV s) (yW s)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have hsplit : (fderiv ℝ V (yV s)).comp (AV s) - (fderiv ℝ W (yW s)).comp (AW s) =
        (fderiv ℝ V (yV s) - fderiv ℝ W (yV s)).comp (AV s) +
          (fderiv ℝ W (yV s) - fderiv ℝ W (yW s)).comp (AV s) +
            (fderiv ℝ W (yW s)).comp (e s) := by
      simp only [he, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [hsplit]
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have t1 : ‖(fderiv ℝ V (yV s) - fderiv ℝ W (yV s)).comp (AV s)‖ ≤ η * r :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hη1 _) hAV (norm_nonneg _) hη)
    have t2 : ‖(fderiv ℝ W (yV s) - fderiv ℝ W (yW s)).comp (AV s)‖ ≤ B * (η * G) * r :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hDWl.trans (mul_le_mul_of_nonneg_left hyy B.coe_nonneg)) hAV
          (norm_nonneg _) (by positivity))
    have t3 : ‖(fderiv ℝ W (yW s)).comp (e s)‖ ≤ B * ‖e s‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDW _) (norm_nonneg _))
    calc _ ≤ ‖(fderiv ℝ V (yV s) - fderiv ℝ W (yV s)).comp (AV s)‖ +
            ‖(fderiv ℝ W (yV s) - fderiv ℝ W (yW s)).comp (AV s)‖ +
              ‖(fderiv ℝ W (yW s)).comp (e s)‖ := norm_add₃_le
      _ ≤ η * r + B * (η * G) * r + B * ‖e s‖ := by gcongr
      _ = B * ‖e s‖ + η * (r * (1 + B * G)) := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (a := 0) (b := t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    h0 hb t ⟨ht.1, le_rfl⟩
  simp only [sub_zero] at hg
  refine hg.trans ?_
  rw [gronwallBound_zero_eq_mul, mul_assoc]
  have hc0 : 0 ≤ r * (1 + B * G) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gronwallBound_zero_one_mono B.coe_nonneg ht.2) hc0) hη

end Variational

section OrderK

open MathlibExt.Analysis.Calculus.CompDifference

variable [FiniteDimensional ℝ E]

/-- **The tangent lift is the flow of the derivative.** If `cut A = A` on `‖A‖ ≤ r` and
`e^{LT} ≤ r` (`L` a Lipschitz constant of `V`), then for `0 ≤ t ≤ T`
`Dφ^V_t x = (φ^{TV}_t (x, id)).2`, `TV = tlift cut V`. -/
theorem fderiv_odeGlobalFlow_eq_tlift {V : E → E} {MV KV : ℝ≥0}
    (hMV : ∀ x, ‖V x‖ ≤ MV) (hKV : LipschitzWith KV V) (hV : IsBoundedContDiff 1 V)
    {L : ℝ≥0} (hL : LipschitzWith L V) {cut : (E →L[ℝ] E) → (E →L[ℝ] E)} {r T : ℝ}
    (hcut : ∀ A : E →L[ℝ] E, ‖A‖ ≤ r → cut A = A) (hr : Real.exp (L * T) ≤ r)
    {M' K' : ℝ≥0} (hM' : ∀ p, ‖tlift cut V p‖ ≤ M') (hK' : LipschitzWith K' (tlift cut V))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) :
    fderiv ℝ (odeGlobalFlow hMV hKV t) x =
      (odeGlobalFlow hM' hK' t (x, ContinuousLinearMap.id ℝ E)).2 := by
  set γ : ℝ → E × (E →L[ℝ] E) := fun s =>
    (odeGlobalFlow hMV hKV s x, fderiv ℝ (odeGlobalFlow hMV hKV s) x) with hγ
  have hγd : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt γ (tlift cut V (γ s)) s := by
    intro s hs
    have hA : ‖fderiv ℝ (odeGlobalFlow hMV hKV s) x‖ ≤ r := by
      refine (norm_fderiv_odeGlobalFlow_le hMV hKV hL s x).trans (le_trans ?_ hr)
      rw [abs_of_nonneg hs.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
    have h := (odeGlobalFlow_hasDerivAt hMV hKV x s).prodMk
      (hasDerivAt_fderiv_odeGlobalFlow hV hMV hKV x s)
    simpa [tlift, γ, hcut _ hA] using h
  have hγ0 : γ 0 = (x, ContinuousLinearMap.id ℝ E) := by
    have h0 : odeGlobalFlow hMV hKV 0 = id := funext (odeGlobalFlow_zero hMV hKV)
    simp [γ, h0, odeGlobalFlow_zero]
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ p => tlift cut V p) (s := fun _ => univ) (K := K') (a := 0) (b := T)
    (fun _ _ => hK'.lipschitzOnWith)
    (HasDerivAt.continuousOn fun s hs => hγd s hs)
    (fun s hs => (hγd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (continuous_iff_continuousAt.mpr fun s =>
      (odeGlobalFlow_hasDerivAt hM' hK' _ s).continuousAt).continuousOn
    (fun s _ => (odeGlobalFlow_hasDerivAt hM' hK' _ s).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (by rw [hγ0, odeGlobalFlow_zero]) ht
  exact congrArg Prod.snd huniq

/-- **The order-`k` flow difference bound** (asymmetric: `V ∈ C^k`, background `W ∈ C^{k+1}`),
uniformly over all fields with the given bounds. -/
def FlowDiffBound (k : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T B : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V W : E → E) (MV KV MW KW : ℝ≥0) (hMV : ∀ x, ‖V x‖ ≤ MV)
      (hKV : LipschitzWith KV V) (hMW : ∀ x, ‖W x‖ ≤ MW) (hKW : LipschitzWith KW W) (η : ℝ),
      ContDiff ℝ k V → ContDiff ℝ (k + 1) W →
      (∀ j, 1 ≤ j → j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ x, ‖iteratedFDeriv ℝ j W x‖ ≤ B) →
      (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => V y - W y) x‖ ≤ η) →
      ∀ t ∈ Icc 0 T, ∀ j ≤ k, ∀ x,
        ‖iteratedFDeriv ℝ j (odeGlobalFlow hMV hKV t) x -
          iteratedFDeriv ℝ j (odeGlobalFlow hMW hKW t) x‖ ≤ C * η

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma lipschitzWith_of_iteratedFDeriv_one_le {U : E → E} (hU : ContDiff ℝ 1 U) {B : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ 1 U x‖ ≤ B) :
    LipschitzWith (⟨max B 0, le_max_right _ _⟩ : ℝ≥0) U :=
  lipschitzWith_of_nnNorm_fderiv_le (hU.differentiable (by simp)) fun y =>
    NNReal.coe_le_coe.mp (by
      rw [coe_nnNorm, ← norm_iteratedFDeriv_one]; exact (hb y).trans (le_max_left _ _))

theorem flowDiffBound_one : FlowDiffBound 1 := by
  intro E _ _ _ T B
  set B0 : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩ with hB0
  have hB0c : (B0 : ℝ) = max B 0 := rfl
  set G := gronwallBound 0 B0 1 T
  refine ⟨max 0 (max G (Real.exp (B0 * T) * (1 + B0 * G) * G)), le_max_left _ _, ?_⟩
  intro V W MV KV MW KW hMV hKV hMW hKW η hV hW hVb hWb hη t ht j hj x
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (Nat.zero_le _) x)
  have hη0' : ∀ y, ‖V y - W y‖ ≤ η := fun y => by
    have := hη 0 (Nat.zero_le _) y; rwa [norm_iteratedFDeriv_zero] at this
  have hV1 : ContDiff ℝ 1 V := by exact_mod_cast hV
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hVd : Differentiable ℝ V := hV1.differentiable (by simp)
  have hWd : Differentiable ℝ W := hW1.differentiable (by simp)
  have hLW : LipschitzWith B0 W :=
    lipschitzWith_of_iteratedFDeriv_one_le hW1 (hWb 1 le_rfl (by omega))
  have hVbc : IsBoundedContDiff 1 V := ⟨hV1, fun i hi => by
    interval_cases i
    · exact ⟨MV, fun y => by rw [norm_iteratedFDeriv_zero]; exact hMV y⟩
    · exact ⟨B, hVb 1 le_rfl le_rfl⟩⟩
  have hWbc : IsBoundedContDiff 1 W := ⟨hW1, fun i hi => by
    interval_cases i
    · exact ⟨MW, fun y => by rw [norm_iteratedFDeriv_zero]; exact hMW y⟩
    · exact ⟨B, hWb 1 le_rfl (by omega)⟩⟩
  interval_cases j
  · rw [norm_iteratedFDeriv_zero_sub]
    refine (norm_odeGlobalFlow_sub_le_mul hMV hKV hMW hKW hLW hη0 hη0' x ht).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hη0
  · rw [show (1 : ℕ) = 0 + 1 from rfl, norm_iteratedFDeriv_succ_sub, norm_iteratedFDeriv_zero_sub]
    have hDV : ∀ y, ‖fderiv ℝ V y‖ ≤ B0 := fun y => by
      rw [← norm_iteratedFDeriv_one, hB0c]; exact (hVb 1 le_rfl le_rfl y).trans (le_max_left _ _)
    have hDW : ∀ y, ‖fderiv ℝ W y‖ ≤ B0 := fun y => by
      rw [← norm_iteratedFDeriv_one, hB0c]
      exact (hWb 1 le_rfl (by omega) y).trans (le_max_left _ _)
    have hD2W : LipschitzWith B0 (fderiv ℝ W) := lipschitzWith_of_nnNorm_fderiv_le
      ((hW.fderiv_right (m := 1) le_rfl).differentiable (by simp)) fun y => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one,
          norm_iteratedFDeriv_fderiv, hB0c]
        exact (hWb 2 (by norm_num) le_rfl y).trans (le_max_left _ _)
    have hη1 : ∀ y, ‖fderiv ℝ V y - fderiv ℝ W y‖ ≤ η := fun y => by
      have := hη 1 le_rfl y
      rwa [norm_iteratedFDeriv_one, fderiv_fun_sub (hVd y) (hWd y)] at this
    refine (norm_fderiv_odeGlobalFlow_sub_le hMV hKV hMW hKW hVbc hWbc hDV hDW hD2W hη0' hη1 x
      ht).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hη0

theorem flowDiffBound_succ {k : ℕ} (hk : 1 ≤ k) (ih : FlowDiffBound k) :
    FlowDiffBound (k + 1) := by
  intro E _ _ _ T B
  set B0 : ℝ := max B 0 with hB0
  set r : ℝ := Real.exp (B0 * T) + 1 with hr
  have hr0 : 0 < r := by positivity
  let ρ : ContDiffBump (0 : E →L[ℝ] E) := ⟨r, r + 1, hr0, by linarith⟩
  let cut : (E →L[ℝ] E) → (E →L[ℝ] E) := fun A => ρ A • A
  have hcut : ContDiff ℝ (⊤ : ℕ∞) cut := ρ.contDiff.smul contDiff_id
  have hcutn : ∀ n : ℕ, ContDiff ℝ n cut := fun n => hcut.of_le (by exact_mod_cast le_top)
  have hcut1 : ∀ A : E →L[ℝ] E, ‖A‖ ≤ r → cut A = A := fun A hA => by
    simp only [cut]
    rw [ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hA),
      one_smul]
  have hcut0 : ∀ A : E →L[ℝ] E, r + 1 ≤ ‖A‖ → cut A = 0 := fun A hA => by
    simp only [cut]
    rw [ρ.zero_of_le_dist (by simpa [dist_zero_right] using hA), zero_smul]
  have hcb := isBoundedContDiff_of_compact_support hcut hcut0 (k + 1)
  choose Cc hCc using fun j : Fin (k + 2) => hcb.2 j (by omega)
  set Kc : ℝ := ∑ j : Fin (k + 2), max (Cc j) 0 with hKcdef
  have hKc : ∀ j ≤ k + 1, ∀ A, ‖iteratedFDeriv ℝ j cut A‖ ≤ Kc := fun j hj A =>
    ((hCc ⟨j, by omega⟩ A).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun j : Fin (k + 2) => max (Cc j) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (⟨j, by omega⟩ : Fin (k + 2))))
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun _ _ => le_max_right _ _
  set Λ : ℝ := 1 + 2 ^ (k + 1) * Kc with hΛdef
  have hΛ : ∀ j ≤ k + 1, 1 + 2 ^ j * Kc ≤ Λ := fun j hj => by
    have : (2 : ℝ) ^ j ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj
    nlinarith
  have hΛ0 : 0 ≤ Λ := by positivity
  have hB00 : 0 ≤ B0 := le_max_right _ _
  obtain ⟨C, hC0, hC⟩ := ih (E × (E →L[ℝ] E)) T (Λ * B0)
  obtain ⟨C', hC'0, hC'⟩ := ih E T B
  refine ⟨max C' (C * Λ), le_max_of_le_left hC'0, ?_⟩
  intro V W MV KV MW KW hMV hKV hMW hKW η hV hW hVb hWb hη t ht j hj x
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (Nat.zero_le _) x)
  have hVk : ContDiff ℝ k V := hV.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hWk : ContDiff ℝ (k + 1) W := hW.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))
  rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
  · have := hC' V W MV KV MW KW hMV hKV hMW hKW η hVk hWk (fun j h1 h2 => hVb j h1 (by omega))
      (fun j h1 h2 => hWb j h1 (by omega)) (fun j hj => hη j (by omega)) t ht j (by omega) x
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0)
  obtain rfl : j = k + 1 := by omega
  have hV' : ContDiff ℝ (k + 1) V := by exact_mod_cast hV
  have hW' : ContDiff ℝ (k + 1 + 1) W := by exact_mod_cast hW
  have hVd : Differentiable ℝ V := hV'.differentiable (by simp)
  have hWd : Differentiable ℝ W := hW'.differentiable (by simp)
  have hTVc : ContDiff ℝ k (tlift cut V) := contDiff_tlift (hcutn k) hV'
  have hTWc : ContDiff ℝ (k + 1) (tlift cut W) := by
    exact_mod_cast contDiff_tlift (m := k + 1) (hcutn (k + 1)) (by exact_mod_cast hW')
  have hTVb : ∀ j, 1 ≤ j → j ≤ k → ∀ p, ‖iteratedFDeriv ℝ j (tlift cut V) p‖ ≤ Λ * B0 :=
    fun j h1 h2 p => (norm_iteratedFDeriv_tlift_le (m := k) (a := 1) le_rfl (hcutn k) hV' hB00
      (fun i h1 h2 y => (hVb i h1 h2 y).trans (le_max_left _ _)) (fun j hj A => hKc j (by omega) A)
      j h1 h2 p).trans (mul_le_mul_of_nonneg_right (hΛ j (by omega)) hB00)
  have hTWb : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ p, ‖iteratedFDeriv ℝ j (tlift cut W) p‖ ≤ Λ * B0 :=
    fun j h1 h2 p => (norm_iteratedFDeriv_tlift_le (m := k + 1) (a := 1) le_rfl (hcutn (k + 1))
      (by exact_mod_cast hW') hB00 (fun i h1 h2 y => (hWb i h1 h2 y).trans (le_max_left _ _))
      (fun j hj A => hKc j hj A) j h1 h2 p).trans (mul_le_mul_of_nonneg_right (hΛ j h2) hB00)
  have hsub : (fun p => tlift cut V p - tlift cut W p) = tlift cut (fun y => V y - W y) :=
    funext (tlift_sub hVd hWd)
  have hTη : ∀ j ≤ k, ∀ p,
      ‖iteratedFDeriv ℝ j (fun p => tlift cut V p - tlift cut W p) p‖ ≤ Λ * η := by
    intro j hj p
    rw [hsub]
    exact (norm_iteratedFDeriv_tlift_le (m := k) (a := 0) (Nat.zero_le _) (hcutn k)
      (hV'.sub (hW'.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)))) hη0
      (fun i _ h2 y => hη i h2 y) (fun j hj A => hKc j (by omega) A) j (Nat.zero_le _) hj p).trans
      (mul_le_mul_of_nonneg_right (hΛ j (by omega)) hη0)
  -- order-0 bounds of the lifts, needed only to name their flows
  have hT0 : ∀ {U : E → E} {MU : ℝ≥0}, ContDiff ℝ 1 U → (∀ y, ‖U y‖ ≤ MU) →
      (∀ y, ‖iteratedFDeriv ℝ 1 U y‖ ≤ B) → ∀ p,
        ‖iteratedFDeriv ℝ 0 (tlift cut U) p‖ ≤ (1 + 2 ^ 0 * Kc) * max (MU : ℝ) B0 := by
    intro U MU hU hMU hU1 p
    refine norm_iteratedFDeriv_tlift_le (m := 0) (a := 0) (Nat.zero_le _) (hcutn 0)
      (by exact_mod_cast hU) (by positivity) (fun i _ h2 y => ?_)
      (fun j hj A => hKc j (by omega) A) 0 le_rfl le_rfl p
    interval_cases i
    · rw [norm_iteratedFDeriv_zero]; exact (hMU y).trans (le_max_left _ _)
    · exact (hU1 y).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hTVbk : IsBoundedContDiff k (tlift cut V) := ⟨hTVc, fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨_, hT0 (hV'.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))) hMV
        (hVb 1 le_rfl (by omega))⟩
    · exact ⟨Λ * B0, hTVb i hi0 hi⟩⟩
  have hTWbk : IsBoundedContDiff k (tlift cut W) := ⟨hTWc.of_le (by exact_mod_cast
      (by omega : k ≤ k + 1)), fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨_, hT0 (hW'.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))) hMW
        (hWb 1 le_rfl (by omega))⟩
    · exact ⟨Λ * B0, hTWb i hi0 (by omega)⟩⟩
  obtain ⟨MTV, KTV, hMTV, hKTV⟩ := isBoundedContDiff_bounds hk hTVbk
  obtain ⟨MTW, KTW, hMTW, hKTW⟩ := isBoundedContDiff_bounds hk hTWbk
  have hmain := hC (tlift cut V) (tlift cut W) MTV KTV MTW KTW hMTV hKTV hMTW hKTW (Λ * η)
    hTVc hTWc hTVb hTWb hTη t ht k le_rfl (x, ContinuousLinearMap.id ℝ E)
  -- the flows' derivatives are the second components of the lifted flows
  have hrT : Real.exp ((⟨max B 0, le_max_right _ _⟩ : ℝ≥0) * T) ≤ r := by
    simp only [hr, hB0]; linarith
  have hVb1 : IsBoundedContDiff 1 V := isBoundedContDiff_of_le hk ⟨hVk, fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨MV, fun y => by rw [norm_iteratedFDeriv_zero]; exact hMV y⟩
    · exact ⟨B, hVb i hi0 (by omega)⟩⟩
  have hWb1 : IsBoundedContDiff 1 W := isBoundedContDiff_of_le hk ⟨hWk.of_le (by exact_mod_cast
      (by omega : k ≤ k + 1)), fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨MW, fun y => by rw [norm_iteratedFDeriv_zero]; exact hMW y⟩
    · exact ⟨B, hWb i hi0 (by omega)⟩⟩
  have hLV := lipschitzWith_of_iteratedFDeriv_one_le (hVk.of_le (by exact_mod_cast hk))
    (hVb 1 le_rfl (by omega))
  have hLW := lipschitzWith_of_iteratedFDeriv_one_le (hWk.of_le (by exact_mod_cast
    (by omega : 1 ≤ k + 1))) (hWb 1 le_rfl (by omega))
  have hidV : fderiv ℝ (odeGlobalFlow hMV hKV t) =
      fun y => (odeGlobalFlow hMTV hKTV t (y, ContinuousLinearMap.id ℝ E)).2 :=
    funext fun y => fderiv_odeGlobalFlow_eq_tlift hMV hKV hVb1 hLV hcut1 hrT hMTV hKTV ht y
  have hidW : fderiv ℝ (odeGlobalFlow hMW hKW t) =
      fun y => (odeGlobalFlow hMTW hKTW t (y, ContinuousLinearMap.id ℝ E)).2 :=
    funext fun y => fderiv_odeGlobalFlow_eq_tlift hMW hKW hWb1 hLW hcut1 hrT hMTW hKTW ht y
  rw [norm_iteratedFDeriv_succ_sub, hidV, hidW]
  have hΦV : ContDiff ℝ k (odeGlobalFlow hMTV hKTV t) :=
    (odeGlobalFlow_contDiff k hk hTVbk hMTV hKTV).comp (contDiff_id.prodMk contDiff_const)
  have hΦW : ContDiff ℝ k (odeGlobalFlow hMTW hKTW t) :=
    (odeGlobalFlow_contDiff k hk hTWbk hMTW hKTW).comp (contDiff_id.prodMk contDiff_const)
  refine (norm_iteratedFDeriv_slice_snd_sub_le hΦV hΦW _ x).trans (hmain.trans ?_)
  calc C * (Λ * η) = (C * Λ) * η := by ring
    _ ≤ max C' (C * Λ) * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη0

/-- **Every order.** -/
theorem flowDiffBound : ∀ k, 1 ≤ k → FlowDiffBound k
  | 0, h => absurd h (by norm_num)
  | 1, _ => flowDiffBound_one
  | k + 2, _ => flowDiffBound_succ (by omega) (flowDiffBound (k + 1) (by omega))

end OrderK

end

end MathlibExt.Analysis.ODE.FlowDifference
