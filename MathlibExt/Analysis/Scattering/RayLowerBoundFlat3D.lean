/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D

/-!
# The lower ray bound on the flat cube (AH104 / BR1, rung 2d-6, wiring 1)

Discharges the named input `RayLowerBoundFlatCube` of `LocalBoundaryRigidityFlat3D`.

Let `f` be continuous, `|fᵢⱼ| ≤ 1/3`, supported in `K = closedBall 0 r` with `r < L/2`, and suppose
`d_δ(p, p') ≤ d_{δ+f}(p, p')` on `∂Q_L × ∂Q_L`, distances being infima over `C¹` curves in the
closed cube. For `x ∈ ball 0 ρ`, `ρ < L/2`, and a unit `s`, the flat geodesic through `x` is the
line `x + t s`. It crosses the closed cube in one interval `[a, b]` with both ends on `∂Q_L`, and

`b - a = ‖(x + b s) - (x + a s)‖ = d_δ ≤ d_{δ+f} ≤ ∫_a^b √(1 + f(s, s))`.

Off `(a, b)` the line misses the open cube, hence `K`, and so `2T ≤` the `(δ + f)`-length over
`[-T, T]`, `T = 2L`. Past `|t| = 2L` the cut-off flow still moves along the line, monotonically
(its speed factor is `≥ 0`), so it never returns to `K`. Then `rayTensor_nonneg_of_length` gives
`I f(x, s) ≥ 0`.

## Main results
* `flat_flow_eq_line`: the flat flow is the line `x + t s` on `[-T, T]` while the line stays in
  `closedBall 0 R` (both time directions).
* `flat_flow_far`: for `|t| ≥ T` the flat trajectory is at distance `≥ T` from its start.
* `exists_cube_exit`: the forward exit time of a line from the closed cube.
* `rayLowerBoundFlatCube`: `RayLowerBoundFlatCube L ρ hR (closedBall 0 r)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D

open Real Metric Set Filter
open scoped _root_.Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D (flatMetric riemDist_flat convex_openCube)
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemDist)
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D (flat_flow_snd)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric
  riemDist_le_integral)
open MathlibExt.Analysis.Scattering.CurvedRaySmall3D (perturbedLength rayTensor_nonneg_of_length
  neg_one_le_quad norm_velocity_sq)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (flatFactor cutoffField_flat)
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (RayLowerBoundFlatCube)

local notation "E3" => Ed 3
local notation "P3" => Phase 3

variable {R : ℝ} (hR : 0 < R)

local notation "h₀" => ConformalGeodesicFlow3D.contDiff_zero_fun (d := 3)
local notation "φ₀" => conformalGeodesicFlow h₀ hR

/-! ## Flat trajectories -/

/-- The flat flow is the straight line on `[-T, T]`, as long as the line stays in
`closedBall 0 R`. -/
theorem flat_flow_eq_line {x s : E3} (hs : ‖s‖ = 1) {T : ℝ}
    (hline : ∀ t ∈ Icc (-T) T, ‖x + t • s‖ ≤ R) :
    ∀ t ∈ Icc (-T) T, φ₀ t (x, s) = (x + t • s, s) := by
  intro t ht
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  set y : E3 := x - T • s
  have hy : ∀ u ∈ Icc 0 (T + T), ‖y + u • s‖ ≤ R := fun u hu => by
    have h := hline (u - T) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    convert h using 2
    simp only [y, sub_smul]; abel
  have hfl := conformalGeodesicFlow_flat (d := 3) hR hs hy
  have hTx : φ₀ T (y, s) = (x, s) := by
    rw [hfl T ⟨hT, by linarith⟩]
    simp [y]
  have := hfl (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [conformalGeodesicFlow_add, hTx] at this
  rw [this]
  congr 1
  simp only [y, add_smul]; abel

/-- The speed factor of the flat field is nonnegative. -/
lemma flatFactor_nonneg (q : P3) : 0 ≤ flatFactor hR q :=
  mul_nonneg (spaceBump hR).nonneg energyBump.nonneg

/-- Along a flat trajectory with `‖q.2‖ = 1`, the displacement along `q.2` is monotone in time. -/
lemma monotone_flat_inner (q : P3) (hq : ‖q.2‖ = 1) :
    Monotone fun t => inner ℝ ((φ₀ t q).1 - q.1) q.2 := by
  have hd : ∀ t, HasDerivAt (fun t => inner ℝ ((φ₀ t q).1 - q.1) q.2)
      (flatFactor hR (φ₀ t q)) t := fun t => by
    have h1 : HasDerivAt (fun t => (φ₀ t q).1)
        ((cutoffField (fun _ : E3 => (0 : ℝ)) hR (φ₀ t q)).1) t :=
      (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t
        (conformalGeodesicFlow_hasDerivAt h₀ hR q t)
    have h2 : HasDerivAt (fun t => (φ₀ t q).1) (flatFactor hR (φ₀ t q) • q.2) t :=
      h1.congr_deriv (by rw [cutoffField_flat, Prod.smul_fst, flat_flow_snd])
    have h3 := (h2.sub_const q.1).inner ℝ (hasDerivAt_const t q.2)
    convert h3 using 1
    simp [inner_smul_left, hq]
  exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    fun t => (hd t).deriv ▸ flatFactor_nonneg hR _

/-- **Flat trajectories do not come back.** If the line `x + t s` stays in `closedBall 0 R` on
`[-T, T]`, then for `|t| ≥ T` the trajectory is at distance at least `T` from `x`. -/
theorem flat_flow_far {x s : E3} (hs : ‖s‖ = 1) {T : ℝ}
    (hline : ∀ t ∈ Icc (-T) T, ‖x + t • s‖ ≤ R) {t : ℝ} (ht : T ≤ |t|) :
    T ≤ ‖(φ₀ t (x, s)).1 - x‖ := by
  rcases lt_or_ge T 0 with hT | hT
  · exact hT.le.trans (norm_nonneg _)
  have hmono := monotone_flat_inner hR (x, s) hs
  have hline' := flat_flow_eq_line hR hs hline
  have hTv : inner ℝ ((φ₀ T (x, s)).1 - x) s = T := by
    rw [hline' T ⟨by linarith, le_rfl⟩]
    simp [inner_smul_left, hs]
  have hmTv : inner ℝ ((φ₀ (-T) (x, s)).1 - x) s = -T := by
    rw [hline' (-T) ⟨le_rfl, by linarith⟩]
    simp [inner_smul_left, hs]
  have hcs := abs_real_inner_le_norm ((φ₀ t (x, s)).1 - x) s
  rw [hs, mul_one] at hcs
  rcases le_abs'.1 ht with h | h
  · have := hmono (show t ≤ -T by linarith)
    simp only at this
    rw [hmTv] at this
    linarith [neg_abs_le (inner ℝ ((φ₀ t (x, s)).1 - x) s)]
  · have := hmono h
    simp only at this
    rw [hTv] at this
    linarith [le_abs_self (inner ℝ ((φ₀ t (x, s)).1 - x) s)]

/-! ## Exit from the closed cube -/

variable {L : ℝ}

/-- **Forward exit time.** From `x` in the open cube, along a unit `s`, with `x + T s` outside the
closed cube: there is `b ∈ [0, T)` with `x + b s ∈ ∂Q_L`, the segment `[x, x + b s]` in the closed
cube, and `x + t s` outside the closed cube for `t ∈ (b, T]`. -/
theorem exists_cube_exit {x s : E3} (hx : x ∈ openCube 3 L) {T : ℝ} (hT : 0 ≤ T)
    (hTout : x + T • s ∉ closure (openCube 3 L)) :
    ∃ b ∈ Ico 0 T, x + b • s ∈ frontier (openCube 3 L) ∧
      (∀ t ∈ Icc 0 b, x + t • s ∈ closure (openCube 3 L)) ∧
      ∀ t ∈ Ioc b T, x + t • s ∉ closure (openCube 3 L) := by
  set C := closure (openCube 3 L)
  set A : Set ℝ := {t ∈ Icc 0 T | x + t • s ∈ C}
  have hline : Continuous fun t : ℝ => x + t • s := by fun_prop
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_closure.preimage hline)
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, by simpa using subset_closure hx⟩
  have hAne : A.Nonempty := ⟨0, h0A⟩
  set b := sSup A
  have hbA : b ∈ A := hAc.sSup_mem hAne
  have hbdd : BddAbove A := hAc.bddAbove
  have hbT : b < T := lt_of_le_of_ne hbA.1.2 fun h => hTout (h ▸ hbA.2)
  have hb0 : 0 ≤ b := le_csSup hbdd h0A
  refine ⟨b, ⟨hb0, hbT⟩, ?_, ?_, ?_⟩
  · rw [(isOpen_openCube L).frontier_eq]
    refine ⟨hbA.2, fun hint => ?_⟩
    have hev : ∀ᶠ t in 𝓝 b, x + t • s ∈ openCube 3 L :=
      hline.continuousAt.eventually_mem ((isOpen_openCube L).mem_nhds hint)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (b + ε / 2) T
    have htb : b < t := lt_min (by linarith) hbT
    have htA : t ∈ A := ⟨⟨by linarith, min_le_right _ _⟩, subset_closure (hεb (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have := min_le_left (b + ε / 2) T
      linarith))⟩
    exact absurd (le_csSup hbdd htA) (not_le.2 htb)
  · intro t ht
    have hconv := (convex_openCube (d := 3) L).closure
    have h := hconv (subset_closure hx) hbA.2 (a := 1 - t / b) (b := t / b)
    rcases hb0.eq_or_lt with hb | hb
    · have : t = 0 := by linarith [ht.1, ht.2]
      subst this; simpa using subset_closure hx
    have ht1 : t / b ≤ 1 := (div_le_one hb).2 ht.2
    have := h (by linarith) (div_nonneg ht.1 hb.le) (by ring)
    convert this using 1
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, div_mul_cancel₀ _ hb.ne']
    simp
  · intro t ht htC
    exact absurd (le_csSup hbdd ⟨⟨by linarith [ht.1], ht.2⟩, htC⟩) (not_le.2 ht.1)

/-! ## The flat chord through a point of the ball -/

/-- `closedBall 0 r ⊆ Q_L` for `r < L / 2`. -/
lemma closedBall_subset_openCube {r : ℝ} (hr : r < L / 2) : closedBall (0 : E3) r ⊆ openCube 3 L :=
  fun y hy i => by
    have hyi : |y i| ≤ ‖y‖ := by
      simpa using PiLp.norm_apply_le (p := 2) y i
    have : ‖y‖ ≤ r := by simpa using hy
    linarith

lemma sqrt_three_bounds : 5 / 3 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩

lemma closure_openCube_subset_ball {r : ℝ} (hr : Real.sqrt 3 * (L / 2) ≤ r) :
    closure (openCube 3 L) ⊆ closedBall (0 : E3) r := fun p hp => by
  have := norm_le_of_mem_closure_openCube (by norm_num) hp
  rw [mem_closedBall, dist_zero_right]; linarith

/-- **The flat chord.** For `x ∈ ball 0 ρ`, `ρ < L / 2`, a unit `s` and `3 √3 L / 2 ≤ R`: the flat
flow through `x` is the line on `[-2L, 2L]`, and the line meets the closed cube exactly in
`[a, b] ⊆ [-2L, 2L]`, with both ends on `∂Q_L` and `a ≤ 0 ≤ b`. -/
theorem exists_flat_chord {ρ : ℝ} (hρL : ρ < L / 2) (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R)
    {x s : E3} (hx : x ∈ ball (0 : E3) ρ) (hs : ‖s‖ = 1) :
    (∀ t ∈ Icc (-(2 * L)) (2 * L), ‖x + t • s‖ ≤ R) ∧
    ∃ a b : ℝ, -(2 * L) ≤ a ∧ a ≤ 0 ∧ 0 ≤ b ∧ b ≤ 2 * L ∧
      x + a • s ∈ frontier (openCube 3 L) ∧ x + b • s ∈ frontier (openCube 3 L) ∧
      (∀ t ∈ Icc a b, x + t • s ∈ closure (openCube 3 L)) ∧
      (∀ t ∈ Icc (-(2 * L)) (2 * L), t ∉ Ioo a b → x + t • s ∉ openCube 3 L) ∧
      (∀ t ∈ Icc (-(2 * L)) (2 * L), t ∉ Icc a b → x + t • s ∉ closure (openCube 3 L)) := by
  have hx0 : ‖x‖ < ρ := by simpa using hx
  have hL : 0 < L := by linarith [norm_nonneg x]
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  set T := 2 * L with hTdef
  have hxQ : x ∈ openCube 3 L :=
    closedBall_subset_openCube (r := ρ) hρL (ball_subset_closedBall hx)
  have hlineR : ∀ v : E3, ‖v‖ = 1 → ∀ t ∈ Icc (-T) T, ‖x + t • v‖ ≤ R := fun v hv t ht => by
    have : |t| ≤ T := abs_le.2 ⟨ht.1, ht.2⟩
    calc ‖x + t • v‖ ≤ ‖x‖ + |t| := by
          simpa [norm_smul, hv] using norm_add_le x (t • v)
      _ ≤ R := by nlinarith
  have hfar : ∀ v : E3, ‖v‖ = 1 → x + T • v ∉ closure (openCube 3 L) := fun v hv h => by
    have h1 := norm_le_of_mem_closure_openCube (by norm_num) h
    have h2 : T - ‖x‖ ≤ ‖x + T • v‖ := by
      have := norm_sub_norm_le (T • v) (-x)
      rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_neg,
        sub_neg_eq_add, add_comm] at this
      linarith
    nlinarith
  obtain ⟨b, hb, hbF, hbin, hbout⟩ := exists_cube_exit hxQ (by linarith) (hfar s hs)
  have hs' : ‖-s‖ = 1 := by rw [norm_neg, hs]
  obtain ⟨a', ha', haF, hain, haout⟩ := exists_cube_exit hxQ (by linarith) (hfar (-s) hs')
  have hneg : ∀ t : ℝ, x + t • -s = x + (-t) • s := fun t => by rw [smul_neg, neg_smul]
  have hFo : ∀ {p}, p ∈ frontier (openCube 3 L) → p ∉ openCube 3 L := fun hp => by
    rw [(isOpen_openCube L).frontier_eq] at hp; exact hp.2
  have hout : ∀ t ∈ Icc (-T) T, t ∉ Icc (-a') b → x + t • s ∉ closure (openCube 3 L) := by
    intro t ht hab
    rcases le_or_gt t 0 with h0 | h0
    · have := haout (-t) ⟨by
        by_contra h; exact hab ⟨by linarith, by linarith [hb.1]⟩, by linarith [ht.1]⟩
      rwa [hneg, neg_neg] at this
    · exact hbout t ⟨by by_contra h; exact hab ⟨by linarith [ha'.1], by linarith⟩, ht.2⟩
  refine ⟨hlineR s hs, -a', b, by linarith [ha'.2], by linarith [ha'.1], hb.1, hb.2.le,
    by simpa [hneg] using haF, hbF, fun t ht => ?_, fun t ht hab hQ => ?_, hout⟩
  · rcases le_or_gt t 0 with h0 | h0
    · have := hain (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [hneg, neg_neg] at this
    · exact hbin t ⟨h0.le, ht.2⟩
  · by_cases hI : t ∈ Icc (-a') b
    · rcases hI.1.eq_or_lt with he | he
      · rw [← he, ← hneg] at hQ; exact hFo haF hQ
      rcases hI.2.eq_or_lt with he' | he'
      · rw [he'] at hQ; exact hFo hbF hQ
      exact hab ⟨he, he'⟩
    · exact hout t ht hI (subset_closure hQ)

lemma sphereLift_zero (x s : E3) :
    CurvedPestovTensorTomography3D.sphereLift (fun _ : E3 => (0 : ℝ)) (x, s) = (x, s) := by
  simp [CurvedPestovTensorTomography3D.sphereLift]

/-! ## The lower ray bound -/

/-- **The lower ray bound on the flat cube** (the owed wiring `RayLowerBoundFlatCube`). -/
theorem rayLowerBoundFlatCube {ρ r : ℝ} (hρL : ρ < L / 2) (hrL : r < L / 2)
    (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R) : RayLowerBoundFlatCube L ρ hR (closedBall 0 r) := by
  intro f hf hfK hf3 hdist x hx s hs
  have hx0 : ‖x‖ < ρ := by simpa using hx
  have hL : 0 < L := by linarith [norm_nonneg x]
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  have hCR : closure (openCube 3 L) ⊆ closedBall (0 : E3) R :=
    closure_openCube_subset_ball (by nlinarith)
  have hKC : closedBall (0 : E3) r ⊆ openCube 3 L := closedBall_subset_openCube hrL
  obtain ⟨hlineR, a, b, hTa, ha0, hb0, hTb, hfa, hbF, hin', hmiss, -⟩ :=
    exists_flat_chord hρL hRL hx hs
  set T := 2 * L with hTdef
  have hstraight := flat_flow_eq_line hR hs hlineR
  have hab : a ≤ b := ha0.trans hb0
  have hin : ∀ t ∈ Icc a b, (φ₀ t (x, s)).1 ∈ closure (openCube 3 L) := fun t ht => by
    rw [hstraight t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hin' t ht
  have hE : conformalEnergy (fun _ : E3 => (0 : ℝ)) (x, s) = 1 := by
    simp [conformalEnergy, hs]
  have hpa : (φ₀ a (x, s)).1 = x + a • s := by rw [hstraight a ⟨hTa, by linarith⟩]
  have hpb : (φ₀ b (x, s)).1 = x + b • s := by rw [hstraight b ⟨by linarith, hTb⟩]
  -- the chord inequality `b - a = d_δ ≤ d_{δ+f} ≤ (δ+f)-length of the chord`
  have hchord : b - a ≤ ∫ t in a..b, √(1 + ∑ i, ∑ j, f i j (φ₀ t (x, s)).1 *
      (φ₀ t (x, s)).2 i * (φ₀ t (x, s)).2 j) := by
    have h1 := riemDist_le_integral h₀ hR (f := f) hCR hE hab hin
    rw [hpa, hpb] at h1
    have h2 := hdist _ hfa _ hbF
    rw [riemDist_flat (frontier_subset_closure hfa) (frontier_subset_closure hbF)] at h2
    have h3 : ‖x + b • s - (x + a • s)‖ = b - a := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hs, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    rw [h3] at h2
    exact h2.trans h1
  set W : ℝ → ℝ := fun t => √(1 + ∑ i, ∑ j, f i j (φ₀ t (x, s)).1 *
    (φ₀ t (x, s)).2 i * (φ₀ t (x, s)).2 j) with hW
  have hflow : Continuous fun t => φ₀ t (x, s) :=
    (conformalGeodesicFlow_contDiff h₀ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : ∀ i, Continuous fun t => (φ₀ t (x, s)).2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp hflow)
  have hWc : Continuous W := Real.continuous_sqrt.comp (continuous_const.add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((hf i j).comp (continuous_fst.comp hflow)).mul (hv i)).mul (hv j)))
  have hf0 : ∀ t, (φ₀ t (x, s)).1 ∉ closedBall (0 : E3) r → ∀ i j, f i j (φ₀ t (x, s)).1 = 0 :=
    fun t ht i j => by by_contra hne; exact ht (hfK i j _ hne)
  have hW1 : ∀ t ∈ Icc (-T) T, t ∉ Ioo a b → W t = 1 := fun t ht hab' => by
    have hK : (φ₀ t (x, s)).1 ∉ closedBall (0 : E3) r := by
      rw [hstraight t ht]; exact fun h => hmiss t ht hab' (hKC h)
    simp [hW, hf0 t hK]
  have hii : ∀ c d, IntervalIntegrable W MeasureTheory.volume c d :=
    fun c d => hWc.intervalIntegrable c d
  have e1 : ∫ t in (-T)..a, W t = a + T := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t (by
      rw [uIcc_of_le hTa] at ht; exact ⟨ht.1, by linarith [ht.2]⟩) fun h => by
      rw [uIcc_of_le hTa] at ht; linarith [ht.2, h.1]]
    simp
  have e2 : ∫ t in b..T, W t = T - b := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => hW1 t (by
      rw [uIcc_of_le hTb] at ht; exact ⟨by linarith [ht.1], ht.2⟩) fun h => by
      rw [uIcc_of_le hTb] at ht; linarith [ht.1, h.2]]
    simp
  have hlen : 2 * T ≤ perturbedLength h₀ hR T f x s := by
    have e3 : perturbedLength h₀ hR T f x s = ∫ t in (-T)..T, W t := by
      simp only [perturbedLength, sphereLift_zero, hW]
    rw [e3, ← intervalIntegral.integral_add_adjacent_intervals (hii (-T) a) (hii a T),
      ← intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b T), e1, e2]
    linarith
  -- past `|t| = 2L` the trajectory is at distance `≥ 2L` from `x`, so outside `K`
  refine rayTensor_nonneg_of_length h₀ hR (by linarith) hf hs (fun t ht i j => ?_)
    (fun t => neg_one_le_quad (norm_velocity_sq h₀ hR hs t) fun i j => by
      simpa using hf3 i j _) hlen
  rw [sphereLift_zero]
  refine hf0 t (fun hK => ?_) i j
  have h1 := flat_flow_far hR hs hlineR ht
  have h2 : ‖(φ₀ t (x, s)).1‖ ≤ r := by simpa using hK
  have h4 : ‖(φ₀ t (x, s)).1 - x‖ ≤ ‖(φ₀ t (x, s)).1‖ + ‖x‖ := norm_sub_le _ _
  linarith

/-! ## The chord extension for the upper ray bound (`hext` of `rayTensor_le_of_riemDist_le_ext`) -/

/-- **The flat chord extension.** The hypothesis `hext` of
`RayUpperBound3D.rayTensor_le_of_riemDist_le_ext` for `μ = 0`, `Ω = ball 0 ρ`, `S = Q_L`,
`U = ball 0 (2L)`, base points `P = {p ∈ U | L/4 ≤ infDist p (closure Q_L)}` and chord length bound
`2L`. The base point is where the backward line has norm `3L/2`. -/
theorem flat_cube_chord_ext {ρ : ℝ} (hρL : ρ < L / 2) (hRL : 3 * Real.sqrt 3 * L / 2 ≤ R) :
    ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ a b : ℝ, t₀ < a ∧ a ≤ b ∧ b - a ≤ 2 * L ∧
      (∀ t, (φ₀ t (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        ball (0 : E3) ρ → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, (φ₀ t (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        closure (openCube 3 L)) ∧
      (φ₀ a (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        frontier (openCube 3 L) ∧
      (φ₀ b (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        frontier (openCube 3 L) ∧
      (φ₀ t₀ (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        {p ∈ ball (0 : E3) (2 * L) | L / 4 ≤ infDist p (closure (openCube 3 L))} ∧
      (φ₀ t₀ (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∉
        closure (openCube 3 L) ∧
      ∀ t ∈ Icc t₀ b, (φ₀ t (CurvedPestovTensorTomography3D.sphereLift (fun _ => 0) (x, s))).1 ∈
        ball (0 : E3) (2 * L) := by
  intro x hx s hs
  simp only [sphereLift_zero]
  have hx0 : ‖x‖ < ρ := by simpa using hx
  have hL : 0 < L := by linarith [norm_nonneg x]
  obtain ⟨h3, h3'⟩ := sqrt_three_bounds
  obtain ⟨hlineR, a, b, hTa, ha0, hb0, hTb, hfa, hbF, hin, hmiss, hout⟩ :=
    exists_flat_chord hρL hRL hx hs
  set T := 2 * L with hTdef
  have hstraight := flat_flow_eq_line hR hs hlineR
  have hxQ : x ∈ openCube 3 L :=
    closedBall_subset_openCube (r := ρ) hρL (ball_subset_closedBall hx)
  have hCb : ∀ p ∈ closure (openCube 3 L), ‖p‖ ≤ Real.sqrt 3 * (L / 2) := fun p hp =>
    norm_le_of_mem_closure_openCube (by norm_num) hp
  -- the base point: the backward line at norm `3L/2`
  have hcont : ContinuousOn (fun t : ℝ => ‖x + t • s‖) (Icc (-T) 0) := by fun_prop
  have hmT : 3 * L / 2 ≤ ‖x + (-T) • s‖ := by
    have := norm_sub_norm_le ((-T) • s) (-x)
    rw [norm_smul, hs, Real.norm_eq_abs, abs_of_nonpos (by linarith), norm_neg,
      sub_neg_eq_add, add_comm] at this
    linarith
  obtain ⟨t₀, ht₀, ht₀n⟩ := intermediate_value_Icc' (by linarith : -T ≤ 0) hcont
    ⟨by simp only [zero_smul, add_zero]; linarith, hmT⟩
  simp only at ht₀n
  have ht₀T : t₀ ∈ Icc (-T) T := ⟨ht₀.1, by linarith [ht₀.2]⟩
  have hp₀C : x + t₀ • s ∉ closure (openCube 3 L) := fun h => by
    have := hCb _ h; rw [ht₀n] at this; nlinarith
  have ht₀a : t₀ < a := by
    by_contra h
    exact hp₀C (hin t₀ ⟨not_lt.1 h, by linarith [ht₀.2]⟩)
  have hball2 : ∀ t ∈ Icc t₀ b, x + t • s ∈ ball (0 : E3) (2 * L) := by
    intro t ht
    have hconv := convex_ball (0 : E3) (2 * L)
    have hA : x + t₀ • s ∈ ball (0 : E3) (2 * L) := by
      rw [mem_ball, dist_zero_right, ht₀n]; linarith
    have hB : x + b • s ∈ ball (0 : E3) (2 * L) := by
      rw [mem_ball, dist_zero_right]
      have := hCb _ (hin b ⟨ha0.trans hb0, le_rfl⟩); nlinarith
    have hbt : t₀ < b := by linarith
    have hlam : (t - t₀) / (b - t₀) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [ht.2])
    have hlam0 : 0 ≤ (t - t₀) / (b - t₀) := div_nonneg (by linarith [ht.1]) (by linarith)
    have := hconv hA hB (by linarith : 0 ≤ 1 - (t - t₀) / (b - t₀)) hlam0 (by ring)
    convert this using 1
    have hne : b - t₀ ≠ 0 := by linarith
    have hc : t = (1 - (t - t₀) / (b - t₀)) * t₀ + (t - t₀) / (b - t₀) * b := by
      field_simp; ring
    conv_lhs => rw [hc]
    module
  have hab2 : b - a ≤ 2 * L := by
    have hA := hCb _ (hin a ⟨le_rfl, ha0.trans hb0⟩)
    have hB := hCb _ (hin b ⟨ha0.trans hb0, le_rfl⟩)
    have h1 : ‖x + b • s - (x + a • s)‖ = b - a := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hs, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have h2 := norm_sub_le (x + b • s) (x + a • s)
    nlinarith
  refine ⟨t₀, a, b, ht₀a, ha0.trans hb0, hab2, fun t ht => ?_, fun t ht => ?_, ?_, ?_,
    ?_, ?_, fun t ht => ?_⟩
  · have hρ : ‖(φ₀ t (x, s)).1‖ < ρ := by simpa using ht
    rcases lt_or_ge |t| T with htT | htT
    · have htI : t ∈ Icc (-T) T := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [hstraight t htI] at hρ
      by_contra hab
      exact hmiss t htI hab (closedBall_subset_openCube (r := ρ) hρL
        (by rw [mem_closedBall, dist_zero_right]; exact hρ.le))
    · have h1 := flat_flow_far hR hs hlineR htT
      have h4 : ‖(φ₀ t (x, s)).1 - x‖ ≤ ‖(φ₀ t (x, s)).1‖ + ‖x‖ := norm_sub_le _ _
      linarith
  · rw [hstraight t ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hin t ht
  · rw [hstraight a ⟨hTa, by linarith⟩]; exact hfa
  · rw [hstraight b ⟨by linarith, hTb⟩]; exact hbF
  · rw [hstraight t₀ ht₀T]
    refine ⟨hball2 t₀ ⟨le_rfl, by linarith⟩, (le_infDist ⟨x, subset_closure hxQ⟩).2 fun y hy => ?_⟩
    have := hCb y hy
    have h5 : ‖x + t₀ • s‖ - ‖y‖ ≤ dist (x + t₀ • s) y := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    rw [ht₀n] at h5; nlinarith
  · rw [hstraight t₀ ht₀T]; exact hp₀C
  · rw [hstraight t ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2]⟩]; exact hball2 t ht

end MathlibExt.Analysis.Scattering.RayLowerBoundFlat3D
