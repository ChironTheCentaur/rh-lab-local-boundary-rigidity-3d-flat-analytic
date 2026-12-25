/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

/-!
# The quadratic upper bound on the ray transform (AH104, rung 2d, step 3)

Rung 2d step 2 needs `I f ≤ C₀ M²`, `M` a bound for `f` and its first derivatives. Here it is
derived from `d_g ≤ d_{g₀}` on `∂Ω × ∂Ω`, `g = g₀ + f`, `g₀ = e^{2μ}δ` simple on `U ⊇ closure Ω`.

**Corrected calibration.** Take a chord `γ` of `Ω` (times `(a, b)`) and a point `p₀ = γ(t₀)` on
its backward extension, outside `closure Ω`. Let `u` be the `g₀`-polar radius from `p₀`, `X` the
unit radial field, and `w(y) = ½ ∫₀^{u(y)} f(γ̇, γ̇)` along the radial geodesic from `p₀` to `y`
(`radialCorrector`). Then `Du = e^{2μ}⟨X, ·⟩` (`|Du| ≤ e^{μ}` and `Du X = 1` force it) and
`Dw X = ½ f(X, X)`, so for `φ = u + w` the first-order term cancels and
`(Dφ v)² ≤ (1 + K M²) |v|²_g` once `|Dw| ≤ C M` (`sq_le_of_corrector`). Integrating along any
curve in `closure Ω` from `p = γ(a)` to `q = γ(b)`:
`(b - a) + ½ I f = φ(q) - φ(p) ≤ √(1 + K M²) d_g(p, q) ≤ √(1 + K M²) (b - a)`.

The bound `|Dw| ≤ C M` uniform in the base point is the named input `RadialCorrectorBound`
(on paper: `exp_{p₀}⁻¹` is jointly `C¹` in `(p₀, y)`, plus compactness).

## Main results
* `real_quad_le`, `sq_le_of_corrector`: the pointwise algebra.
* `sub_le_mul_riemCurveLen`: a `k`-Lipschitz calibration on `S` bounds the rise along curves in
  `S` by `k` times the length.
* `fderiv_polarCalib_radial`, `fderiv_radialCorrector_radial`: `Du X = 1`, `Dw X = ½ f(X, X)`.
* `rayTensor_le_of_riemDist_le`: `I f ≤ C₀ M²` from `d_g ≤ d_{g₀}`.
* `exists_gauge_rigidity_of_riemDist_eq`: rung 2c with equal boundary distances and no volume
  or length comparison.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RayUpperBound3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal RealInnerProductSpace

noncomputable section

/-! ## The pointwise algebra -/

/-- **The real inequality behind the corrected calibration.** `λ` is the radial component of `v`,
`A` the size of its orthogonal part, `β = F(X, X)`, `p` the cross terms of `F`, `r = F(v⊥, v⊥)`,
`e = Dw v⊥`. -/
theorem real_quad_le {a a₀ c M lam A β p r e : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hβ : |β| ≤ c * M) (hp : |p| ≤ c * M * A) (hr : |r| ≤ c * M * A ^ 2)
    (he : |e| ≤ c * M * A) (hSlo : lam ^ 2 / 2 ≤ lam ^ 2 * (1 + β) + a * A ^ 2 + lam * p + r)
    (hsm : c * M ≤ 1 / 4) (hsm2 : c * M ≤ a₀ / 4) (hsm3 : (c * M) ^ 2 ≤ a₀ / 4) :
    (lam * (1 + β / 2) + e) ^ 2 ≤ (1 + (c ^ 2 + 32 * c ^ 2 / a₀) * M ^ 2) *
      (lam ^ 2 * (1 + β) + a * A ^ 2 + lam * p + r) := by
  set S := lam ^ 2 * (1 + β) + a * A ^ 2 + lam * p + r with hSdef
  set κ := (c ^ 2 + 32 * c ^ 2 / a₀) * M ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  -- the cross term `λ p - 2 λ (1 + β/2) e`, bounded by Young
  have hcross : |lam * p - 2 * lam * (1 + β / 2) * e| ≤ 4 * c * M * |lam| * A := by
    have h1 : |1 + β / 2| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith
    calc |lam * p - 2 * lam * (1 + β / 2) * e|
        ≤ |lam * p| + |2 * lam * (1 + β / 2) * e| := abs_sub _ _
      _ = |lam| * |p| + 2 * |lam| * |1 + β / 2| * |e| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ |lam| * (c * M * A) + 2 * |lam| * (3 / 2) * (c * M * A) := by gcongr
      _ = 4 * c * M * |lam| * A := by ring
  have hyoung : 4 * c * M * |lam| * A ≤ a₀ / 4 * A ^ 2 + 16 * c ^ 2 * M ^ 2 / a₀ * lam ^ 2 := by
    have h0 : 0 ≤ (a₀ / 2 * A - 4 * c * M * |lam|) ^ 2 / a₀ := by positivity
    have hl : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    have e2 : (a₀ / 2 * A - 4 * c * M * |lam|) ^ 2 / a₀ =
        a₀ / 4 * A ^ 2 - 4 * c * M * |lam| * A + 16 * c ^ 2 * M ^ 2 / a₀ * |lam| ^ 2 := by
      field_simp; ring
    rw [hl]; linarith
  have hr' : |r| ≤ a₀ / 4 * A ^ 2 :=
    hr.trans (mul_le_mul_of_nonneg_right hsm2 (sq_nonneg A))
  have he2 : e ^ 2 ≤ a₀ / 4 * A ^ 2 := by
    have h1 : e ^ 2 ≤ (c * M * A) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
    have h2 : (c * M * A) ^ 2 = (c * M) ^ 2 * A ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsm3 (sq_nonneg A))
  have hβ2' : β ^ 2 ≤ c ^ 2 * M ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  -- expand
  have hexp : (1 + κ) * S - (lam * (1 + β / 2) + e) ^ 2 =
      κ * S - lam ^ 2 * β ^ 2 / 4 + a * A ^ 2 + r + (lam * p - 2 * lam * (1 + β / 2) * e) -
        e ^ 2 := by
    rw [hSdef]; ring
  have hκS : κ * (lam ^ 2 / 2) ≤ κ * S := mul_le_mul_of_nonneg_left hSlo hκ0
  have hcr := (abs_le.1 hcross).1
  have hrr := (abs_le.1 hr').1
  have hκval : κ * (lam ^ 2 / 2) = (c ^ 2 / 2 + 16 * c ^ 2 / a₀) * M ^ 2 * lam ^ 2 := by
    rw [hκ]; ring
  have hb : lam ^ 2 * β ^ 2 / 4 ≤ c ^ 2 * M ^ 2 / 4 * lam ^ 2 := by
    have := mul_le_mul_of_nonneg_left hβ2' (sq_nonneg lam)
    linarith
  have hA2 : 3 * a₀ / 4 * A ^ 2 ≤ a * A ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg A)
  have hl2 : 0 ≤ c ^ 2 * M ^ 2 / 4 * lam ^ 2 := by positivity
  have hsum : (c ^ 2 / 2 + 16 * c ^ 2 / a₀) * M ^ 2 * lam ^ 2 - c ^ 2 * M ^ 2 / 4 * lam ^ 2 -
      16 * c ^ 2 * M ^ 2 / a₀ * lam ^ 2 = c ^ 2 * M ^ 2 / 4 * lam ^ 2 := by ring
  have hfin : 0 ≤ (1 + κ) * S - (lam * (1 + β / 2) + e) ^ 2 := by
    rw [hexp]
    linarith only [hκS, hκval, hb, hcr, hyoung, hrr, he2, hA2, hl2, hsum]
  linarith

local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- The bilinear form `F(v, w) = ∑ Aᵢⱼ vᵢ wⱼ`. -/
def bilin (A : Fin 3 → Fin 3 → ℝ) (v w : E3) : ℝ := ∑ i, ∑ j, A i j * v i * w j

lemma bilin_add_left (A : Fin 3 → Fin 3 → ℝ) (v v' w : E3) :
    bilin A (v + v') w = bilin A v w + bilin A v' w := by
  simp only [bilin, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bilin_add_right (A : Fin 3 → Fin 3 → ℝ) (v w w' : E3) :
    bilin A v (w + w') = bilin A v w + bilin A v w' := by
  simp only [bilin, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bilin_smul_left (A : Fin 3 → Fin 3 → ℝ) (t : ℝ) (v w : E3) :
    bilin A (t • v) w = t * bilin A v w := by
  simp only [bilin, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bilin_smul_right (A : Fin 3 → Fin 3 → ℝ) (t : ℝ) (v w : E3) :
    bilin A v (t • w) = t * bilin A v w := by
  simp only [bilin, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma abs_bilin_le {A : Fin 3 → Fin 3 → ℝ} {M : ℝ} (hA : ∀ i j, |A i j| ≤ M) (v w : E3) :
    |bilin A v w| ≤ 9 * M * ‖v‖ * ‖w‖ := by
  have h : ∀ i j, |A i j * v i * w j| ≤ M * ‖v‖ * ‖w‖ := fun i j => by
    rw [abs_mul, abs_mul]
    have hv : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
    have hw : |w j| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le w j
    have hM : 0 ≤ M := (abs_nonneg _).trans (hA 0 0)
    exact mul_le_mul (mul_le_mul (hA i j) hv (abs_nonneg _) hM) hw (abs_nonneg _) (by positivity)
  calc |bilin A v w| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |A i j * v i * w j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * ‖v‖ * ‖w‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

/-- The constant of the corrected calibration: `|Dw| ≤ C M`, `a ≥ a₀`. -/
def corrConst (a₀ C : ℝ) : ℝ := 18 * (1 + 1 / a₀) + C

/-- **Pointwise speed bound of the corrected calibration.** At a point where `g₀ = a δ`, let `ℓ`
(the differential of the polar radius) satisfy `‖ℓ‖² ≤ a` and `ℓ X = 1` for a `g₀`-unit `X`,
and let `ω` (the differential of the corrector) satisfy `ω X = ½ F(X, X)` and `‖ω‖ ≤ C M`, where
`|Fᵢⱼ| ≤ M` is small. Then `(ℓ v + ω v)² ≤ (1 + K M²) (a |v|² + F(v, v))`. -/
theorem sq_le_of_corrector {a a₀ C M : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {A : Fin 3 → Fin 3 → ℝ} (hA : ∀ i j, |A i j| ≤ M) {X : E3} (hX : a * ‖X‖ ^ 2 = 1)
    {ℓ ω : E3 →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ^ 2 ≤ a) (hℓX : ℓ X = 1) (hωX : ω X = bilin A X X / 2)
    (hω : ‖ω‖ ≤ C * M) (hsm : corrConst a₀ C * M ≤ 1 / 4)
    (hsm2 : corrConst a₀ C * M ≤ a₀ / 4) (hsm3 : (corrConst a₀ C * M) ^ 2 ≤ a₀ / 4) (v : E3) :
    0 ≤ a * ‖v‖ ^ 2 + bilin A v v ∧
    (ℓ v + ω v) ^ 2 ≤ (1 + (corrConst a₀ C ^ 2 + 32 * corrConst a₀ C ^ 2 / a₀) * M ^ 2) *
      (a * ‖v‖ ^ 2 + bilin A v v) := by
  set c := corrConst a₀ C with hc
  have ha0 : 0 < a := ha₀.trans_le ha
  -- `ℓ = a ⟪X, ·⟫`
  set z := (InnerProductSpace.toDual ℝ E3).symm ℓ with hz
  have hzv : ∀ y, ⟪z, y⟫ = ℓ y := fun y => InnerProductSpace.toDual_symm_apply
  have hzn : ‖z‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have hzX : z = a • X := by
    have h0 : ‖z - a • X‖ ^ 2 ≤ 0 := by
      have haX : a ^ 2 * ‖X‖ ^ 2 = a := by rw [sq a, mul_assoc, hX, mul_one]
      rw [@norm_sub_sq_real, real_inner_smul_right, hzv, hℓX, norm_smul, Real.norm_eq_abs,
        abs_of_pos ha0, hzn, mul_pow, haX]
      linarith
    have h2 : ‖z - a • X‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  have hℓv : ∀ y, ℓ y = a * ⟪X, y⟫ := fun y => by
    rw [← hzv, hzX, inner_smul_left]; simp
  -- decomposition `v = λ X + v⊥`
  set lam := ℓ v with hlam
  set w := v - lam • X with hw
  have hvw : v = lam • X + w := by rw [hw]; abel
  have hXw : ⟪X, w⟫ = 0 := by
    have h1 : ℓ w = 0 := by rw [hw, map_sub, map_smul, hℓX, smul_eq_mul, mul_one, sub_self]
    rw [hℓv] at h1
    exact (mul_eq_zero.1 h1).resolve_left ha0.ne'
  set Aw := ‖w‖ with hAw
  have hnorm : a * ‖v‖ ^ 2 = lam ^ 2 + a * Aw ^ 2 := by
    have h1 : ‖v‖ ^ 2 = lam ^ 2 * ‖X‖ ^ 2 + Aw ^ 2 := by
      rw [hvw, @norm_add_sq_real, real_inner_smul_left, hXw, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    rw [h1]
    linear_combination lam ^ 2 * hX
  set β := bilin A X X with hβ
  set p := bilin A X w + bilin A w X with hp
  set r := bilin A w w with hr
  set e := ω w with he
  have hF : bilin A v v = lam ^ 2 * β + lam * p + r := by
    rw [hvw, bilin_add_left, bilin_add_right, bilin_add_right, bilin_smul_left, bilin_smul_left,
      bilin_smul_right, bilin_smul_right]
    rw [hβ, hp, hr]; ring
  have hL : ℓ v + ω v = lam * (1 + β / 2) + e := by
    have : ω v = lam * (β / 2) + e := by
      rw [he, hvw, map_add, map_smul, hωX, smul_eq_mul]
    rw [this]; ring
  -- the bounds
  have hX2 : ‖X‖ ^ 2 ≤ 1 / a₀ := by
    rw [le_div_iff₀ ha₀]
    calc ‖X‖ ^ 2 * a₀ ≤ ‖X‖ ^ 2 * a := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
      _ = 1 := by rw [mul_comm]; exact hX
  have hXn : ‖X‖ ≤ 1 + 1 / a₀ := by
    rcases le_or_gt ‖X‖ 1 with h | h
    · have : 0 ≤ 1 / a₀ := by positivity
      linarith
    · have : ‖X‖ ≤ ‖X‖ ^ 2 := by nlinarith
      linarith
  have hc18 : 18 * (1 + 1 / a₀) ≤ c := by rw [hc, corrConst]; linarith
  have ha1 : 0 ≤ 1 / a₀ := by positivity
  have hcC : C ≤ c := by
    rw [hc, corrConst]; have : 0 ≤ 18 * (1 + 1 / a₀) := by positivity
    linarith
  have h1a : 1 ≤ 1 + 1 / a₀ := by linarith
  have hcpos : 18 ≤ c := by linarith
  have hcM : 0 ≤ c * M := by positivity
  have hb : |β| ≤ c * M := by
    have h := abs_bilin_le hA X X
    have : 9 * M * ‖X‖ * ‖X‖ ≤ c * M := by
      have h2 : 9 * M * ‖X‖ * ‖X‖ = 9 * M * ‖X‖ ^ 2 := by ring
      rw [h2]
      have h3 : 9 * M * ‖X‖ ^ 2 ≤ 9 * M * (1 / a₀) := by gcongr
      have h4 : 9 * (1 / a₀) ≤ c := by linarith
      have h5 : 9 * M * (1 / a₀) = (9 * (1 / a₀)) * M := by ring
      rw [h5] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right h4 hM)
    linarith
  have hpb : |p| ≤ c * M * Aw := by
    have h1 := abs_bilin_le hA X w
    have h2 := abs_bilin_le hA w X
    have h3 : |p| ≤ 18 * M * ‖X‖ * Aw := by
      calc |p| ≤ |bilin A X w| + |bilin A w X| := abs_add_le _ _
        _ ≤ 9 * M * ‖X‖ * ‖w‖ + 9 * M * ‖w‖ * ‖X‖ := add_le_add h1 h2
        _ = _ := by rw [hAw]; ring
    refine h3.trans ?_
    have h4 : 18 * ‖X‖ ≤ c := by linarith
    have : 18 * M * ‖X‖ ≤ c * M := by
      have h5 : 18 * M * ‖X‖ = (18 * ‖X‖) * M := by ring
      rw [h5]; exact mul_le_mul_of_nonneg_right h4 hM
    exact mul_le_mul_of_nonneg_right this (norm_nonneg w)
  have hrb : |r| ≤ c * M * Aw ^ 2 := by
    have h := abs_bilin_le hA w w
    have : 9 * M ≤ c * M := mul_le_mul_of_nonneg_right (by linarith) hM
    calc |r| ≤ 9 * M * ‖w‖ * ‖w‖ := h
      _ = 9 * M * Aw ^ 2 := by rw [hAw]; ring
      _ ≤ c * M * Aw ^ 2 := by gcongr
  have heb : |e| ≤ c * M * Aw := by
    rw [he, ← Real.norm_eq_abs]
    refine (ω.le_opNorm w).trans ?_
    rw [← hAw]
    exact mul_le_mul_of_nonneg_right (hω.trans (mul_le_mul_of_nonneg_right hcC hM)) (norm_nonneg _)
  have hS : bilin A v v + a * ‖v‖ ^ 2 = lam ^ 2 * (1 + β) + a * Aw ^ 2 + lam * p + r := by
    rw [hF, hnorm]; ring
  -- `S ≥ λ²/2`: `|F(v, v)| ≤ 9 M |v|² ≤ a |v|² / 2`
  have hSlo : lam ^ 2 / 2 ≤ lam ^ 2 * (1 + β) + a * Aw ^ 2 + lam * p + r := by
    rw [← hS]
    have h1 := abs_bilin_le hA v v
    have h9 : 9 * M ≤ a / 2 := by
      have : 9 * M ≤ c / 2 * M := mul_le_mul_of_nonneg_right (by linarith) hM
      linarith
    have h2 : 9 * M * ‖v‖ * ‖v‖ ≤ a / 2 * ‖v‖ ^ 2 := by
      have : 9 * M * ‖v‖ * ‖v‖ = 9 * M * ‖v‖ ^ 2 := by ring
      rw [this]; gcongr
    have h3 : lam ^ 2 ≤ a * ‖v‖ ^ 2 := by
      rw [hnorm]; have : 0 ≤ a * Aw ^ 2 := by positivity
      linarith
    linarith [(abs_le.1 h1).1]
  have hS0 : 0 ≤ lam ^ 2 * (1 + β) + a * Aw ^ 2 + lam * p + r :=
    (by positivity : (0 : ℝ) ≤ lam ^ 2 / 2).trans hSlo
  refine ⟨by linarith, ?_⟩
  rw [hL, show a * ‖v‖ ^ 2 + bilin A v v = lam ^ 2 * (1 + β) + a * Aw ^ 2 + lam * p + r by
    linarith]
  exact real_quad_le ha₀ ha hb hpb hrb heb hSlo hsm hsm2 hsm3

/-! ## Calibrations with a factor -/

open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemSpeed riemCurveLen riemDist
  AdmissibleCurve)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (AnisoMatR)

lemma continuous_riemSpeed_comp' {g : AnisoMatR 3} (hgc : Continuous g) {γ : ℝ → E3}
    (hγc : ContDiff ℝ 1 γ) : Continuous fun s => riemSpeed g (γ s) (deriv γ s) := by
  have hv : Continuous fun s => (deriv γ s).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp (hγc.continuous_deriv le_rfl)
  exact Real.continuous_sqrt.comp (hv.dotProduct ((hgc.comp hγc.continuous).matrix_mulVec hv))

/-- **A calibration with factor `k`.** If `φ` is differentiable at every point of `S` and
`Dφ(x) v ≤ k |v|_g` there, the rise of `φ` along an admissible curve in `S` is at most `k` times
its `g`-length. -/
theorem sub_le_mul_riemCurveLen {g : AnisoMatR 3} (hgc : Continuous g) {S : Set E3}
    {φ : E3 → ℝ} (hφ : ∀ x ∈ S, DifferentiableAt ℝ φ x) {k : ℝ}
    (hk : ∀ x ∈ S, ∀ v, fderiv ℝ φ x v ≤ k * riemSpeed g x v) {p q : E3} {γ : ℝ → E3}
    (hγ : AdmissibleCurve S p q γ) : φ q - φ p ≤ k * riemCurveLen g γ 0 1 := by
  obtain ⟨hγ0, hγ1, hγS, hγc⟩ := hγ
  have hγd : Differentiable ℝ γ := hγc.differentiable one_ne_zero
  have hder : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ s) (deriv γ s)) s := fun s hs =>
    (hφ _ (hγS s hs)).hasFDerivAt.comp_hasDerivAt s (hγd s).hasDerivAt
  have hcont : ContinuousOn (fun s => φ (γ s)) (Icc 0 1) := fun s hs =>
    (hder s hs).continuousAt.continuousWithinAt
  have hsp := continuous_riemSpeed_comp' hgc hγc
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hcont
    (fun s hs => (hder s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    ((continuous_const.mul hsp).integrableOn_Icc)
    (fun s hs => hk _ (hγS s (Ioo_subset_Icc_self hs)) _)
  rw [hγ0, hγ1] at h
  rw [riemCurveLen, ← intervalIntegral.integral_const_mul]
  exact h

/-- The rise of a `k`-calibration on `S` bounds `k` times the distance in `S`, `0 < k`. -/
theorem sub_le_mul_riemDist {g : AnisoMatR 3} (hgc : Continuous g) {S : Set E3}
    {φ : E3 → ℝ} (hφ : ∀ x ∈ S, DifferentiableAt ℝ φ x) {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ x ∈ S, ∀ v, fderiv ℝ φ x v ≤ k * riemSpeed g x v) {p q : E3}
    (hne : ∃ γ, AdmissibleCurve S p q γ) : φ q - φ p ≤ k * riemDist S g p q := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  have h : (φ q - φ p) / k ≤ riemDist S g p q := by
    refine le_csInf ⟨_, ⟨γ₀, hγ₀, rfl⟩⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hk0, mul_comm]
    exact sub_le_mul_riemCurveLen hgc hφ hk hγ
  rwa [div_le_iff₀ hk0, mul_comm] at h

/-! ## The radial corrector -/

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric
  riemDist_le_integral exists_chord_times continuous_flow_fst)
open Function

section Radial

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR
local notation "P3" => ConformalGeodesicFlow3D.Phase 3

/-- The quadratic form `f(v, v)` at a phase point `(x, v)`. -/
def tensorQuad (f : Fin 3 → Fin 3 → E3 → ℝ) (z : P3) : ℝ :=
  ∑ i, ∑ j, f i j z.1 * z.2 i * z.2 j

lemma tensorQuad_eq_bilin (f : Fin 3 → Fin 3 → E3 → ℝ) (z : P3) :
    tensorQuad f z = bilin (fun i j => f i j z.1) z.2 z.2 := rfl

lemma continuous_tensorQuad {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, Continuous (f i j)) :
    Continuous (tensorQuad f) := by
  unfold tensorQuad
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hv : ∀ k, Continuous fun z : P3 => z.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  exact (((hf i j).comp continuous_fst).mul (hv i)).mul (hv j)

/-- **The radial corrector** from `p₀`: `w(y) = ½ ∫₀^{u(y)} f(γ̇, γ̇)` along the unit-speed
`g₀`-geodesic from `p₀` to `y`, `u = polarCalib` the polar radius. -/
def radialCorrector (U : Set E3) (p₀ : E3) (f : Fin 3 → Fin 3 → E3 → ℝ) (y : E3) : ℝ :=
  (1 / 2) * ∫ τ in (0 : ℝ)..polarRadius μ p₀ (invFunOn (expPolar hμ hR p₀)
      (polarDomain hμ hR p₀ U) y),
    tensorQuad f (φ τ (p₀, polarDir μ p₀ (invFunOn (expPolar hμ hR p₀)
      (polarDomain hμ hR p₀ U) y)))

/-- **The named input: a uniform `C¹` bound for the corrector.** For base points in `P`, the
corrector of a `C¹` tensor `f` supported in `Ω` with `|f|, |Df| ≤ M` is differentiable on
`closure Ω` with `|Dw| ≤ C M`. On paper: the differential of `w` is a linear expression in
`f, Df` along the radial geodesic whose coefficients are the derivatives of `exp_{p₀}⁻¹` and of
the flow, bounded by compactness when `P` is compact in `U \ closure Ω`. -/
def RadialCorrectorBound (U Ω P : Set E3) (C : ℝ) : Prop :=
  ∀ p₀ ∈ P, ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
    (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
    (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
    ∀ y ∈ closure Ω, DifferentiableAt ℝ (radialCorrector hμ hR U p₀ f) y ∧
      ‖fderiv ℝ (radialCorrector hμ hR U p₀ f) y‖ ≤ C * M

variable {hμ hR}

lemma invFunOn_expPolar_smul {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3} (hp₀ : p₀ ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) :
    invFunOn (expPolar hμ hR p₀) (polarDomain hμ hR p₀ U) (expPolar hμ hR p₀ v) = v :=
  (hU.bijOn p₀ hp₀).injOn.leftInvOn_invFunOn hv

/-- Along the radial geodesic: `u(exp_{p₀} v) = N(v)`. -/
lemma polarCalib_expPolar {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3} (hp₀ : p₀ ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) :
    polarCalib hμ hR U p₀ (expPolar hμ hR p₀ v) = polarRadius μ p₀ v := by
  rw [polarCalib, invFunOn_expPolar_smul hU hp₀ hv]

/-- Along the radial geodesic: `w(exp_{p₀} v) = ½ ∫₀^{N(v)} f(γ̇, γ̇)`. -/
lemma radialCorrector_expPolar {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3} (hp₀ : p₀ ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) (f : Fin 3 → Fin 3 → E3 → ℝ) :
    radialCorrector hμ hR U p₀ f (expPolar hμ hR p₀ v) =
      (1 / 2) * ∫ τ in (0 : ℝ)..polarRadius μ p₀ v, tensorQuad f (φ τ (p₀, polarDir μ p₀ v)) := by
  rw [radialCorrector, invFunOn_expPolar_smul hU hp₀ hv]

/-- The radial curve `s ↦ exp_{p₀}(s v)` has velocity `N(v) X` at `s = 1`. -/
lemma hasDerivAt_expPolar_smul {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3}
    {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) :
    HasDerivAt (fun s : ℝ => expPolar hμ hR p₀ (s • v))
      (polarRadius μ p₀ v • expPolarVel hμ hR p₀ v) 1 := by
  set N := polarRadius μ p₀ v
  set θ := polarDir μ p₀ v
  have hN : 0 < N := polarRadius_pos hv.1
  have hE : conformalEnergy μ ((p₀, θ) : P3) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [conformalEnergy_polarDir hv.1]; constructor <;> norm_num
  have hy : ‖(φ N (p₀, θ)).1‖ ≤ R := by
    have : (φ N (p₀, θ)).1 = expPolar hμ hR p₀ v := rfl
    rw [this]
    have h1 := hv.2 1 ⟨one_pos, le_rfl⟩
    rw [one_smul] at h1
    simpa using hU.subset_ball h1
  have hd := hasDerivAt_flow_fst_of_band hμ hR hE hy
  have hi : HasDerivAt (fun s : ℝ => s * N) N 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const N
  have hd' : HasDerivAt (fun t => (φ t (p₀, θ)).1) (φ N (p₀, θ)).2 ((fun s : ℝ => s * N) 1) := by
    simpa using hd
  have hc := hd'.scomp (1 : ℝ) hi
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds one_pos] with s hs
  exact expPolar_smul_eq hμ hR hs

lemma eventually_smul_mem_polarDomain {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3}
    (hp₀ : p₀ ∈ U) {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) :
    ∀ᶠ s : ℝ in 𝓝 1, s • v ∈ polarDomain hμ hR p₀ U := by
  have hc : Continuous fun s : ℝ => s • v := continuous_id.smul continuous_const
  have := hc.continuousAt (x := 1) ((isOpen_polarDomain hμ hR hU hp₀).mem_nhds (by
    simpa using hv))
  exact this

/-- **`Du X = 1`** for the unit radial field `X` at `y = exp_{p₀} v`. -/
theorem fderiv_polarCalib_radial {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3} (hp₀ : p₀ ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U)
    (hd : DifferentiableAt ℝ (polarCalib hμ hR U p₀) (expPolar hμ hR p₀ v)) :
    fderiv ℝ (polarCalib hμ hR U p₀) (expPolar hμ hR p₀ v) (expPolarVel hμ hR p₀ v) = 1 := by
  set N := polarRadius μ p₀ v
  have hN : 0 < N := polarRadius_pos hv.1
  have h1 : HasDerivAt (fun s : ℝ => polarCalib hμ hR U p₀ (expPolar hμ hR p₀ (s • v)))
      (fderiv ℝ (polarCalib hμ hR U p₀) (expPolar hμ hR p₀ v) (N • expPolarVel hμ hR p₀ v)) 1 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) (hasDerivAt_expPolar_smul hU hv)
      (by simp)
  have h2 : HasDerivAt (fun s : ℝ => polarCalib hμ hR U p₀ (expPolar hμ hR p₀ (s • v))) N 1 := by
    have h3 : HasDerivAt (fun s : ℝ => s * N) N 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const N
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [eventually_smul_mem_polarDomain hU hp₀ hv, Ioi_mem_nhds one_pos] with s hs hs0
    rw [polarCalib_expPolar hU hp₀ hs, polarRadius_smul hs0]
  have h := h1.unique h2
  rw [map_smul, smul_eq_mul] at h
  field_simp at h
  linarith [mul_comm N (fderiv ℝ (polarCalib hμ hR U p₀) (expPolar hμ hR p₀ v)
    (expPolarVel hμ hR p₀ v))]

/-- **`Dw X = ½ f(X, X)`** for the unit radial field `X` at `y = exp_{p₀} v`. -/
theorem fderiv_radialCorrector_radial {U : Set E3} (hU : IsSimpleOn hμ hR U) {p₀ : E3}
    (hp₀ : p₀ ∈ U) {v : E3} (hv : v ∈ polarDomain hμ hR p₀ U) {f : Fin 3 → Fin 3 → E3 → ℝ}
    (hf : ∀ i j, Continuous (f i j))
    (hd : DifferentiableAt ℝ (radialCorrector hμ hR U p₀ f) (expPolar hμ hR p₀ v)) :
    fderiv ℝ (radialCorrector hμ hR U p₀ f) (expPolar hμ hR p₀ v) (expPolarVel hμ hR p₀ v) =
      bilin (fun i j => f i j (expPolar hμ hR p₀ v)) (expPolarVel hμ hR p₀ v)
        (expPolarVel hμ hR p₀ v) / 2 := by
  set N := polarRadius μ p₀ v
  set θ := polarDir μ p₀ v
  have hN : 0 < N := polarRadius_pos hv.1
  set G : ℝ → ℝ := fun τ => tensorQuad f (φ τ (p₀, θ)) with hG
  have hGc : Continuous G := (continuous_tensorQuad hf).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have h1 : HasDerivAt (fun s : ℝ => radialCorrector hμ hR U p₀ f (expPolar hμ hR p₀ (s • v)))
      (fderiv ℝ (radialCorrector hμ hR U p₀ f) (expPolar hμ hR p₀ v)
        (N • expPolarVel hμ hR p₀ v)) 1 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) (hasDerivAt_expPolar_smul hU hv)
      (by simp)
  have h2 : HasDerivAt (fun s : ℝ => radialCorrector hμ hR U p₀ f (expPolar hμ hR p₀ (s • v)))
      ((1 / 2) * (G N * N)) 1 := by
    have hI : HasDerivAt (fun T => ∫ τ in (0 : ℝ)..T, G τ) (G N) N :=
      intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
        hGc.aestronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt
    have hi : HasDerivAt (fun s : ℝ => s * N) N 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const N
    have hI' : HasDerivAt (fun T => ∫ τ in (0 : ℝ)..T, G τ) (G N) ((fun s : ℝ => s * N) 1) := by
      simpa using hI
    have h3 := hI'.comp (1 : ℝ) hi
    refine (h3.const_mul (1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_smul_mem_polarDomain hU hp₀ hv, Ioi_mem_nhds one_pos] with s hs hs0
    rw [radialCorrector_expPolar hU hp₀ hs, polarRadius_smul hs0, polarDir_smul hs0]
    rfl
  have h := h1.unique h2
  rw [map_smul, smul_eq_mul] at h
  have hGN : G N = bilin (fun i j => f i j (expPolar hμ hR p₀ v)) (expPolarVel hμ hR p₀ v)
      (expPolarVel hμ hR p₀ v) := rfl
  rw [← hGN]
  have : N * fderiv ℝ (radialCorrector hμ hR U p₀ f) (expPolar hμ hR p₀ v)
      (expPolarVel hμ hR p₀ v) = N * (G N / 2) := by rw [h]; ring
  exact mul_left_cancel₀ hN.ne' this

end Radial

/-! ## The upper bound -/

section Upper

open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift)

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR
local notation "P3" => ConformalGeodesicFlow3D.Phase 3

include hμ in
lemma continuous_perturbedMetric {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, Continuous (f i j)) :
    Continuous (perturbedMetric μ f) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [perturbedMetric, Matrix.of_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact (Real.continuous_exp.comp (continuous_const.mul hμ.continuous)).add (hf j j)
  · simp only [hij, ↓reduceIte, zero_add]; exact hf i j

lemma riemSpeed_perturbedMetric (f : Fin 3 → Fin 3 → E3 → ℝ) (y v : E3) :
    riemSpeed (perturbedMetric μ f) y v =
      √(Real.exp (2 * μ y) * ‖v‖ ^ 2 + bilin (fun i j => f i j y) v v) := by
  rw [riemSpeed]
  congr 1
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [hn]
  simp only [perturbedMetric, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three,
    bilin]
  simp
  ring

lemma perturbedMetric_zero : perturbedMetric μ (fun _ _ _ => 0) = expConformalMetric μ := by
  funext x
  ext i j
  simp only [perturbedMetric, expConformalMetric, Matrix.of_apply, add_zero, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

include hμ in
lemma admissible_chord {S : Set E3} {q : P3} {a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t ∈ Icc a b, (φ t q).1 ∈ S) :
    AdmissibleCurve S (φ a q).1 (φ b q).1 (fun s => (φ (a + (b - a) * s) q).1) := by
  refine ⟨by simp, by simp, fun s hs => hin _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
  have h1 : ContDiff ℝ 1 (fun p : P3 × ℝ => φ p.2 p.1) := by
    exact_mod_cast conformalGeodesicFlow_contDiff hμ hR 1
  exact contDiff_fst.comp (h1.comp (contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id))))

/-- **The quadratic upper bound, on a larger set `S`.** Let `f` be supported in `Ω ⊆ S` and
suppose `d_g ≤ d_{g₀}` on `∂S × ∂S`, distances in `closure S`. Every unit `g₀`-geodesic through
`Ω` is assumed to extend (`hext`) to a chord `[a, b]` of `closure S` of length at most `L` with
endpoints on `∂S`, containing every time it spends in `Ω`, and backwards inside `U` to a base point
`γ(t₀) ∈ P` outside `closure S`. Then `I f ≤ C₀ M²`. With `S = Ω` this is
`rayTensor_le_of_riemDist_le`; with `S` a cube it is the form used with a cube gauge. -/
theorem rayTensor_le_of_riemDist_le_ext {Ω S U P : Set E3} (hΩS : Ω ⊆ S)
    (hU : IsSimpleOn hμ hR U) (hSU : closure S ⊆ U) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcorr : RadialCorrectorBound hμ hR U S P C)
    (hext : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ a b : ℝ, t₀ < a ∧ a ≤ b ∧ b - a ≤ L ∧
      (∀ t, (φ t (sphereLift μ (x, s))).1 ∈ Ω → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, (φ t (sphereLift μ (x, s))).1 ∈ closure S) ∧
      (φ a (sphereLift μ (x, s))).1 ∈ frontier S ∧ (φ b (sphereLift μ (x, s))).1 ∈ frontier S ∧
      (φ t₀ (sphereLift μ (x, s))).1 ∈ P ∧ (φ t₀ (sphereLift μ (x, s))).1 ∉ closure S ∧
      ∀ t ∈ Icc t₀ b, (φ t (sphereLift μ (x, s))).1 ∈ U) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ p ∈ frontier S, ∀ p' ∈ frontier S,
        riemDist (closure S) (perturbedMetric μ f) p p' ≤
          riemDist (closure S) (expConformalMetric μ) p p') →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμ.continuous.continuousOn
  have hΩcR : closure S ⊆ closedBall 0 R := hSU.trans hU.subset_ball
  have hBμ : ∀ y ∈ closure S, |μ y| ≤ B := fun y hy => by
    have := hB y (hΩcR hy); rwa [Real.norm_eq_abs] at this
  set a₀ := Real.exp (-(2 * B)) with ha₀
  have ha₀0 : 0 < a₀ := Real.exp_pos _
  set c := corrConst a₀ C with hc
  have hc18 : 18 ≤ c := by
    rw [hc, corrConst]; have : 0 ≤ 1 / a₀ := by positivity
    nlinarith
  have hc0 : 0 < c := by linarith
  set K := c ^ 2 + 32 * c ^ 2 / a₀ with hK
  have hK0 : 0 ≤ K := by positivity
  set m₀ := min (1 / 4) (a₀ / 4) / c with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set C₀ := max (K * L) (9 * L * Real.exp (2 * B) / m₀) with hC₀
  refine ⟨C₀, (by positivity : (0 : ℝ) ≤ K * L).trans (le_max_left _ _),
    fun f hf hfΩ M hM hfM hdist x hx s hs => ?_⟩
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  have hfb : ∀ i j y, |f i j y| ≤ M := fun i j y => by
    have := hfM i j 0 (by norm_num) y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  obtain ⟨t₀, a, b, ht₀a, hab, hba, hiffΩ, hin, hfa, hfb', hp₀P, hp₀Ω, hUt⟩ := hext x hx s hs
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  -- the integrand along the chord
  set Q : ℝ → ℝ := fun t => tensorQuad f (φ t q) with hQ
  have hQc : Continuous Q := (continuous_tensorQuad hfc).comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hQ0 : ∀ t, t ∉ Ioo a b → Q t = 0 := fun t ht => by
    have h0 : ∀ i j, f i j (φ t q).1 = 0 := fun i j => by
      by_contra hne; exact ht (hiffΩ t (hfΩ i j _ hne))
    simp [hQ, tensorQuad, h0]
  have hray : rayTensor hμ hR f x s = ∫ t in a..b, Q t := by
    have e : rayTensor hμ hR f x s = ∫ t, Q t := by
      simp only [rayTensor, hs, inv_one, one_smul]; rfl
    rw [e, intervalIntegral.integral_of_le hab,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun t ht =>
        hQ0 t fun h => ht (Ioo_subset_Ioc_self h)]
  -- the trivial bound `|I f| ≤ 18 T e^{2B} M`
  have hvel : ∀ t, Real.exp (2 * μ (φ t q).1) * ‖(φ t q).2‖ ^ 2 = 1 := fun t => by
    have : conformalEnergy μ (φ t q) = 1 := by rw [conformalGeodesicFlow_energy, hE]
    simpa [conformalEnergy] using this
  have hQb : ∀ t ∈ Icc a b, |Q t| ≤ 9 * M * Real.exp (2 * B) := fun t ht => by
    have h1 := abs_bilin_le (hfb · · (φ t q).1) (φ t q).2 (φ t q).2
    have hμt := hBμ _ (hin t ht)
    have h2 : ‖(φ t q).2‖ ^ 2 ≤ Real.exp (2 * B) := by
      have := hvel t
      have h3 : ‖(φ t q).2‖ ^ 2 = Real.exp (-(2 * μ (φ t q).1)) := by
        rw [Real.exp_neg]; field_simp; linarith
      rw [h3]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hμt).1])
    calc |Q t| ≤ 9 * M * ‖(φ t q).2‖ * ‖(φ t q).2‖ := h1
      _ = 9 * M * ‖(φ t q).2‖ ^ 2 := by ring
      _ ≤ 9 * M * Real.exp (2 * B) := by gcongr
  have htriv : rayTensor hμ hR f x s ≤ 9 * L * Real.exp (2 * B) * M := by
    rw [hray]
    calc ∫ t in a..b, Q t ≤ ∫ t in a..b, 9 * M * Real.exp (2 * B) :=
          intervalIntegral.integral_mono_on hab (hQc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => (le_abs_self _).trans (hQb t ht)
      _ = (b - a) * (9 * M * Real.exp (2 * B)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ L * (9 * M * Real.exp (2 * B)) := by gcongr
      _ = _ := by ring
  by_cases hMs : m₀ < M
  · -- large `M`: the trivial bound
    refine htriv.trans ?_
    have h1 : 9 * L * Real.exp (2 * B) * M ≤ 9 * L * Real.exp (2 * B) / m₀ * M ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₀0]
      have : 0 ≤ 9 * L * Real.exp (2 * B) * M := by positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  push Not at hMs
  -- small `M`: the corrected calibration
  set p₀ := (φ t₀ q).1 with hp₀
  set w₀ := (φ t₀ q).2 with hw₀
  have hp₀U' : p₀ ∈ U := hUt t₀ ⟨le_rfl, by linarith⟩
  have hshift : ∀ σ, φ σ (p₀, w₀) = φ (σ + t₀) q := fun σ => by
    rw [show ((p₀, w₀) : P3) = φ t₀ q from rfl, ← conformalGeodesicFlow_add]
  have hEp : conformalEnergy μ (p₀, w₀) = 1 := by
    rw [show ((p₀, w₀) : P3) = φ t₀ q from rfl, conformalGeodesicFlow_energy, hE]
  have hEb : conformalEnergy μ (p₀, w₀) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hEp]; constructor <;> norm_num
  have hw0 : w₀ ≠ 0 := fun h0 => by
    have : conformalEnergy μ (p₀, w₀) = 0 := by simp [conformalEnergy, h0]
    rw [this] at hEp; exact zero_ne_one hEp
  have hinU : ∀ σ ∈ Icc 0 (b - t₀), (φ σ (p₀, w₀)).1 ∈ U := fun σ hσ => by
    rw [hshift]; exact hUt _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hball : ∀ σ ∈ Icc 0 (b - t₀), ‖(φ σ (p₀, w₀)).1‖ ≤ R :=
    fun σ hσ => by simpa using hU.subset_ball (hinU σ hσ)
  have hexp : ∀ σ ∈ Ioc 0 (b - t₀), expPolar hμ hR p₀ (σ • w₀) = (φ σ (p₀, w₀)).1 :=
    fun σ hσ => expPolar_smul hμ hR hEb hσ.1 fun u hu => hball u ⟨hu.1, hu.2.trans hσ.2⟩
  have hdom : ∀ σ ∈ Ioc 0 (b - t₀), σ • w₀ ∈ polarDomain hμ hR p₀ U := by
    intro σ hσ
    refine ⟨smul_ne_zero hσ.1.ne' hw0, fun r hr => ?_⟩
    have hrs : r * σ ∈ Ioc 0 (b - t₀) := ⟨mul_pos hr.1 hσ.1, by nlinarith [hr.2, hσ.2, hσ.1]⟩
    rw [smul_smul, hexp _ hrs]
    exact hinU _ ⟨hrs.1.le, hrs.2⟩
  have hN1 : polarRadius μ p₀ w₀ = 1 := by
    rw [polarRadius_eq_sqrt, hEp, Real.sqrt_one]
  have hrad : ∀ σ : ℝ, 0 < σ → polarRadius μ p₀ (σ • w₀) = σ := fun σ hσ => by
    rw [polarRadius_smul hσ, hN1, mul_one]
  have hdir : ∀ σ : ℝ, 0 < σ → polarDir μ p₀ (σ • w₀) = w₀ := fun σ hσ => by
    rw [polarDir_smul hσ, polarDir, hN1, inv_one, one_smul]
  -- values of `u` and `w` on the chord
  have hpt : ∀ t ∈ Ioc t₀ b, (φ t q).1 = expPolar hμ hR p₀ ((t - t₀) • w₀) := fun t ht => by
    rw [hexp _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hshift, sub_add_cancel]
  have hu_val : ∀ t ∈ Ioc t₀ b, polarCalib hμ hR U p₀ (φ t q).1 = t - t₀ := fun t ht => by
    have hσ : t - t₀ ∈ Ioc 0 (b - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hpt t ht, polarCalib_expPolar hU hp₀U' (hdom _ hσ), hrad _ hσ.1]
  have hw_val : ∀ t ∈ Ioc t₀ b, radialCorrector hμ hR U p₀ f (φ t q).1 =
      (1 / 2) * ∫ τ in t₀..t, Q τ := fun t ht => by
    have hσ : t - t₀ ∈ Ioc 0 (b - t₀) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hpt t ht, radialCorrector_expPolar hU hp₀U' (hdom _ hσ), hrad _ hσ.1, hdir _ hσ.1]
    congr 1
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right (fun τ => tensorQuad f (φ τ q)) t₀]
    simp [hQ]
  have hQa : ∫ τ in t₀..a, Q τ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => hQ0 τ fun h => by
      rw [uIcc_of_le ht₀a.le] at hτ; linarith [hτ.2, h.1]]
    simp
  have hwp : radialCorrector hμ hR U p₀ f (φ a q).1 = 0 := by
    rw [hw_val a ⟨ht₀a, hab⟩, hQa, mul_zero]
  have hwq : radialCorrector hμ hR U p₀ f (φ b q).1 = (1 / 2) * rayTensor hμ hR f x s := by
    rw [hw_val b ⟨by linarith, le_rfl⟩, hray,
      ← intervalIntegral.integral_add_adjacent_intervals (hQc.intervalIntegrable t₀ a)
        (hQc.intervalIntegrable a b), hQa, zero_add]
  have hup : polarCalib hμ hR U p₀ (φ a q).1 = a - t₀ := hu_val a ⟨ht₀a, hab⟩
  have huq : polarCalib hμ hR U p₀ (φ b q).1 = b - t₀ := hu_val b ⟨by linarith, le_rfl⟩
  -- the calibration `Φ = u + w`
  set Φ : E3 → ℝ := fun y => polarCalib hμ hR U p₀ y + radialCorrector hμ hR U p₀ f y with hΦ
  have hyU : ∀ y ∈ closure S, y ∈ U \ {p₀} := fun y hy =>
    ⟨hSU hy, fun he => hp₀Ω (he ▸ hy)⟩
  have hud : ∀ y ∈ closure S, DifferentiableAt ℝ (polarCalib hμ hR U p₀) y := fun y hy =>
    ((polarCalib_contDiffAt_norm_le hμ hR hU hp₀U' (hyU y hy)).1).differentiableAt one_ne_zero
  have hwd := hcorr p₀ hp₀P f hf (fun i j x hx => hΩS (hfΩ i j x hx)) M hM hfM
  have hΦd : ∀ y ∈ closure S, DifferentiableAt ℝ Φ y := fun y hy =>
    (hud y hy).add (hwd y hy).1
  set κ := K * M ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set k := √(1 + κ) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hsm : c * M ≤ 1 / 4 ∧ c * M ≤ a₀ / 4 := by
    have h1 : c * M ≤ min (1 / 4) (a₀ / 4) := by
      calc c * M ≤ c * m₀ := mul_le_mul_of_nonneg_left hMs hc0.le
        _ = min (1 / 4) (a₀ / 4) := by rw [hm₀]; field_simp
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  have hsm3 : (c * M) ^ 2 ≤ a₀ / 4 := by
    have h0 : 0 ≤ c * M := by positivity
    nlinarith [hsm.1, hsm.2]
  have hΦk : ∀ y ∈ closure S, ∀ v, fderiv ℝ Φ y v ≤ k * riemSpeed (perturbedMetric μ f) y v := by
    intro y hy v
    obtain ⟨hvD, hvy⟩ := invFunOn_pos ((hU.bijOn p₀ hp₀U').surjOn (hyU y hy))
    set v' := invFunOn (expPolar hμ hR p₀) (polarDomain hμ hR p₀ U) y
    set X := expPolarVel hμ hR p₀ v' with hX
    have hXy : (φ (polarRadius μ p₀ v') (p₀, polarDir μ p₀ v')).1 = y := hvy
    have hXe : Real.exp (2 * μ y) * ‖X‖ ^ 2 = 1 := by
      have h1 : conformalEnergy μ (φ (polarRadius μ p₀ v') (p₀, polarDir μ p₀ v')) = 1 := by
        rw [conformalGeodesicFlow_energy, conformalEnergy_polarDir hvD.1]
      rw [conformalEnergy, hXy] at h1
      exact h1
    have hμy := hBμ y hy
    have hay : a₀ ≤ Real.exp (2 * μ y) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hμy).1])
    have hℓ : ‖fderiv ℝ (polarCalib hμ hR U p₀) y‖ ^ 2 ≤ Real.exp (2 * μ y) := by
      have h1 := (polarCalib_contDiffAt_norm_le hμ hR hU hp₀U' (hyU y hy)).2
      have h2 : Real.exp (2 * μ y) = Real.exp (μ y) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hℓX : fderiv ℝ (polarCalib hμ hR U p₀) y X = 1 := by
      have := fderiv_polarCalib_radial hU hp₀U' hvD (by rw [hvy]; exact hud y hy)
      rwa [hvy] at this
    have hωX : fderiv ℝ (radialCorrector hμ hR U p₀ f) y X =
        bilin (fun i j => f i j y) X X / 2 := by
      have := fderiv_radialCorrector_radial hU hp₀U' hvD hfc (by rw [hvy]; exact (hwd y hy).1)
      rwa [hvy] at this
    obtain ⟨hS0, hsq⟩ := sq_le_of_corrector ha₀0 hay hC hM (fun i j => hfb i j y) hXe hℓ hℓX
      hωX (hwd y hy).2 hsm.1 hsm.2 hsm3 v
    have hfd : fderiv ℝ Φ y v = fderiv ℝ (polarCalib hμ hR U p₀) y v +
        fderiv ℝ (radialCorrector hμ hR U p₀ f) y v := by
      rw [hΦ, fderiv_fun_add (hud y hy) (hwd y hy).1]
      rfl
    rw [hfd, riemSpeed_perturbedMetric, hk, ← Real.sqrt_mul (by linarith)]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  -- integrate along competitors
  have hne : ∃ γ, AdmissibleCurve (closure S) (φ a q).1 (φ b q).1 γ :=
    ⟨_, admissible_chord hμ hR hab hin⟩
  have hcal := sub_le_mul_riemDist (continuous_perturbedMetric hμ hfc) hΦd hk0 hΦk hne
  have hd0 : riemDist (closure S) (expConformalMetric μ) (φ a q).1 (φ b q).1 ≤ b - a := by
    have h1 := riemDist_le_integral hμ hR (f := fun _ _ _ => 0) hΩcR hE hab hin
    rw [perturbedMetric_zero] at h1
    simpa using h1
  have hchain : Φ (φ b q).1 - Φ (φ a q).1 ≤ k * (b - a) :=
    hcal.trans (mul_le_mul_of_nonneg_left ((hdist _ hfa _ hfb').trans hd0) hk0.le)
  have hΦv : Φ (φ b q).1 - Φ (φ a q).1 = (b - a) + (1 / 2) * rayTensor hμ hR f x s := by
    simp only [hΦ, hup, huq, hwp, hwq]; ring
  have hk1 : k ≤ 1 + κ / 2 := by
    rw [hk, Real.sqrt_le_iff]
    have e : (1 + κ / 2) ^ 2 = 1 + κ + κ ^ 2 / 4 := by ring
    exact ⟨by positivity, by rw [e]; linarith [sq_nonneg κ]⟩
  have hI : rayTensor hμ hR f x s ≤ κ * (b - a) := by
    have h1 : k * (b - a) ≤ (1 + κ / 2) * (b - a) := mul_le_mul_of_nonneg_right hk1 (by linarith)
    linarith
  calc rayTensor hμ hR f x s ≤ κ * (b - a) := hI
    _ ≤ κ * L := mul_le_mul_of_nonneg_left hba hκ0
    _ = K * L * M ^ 2 := by rw [hκ]; ring
    _ ≤ C₀ * M ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- **The quadratic upper bound from boundary distances.** If `d_g ≤ d_{g₀}` on `∂Ω × ∂Ω`,
`g = e^{2μ}δ + f`, then `I f ≤ C₀ M²` for every `M` bounding `f` and `Df`. The base points of the
corrected calibrations are taken in `P` (`hback`), where the corrector bound holds. -/
theorem rayTensor_le_of_riemDist_le {h : E3 → ℝ} (hh : ContDiff ℝ 2 h)
    (hfol : ConvexFoliation μ hR h) {Ω : Set E3} (hΩ : Ω = {x | h x < 0})
    (hΩR : Ω ⊆ closedBall 0 R) (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3}
    (hU : IsSimpleOn hμ hR U) (hΩU : closure Ω ⊆ U) {P : Set E3} {C : ℝ} (hC : 0 ≤ C)
    (hcorr : RadialCorrectorBound hμ hR U Ω P C)
    (hback : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ < 0, (φ t₀ (sphereLift μ (x, s))).1 ∈ P ∧
      (φ t₀ (sphereLift μ (x, s))).1 ∉ closure Ω ∧
      ∀ t ∈ Icc t₀ 0, (φ t (sphereLift μ (x, s))).1 ∈ U) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ Ω) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
        riemDist (closure Ω) (perturbedMetric μ f) p p' ≤
          riemDist (closure Ω) (expConformalMetric μ) p p') →
      ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → rayTensor hμ hR f x s ≤ C₀ * M ^ 2 := by
  obtain ⟨T, hT0, hT⟩ := CurvedRaySmall3D.exists_exit_time hμ hR hh hfol hΩ hΩR hsc
    (subset_refl Ω)
  refine rayTensor_le_of_riemDist_le_ext hμ hR (subset_refl Ω) hU hΩU hC
    (by positivity : (0 : ℝ) ≤ 2 * T) hcorr fun x hx s hs => ?_
  set q := sphereLift μ (x, s) with hq
  have hE : conformalEnergy μ q = 1 := by
    rw [hq, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]; simp [hs]
  obtain ⟨a, b, ha0, hb0, hiff, hfa, hfb', -⟩ := exists_chord_times hμ hR hh hfol hΩ hΩR hsc
    (q := q) hx (by rw [hE]; constructor <;> norm_num)
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Icc a b, (φ t q).1 ∈ closure Ω := fun t ht => by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact frontier_subset_closure hfa
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]; exact frontier_subset_closure hfb'
    exact subset_closure ((hiff t).2 ⟨h1, h2⟩)
  have hTin : ∀ t ∈ Ioo a b, |t| < T := fun t ht => by
    by_contra hle
    exact hT x hx s hs t (not_lt.1 hle) ((hiff t).2 ht)
  have haT : -T ≤ a := by
    by_contra hlt; push Not at hlt
    have := hTin (-T) ⟨hlt, by linarith⟩
    rw [abs_neg, abs_of_nonneg hT0] at this; exact lt_irrefl _ this
  have hbT : b ≤ T := by
    by_contra hlt; push Not at hlt
    have := hTin T ⟨by linarith, hlt⟩
    rw [abs_of_nonneg hT0] at this; exact lt_irrefl _ this
  obtain ⟨t₀, ht₀, hp₀P, hp₀Ω, hp₀U⟩ := hback x hx s hs
  have ht₀a : t₀ < a := by
    by_contra hle; push Not at hle
    exact hp₀Ω (hin t₀ ⟨hle, by linarith⟩)
  refine ⟨t₀, a, b, ht₀a, hab, by linarith, fun t ht => (hiff t).1 ht, hin, hfa, hfb', hp₀P, hp₀Ω,
    fun t ht => ?_⟩
  rcases le_or_gt t 0 with h | h
  · exact hp₀U t ⟨ht.1, h⟩
  · exact hΩU (hin t ⟨by linarith, ht.2⟩)

end Upper

/-! ## Rigidity from equal boundary distances -/

section Rigidity

open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D (ConvexFoliation)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift curvForm)
open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D (pd)
open MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

include hR in
/-- A function supported in `closedBall 0 R` with `|D¹⁶ F| ≤ ε` has `|F| ≤ (2R + 1)¹⁶ ε`. -/
lemma abs_le_of_iteratedFDeriv_sixteen {F : E3 → ℝ} (hF : ContDiff ℝ 16 F)
    (hs : tsupport F ⊆ closedBall 0 R) {ε : ℝ} (hε : ∀ x, ‖iteratedFDeriv ℝ 16 F x‖ ≤ ε)
    (x : E3) : |F x| ≤ (2 * R + 1) ^ 16 * ε := by
  have key : ∀ k ≤ 16, ∀ x, ‖iteratedFDeriv ℝ (16 - k) F x‖ ≤ (2 * R + 1) ^ k * ε := by
    intro k
    induction k with
    | zero => intro _ x; simpa using hε x
    | succ k ih =>
      intro hk x
      have h1 := LocalGaugeRigidity3D.iteratedFDeriv_le_succ (n := 16) hF hR hs
        (j := 16 - (k + 1)) (by omega) (B := (2 * R + 1) ^ k * ε)
        (fun y => by rw [show 16 - (k + 1) + 1 = 16 - k by omega]; exact ih (by omega) y) x
      calc ‖iteratedFDeriv ℝ (16 - (k + 1)) F x‖ ≤ (2 * R + 1) * ((2 * R + 1) ^ k * ε) := h1
        _ = (2 * R + 1) ^ (k + 1) * ε := by ring
  have := key 16 le_rfl x
  rwa [Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

/-- **Local rigidity in semigeodesic gauge from equal boundary distances.** Rung 2c with
`d_g = d_{g₀}` on `∂Ω × ∂Ω` as the only comparison: no length or volume comparison is assumed.
The remaining inputs are the gauge `f(∂₀, ·) = 0`, the support in `K`, smallness of sixteen
derivatives, and the corrector bound `RadialCorrectorBound` with base points `P`. -/
theorem exists_gauge_rigidity_of_riemDist_eq (hμ1 : ∀ i, i ≠ 0 → ∀ x, pd i μ x = 0)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h) {Ω : Set E3}
    (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R)
    (hsc : StrictlyConvexOver μ hR h (closure Ω)) {U : Set E3} (hU : IsSimpleOn hμ hR U)
    (hΩU : closure Ω ⊆ U) {K : Set E3} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) {P : Set E3} {C : ℝ}
    (hC : 0 ≤ C) (hcorr : RadialCorrectorBound hμ hR U Ω P C)
    (hback : ∀ x ∈ Ω, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ < 0, (φ t₀ (sphereLift μ (x, s))).1 ∈ P ∧
      (φ t₀ (sphereLift μ (x, s))).1 ∉ closure Ω ∧
      ∀ t ∈ Icc t₀ 0, (φ t (sphereLift μ (x, s))).1 ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω,
        riemDist (closure Ω) (perturbedMetric μ f) p p' =
          riemDist (closure Ω) (expConformalMetric μ) p p') →
        ∀ i j x, f i j x = 0 := by
  obtain ⟨C₀, hC₀, hup⟩ := rayTensor_le_of_riemDist_le hμ hR hh hfol hΩ hΩR hsc hU hΩU hC hcorr
    hback
  obtain ⟨ε₁, hε₁, H⟩ := exists_gauge_rigidity_of_ray_le hμ hR hμ1 hK hh hfol hΩ hΩc hΩR hsc hKc
    hKΩ hC₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hμ.continuous.continuousOn
  set D := (2 * R + 1) ^ 16 with hD
  have hD0 : 0 < D := by positivity
  set ε := min ε₁ (Real.exp (-(2 * B)) / (3 * D)) with hε
  have hε0 : 0 < ε := lt_min hε₁ (by positivity)
  refine ⟨ε, hε0, fun f hf hfs hfK hfg hf16 hdist => ?_⟩
  have hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω := fun i j x hx => hKΩ (hfK i j x hx)
  have hsmall : ∀ i j x, |f i j x| ≤ Real.exp (2 * μ x) / 3 := fun i j x => by
    by_cases hx : f i j x = 0
    · rw [hx, abs_zero]; positivity
    have hxR : x ∈ closedBall (0 : E3) R := hΩR (hfΩ i j x hx)
    have hts : tsupport (f i j) ⊆ closedBall 0 R := closure_minimal
      (fun y hy => hKΩ.trans hΩR (hfK i j y hy)) isClosed_closedBall
    have h1 := abs_le_of_iteratedFDeriv_sixteen hR (hf i j) hts
      (fun y => (hf16 i j y).trans (min_le_left _ _)) x
    have h1' := abs_le_of_iteratedFDeriv_sixteen hR (hf i j) hts
      (fun y => (hf16 i j y).trans (min_le_right _ _)) x
    have h2 : D * (Real.exp (-(2 * B)) / (3 * D)) = Real.exp (-(2 * B)) / 3 := by
      field_simp
    have h3 : Real.exp (-(2 * B)) ≤ Real.exp (2 * μ x) := by
      have := hB x hxR
      rw [Real.norm_eq_abs] at this
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 this).1])
    calc |f i j x| ≤ D * (Real.exp (-(2 * B)) / (3 * D)) := h1'
      _ = Real.exp (-(2 * B)) / 3 := h2
      _ ≤ _ := by linarith
  have hfc : ∀ i j, Continuous (f i j) := fun i j => (hf i j).continuous
  refine H f hf hfs hfK hfg (fun i j x => (hf16 i j x).trans (min_le_left _ _))
    (fun x hx s hs => rayTensor_nonneg_of_riemDist_le hμ hR hh hfol hΩ hΩR hsc hU hΩU hfc hfΩ
      hsmall (fun p hp p' hp' => (hdist p hp p' hp').ge) hx hs)
    (fun M hM hfM x hx s hs => hup f (fun i j => (hf i j).of_le (by norm_num)) hfΩ M hM
      (fun i j m hm y => hfM i j m (by omega) y) (fun p hp p' hp' => (hdist p hp p' hp').le) x hx
      s hs)

end Rigidity

end

end MathlibExt.Analysis.Scattering.RayUpperBound3D
