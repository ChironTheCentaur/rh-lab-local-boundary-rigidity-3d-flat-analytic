/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Derivatives of `F ∘ u - F ∘ v` are controlled by those of `u - v` (BR1 smallness)

If `F` has bounded derivatives of orders `1, …, k + 1`, `u` and `v` have bounded derivatives of
orders `1, …, k`, and `‖D^i (u - v)‖ ≤ η` for `i ≤ k`, then

  `‖D^i (F ∘ u - F ∘ v)‖ ≤ C η`  for `i ≤ k`,

with `C` depending only on `k` and the bounds. Proved by induction on `k` with the identity
`D(F ∘ u - F ∘ v) = (DF ∘ u - DF ∘ v) · Du + (DF ∘ v) · (Du - Dv)`: the first bracket is the
same statement one order lower for `DF`, the rest is Leibniz (`norm_iteratedFDeriv_le_of_bilinear`)
and the Faà di Bruno bound `norm_iteratedFDeriv_comp_le`. No bound on `u` or `v` themselves
(order `0`) is needed, so `u` may contain the identity.

This is used for the cut-off Hamiltonian field `V_G = F̃(q, G(x), DG(x))` and for `g ∘ ψ`.

## Main results
* `CompDiffBound k`: the statement above, for all spaces.
* `compDiffBound : ∀ k, CompDiffBound k`.
* `norm_iteratedFDeriv_comp_sub_comp_le`: the unpacked form.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.CompDifference

open Set ContinuousLinearMap
open scoped Nat

/-- **The composition-difference bound at order `k`**, uniformly over all `F`, `u`, `v` with the
given bounds. -/
def CompDiffBound (k : ℕ) : Prop :=
  ∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Y → Z) (u v : X → Y) (η : ℝ), ContDiff ℝ (k + 1) F → ContDiff ℝ k u →
      ContDiff ℝ k v →
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ y, ‖iteratedFDeriv ℝ j F y‖ ≤ B) →
      (∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ B) →
      (∀ i, 1 ≤ i → i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i v x‖ ≤ B) →
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun y => u y - v y) x‖ ≤ η) →
      ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (fun y => F (u y) - F (v y)) x‖ ≤ C * η

theorem compDiffBound_zero : CompDiffBound 0 := by
  intro X Y Z _ _ _ _ _ _ B
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro F u v η hF _ _ hFb _ _ hη i hi x
  obtain rfl : i = 0 := by omega
  have hη0 := hη 0 le_rfl x
  rw [norm_iteratedFDeriv_zero] at hη0 ⊢
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hb : ∀ y ∈ (univ : Set Y), ‖fderiv ℝ F y‖ ≤ max B 0 := fun y _ => by
    have := hFb 1 le_rfl le_rfl y
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_left _ _)
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hFd y) hb
    (mem_univ (v x)) (mem_univ (u x))
  exact this.trans (mul_le_mul_of_nonneg_left hη0 (le_max_right _ _))

theorem compDiffBound_succ (k : ℕ) (ih : CompDiffBound k) : CompDiffBound (k + 1) := by
  intro X Y Z _ _ _ _ _ _ B
  obtain ⟨C0, hC0, h0⟩ := ih X Y Z B
  obtain ⟨C1, hC1, h1⟩ := ih X Y (Y →L[ℝ] Z) B
  set B' : ℝ := max B 0 with hB'
  set D : ℝ := max B 1 with hD
  set Cv : ℝ := (k ! : ℝ) * B' * D ^ k with hCv
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  have hCv0 : 0 ≤ Cv := by positivity
  refine ⟨max C0 ((2 : ℝ) ^ k * (C1 * B' + Cv)), le_max_of_le_left hC0, ?_⟩
  intro F u v η hF hu hv hFb hub hvb hη i hi x
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (Nat.zero_le _) x)
  rcases Nat.lt_or_ge i (k + 1) with hik | hik
  · have := h0 F u v η (hF.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)))
      (hu.of_le (by exact_mod_cast (by omega : k ≤ k + 1)))
      (hv.of_le (by exact_mod_cast (by omega : k ≤ k + 1)))
      (fun j hj1 hj2 => hFb j hj1 (by omega)) (fun i h1 h2 => hub i h1 (by omega))
      (fun i h1 h2 => hvb i h1 (by omega)) (fun i hi => hη i (by omega)) i (by omega) x
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0)
  obtain rfl : i = k + 1 := by omega
  -- smoothness
  have hFd : ContDiff ℝ (k + 1) (fderiv ℝ F) :=
    hF.fderiv_right (by push_cast; exact le_rfl)
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hDu : ContDiff ℝ k (fderiv ℝ u) := hu.fderiv_right (by push_cast; exact le_rfl)
  have hDv : ContDiff ℝ k (fderiv ℝ v) := hv.fderiv_right (by push_cast; exact le_rfl)
  have huk : ContDiff ℝ k u := hu.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hvk : ContDiff ℝ k v := hv.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hFdk : ContDiff ℝ k (fderiv ℝ F) := hFd.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have hA : ContDiff ℝ k (fun y => fderiv ℝ F (u y) - fderiv ℝ F (v y)) :=
    (hFdk.comp huk).sub (hFdk.comp hvk)
  have hFv : ContDiff ℝ k (fun y => fderiv ℝ F (v y)) := hFdk.comp hvk
  have hDuv : ContDiff ℝ k (fun y => fderiv ℝ u y - fderiv ℝ v y) := hDu.sub hDv
  -- the derivative identity
  have hderiv : fderiv ℝ (fun y => F (u y) - F (v y)) = fun y =>
      compL ℝ X Y Z (fderiv ℝ F (u y) - fderiv ℝ F (v y)) (fderiv ℝ u y) +
        compL ℝ X Y Z (fderiv ℝ F (v y)) (fderiv ℝ u y - fderiv ℝ v y) := by
    funext y
    rw [fderiv_fun_sub (f := fun z => F (u z)) (g := fun z => F (v z))
        ((hFdiff _).comp y (hud y)) ((hFdiff _).comp y (hvd y)),
      fderiv_fun_comp y (hFdiff _) (hud y), fderiv_fun_comp y (hFdiff _) (hvd y)]
    ext w
    simp only [sub_apply, add_apply, compL_apply, map_sub]
    abel
  have hduv : (fun y => fderiv ℝ u y - fderiv ℝ v y) = fderiv ℝ (fun y => u y - v y) := by
    funext y; rw [fderiv_fun_sub (hud y) (hvd y)]
  rw [← norm_iteratedFDeriv_fderiv, hderiv]
  have hT1 : ContDiff ℝ k (fun y =>
      compL ℝ X Y Z (fderiv ℝ F (u y) - fderiv ℝ F (v y)) (fderiv ℝ u y)) :=
    hA.clm_comp hDu
  have hT2 : ContDiff ℝ k (fun y =>
      compL ℝ X Y Z (fderiv ℝ F (v y)) (fderiv ℝ u y - fderiv ℝ v y)) :=
    hFv.clm_comp hDuv
  rw [fun_iteratedFDeriv_add_apply (hT1.contDiffAt) (hT2.contDiffAt)]
  -- term 1
  have e1 : ‖iteratedFDeriv ℝ k (fun y =>
      compL ℝ X Y Z (fderiv ℝ F (u y) - fderiv ℝ F (v y)) (fderiv ℝ u y)) x‖ ≤
      (2 : ℝ) ^ k * (C1 * B' * η) := by
    refine ((compL ℝ X Y Z).norm_iteratedFDeriv_le_of_bilinear hA hDu x le_rfl).trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity)
      (norm_compL_le ℝ X Y Z)).trans ?_
    have hsum : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ F (u y) - fderiv ℝ F (v y)) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ u) x‖ ≤ (k.choose i : ℝ) * (C1 * B' * η) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hFdb : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ y, ‖iteratedFDeriv ℝ j (fderiv ℝ F) y‖ ≤ B := by
        intro j hj1 hj2 y
        rw [norm_iteratedFDeriv_fderiv]
        exact hFb (j + 1) (by omega) (by omega) y
      have ha := h1 (fderiv ℝ F) u v η hFd huk hvk hFdb
        (fun i h1 h2 => hub i h1 (by omega)) (fun i h1 h2 => hvb i h1 (by omega))
        (fun i hi => hη i (by omega)) i hik x
      have hb : ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ u) x‖ ≤ B' := by
        rw [norm_iteratedFDeriv_fderiv]
        exact (hub (k - i + 1) (by omega) (by omega) x).trans (le_max_left _ _)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ (C1 * η) * B' := mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = C1 * B' * η := by ring
    refine (Finset.sum_le_sum hsum).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose k
  -- term 2
  have e2 : ‖iteratedFDeriv ℝ k (fun y =>
      compL ℝ X Y Z (fderiv ℝ F (v y)) (fderiv ℝ u y - fderiv ℝ v y)) x‖ ≤
      (2 : ℝ) ^ k * (Cv * η) := by
    refine ((compL ℝ X Y Z).norm_iteratedFDeriv_le_of_bilinear hFv hDuv x le_rfl).trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity)
      (norm_compL_le ℝ X Y Z)).trans ?_
    have hsum : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ F (v y)) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y => fderiv ℝ u y - fderiv ℝ v y) x‖ ≤
            (k.choose i : ℝ) * (Cv * η) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ha : ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ F (v y)) x‖ ≤ Cv := by
        have hc := norm_iteratedFDeriv_comp_le (g := fderiv ℝ F) (f := v) hFdk hvk
          (by exact_mod_cast hik) x (C := B') (D := D)
          (fun j hj => by
            rw [norm_iteratedFDeriv_fderiv]
            exact (hFb (j + 1) (by omega) (by omega) _).trans (le_max_left _ _))
          (fun j hj1 hj2 => (hvb j hj1 (by omega) x).trans
            ((le_max_left _ _).trans (le_self_pow₀ hD1 (by omega))))
        refine hc.trans ?_
        have hf : (i ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hik
        have hp : D ^ i ≤ D ^ k := pow_le_pow_right₀ hD1 hik
        calc (i ! : ℝ) * B' * D ^ i ≤ (k ! : ℝ) * B' * D ^ k := by gcongr
          _ = Cv := rfl
      have hb : ‖iteratedFDeriv ℝ (k - i) (fun y => fderiv ℝ u y - fderiv ℝ v y) x‖ ≤ η := by
        rw [hduv, norm_iteratedFDeriv_fderiv]
        exact hη (k - i + 1) (by omega) x
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _) hCv0)
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hsum).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose k
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ k * (C1 * B' * η) + (2 : ℝ) ^ k * (Cv * η) := add_le_add e1 e2
    _ = (2 : ℝ) ^ k * (C1 * B' + Cv) * η := by ring
    _ ≤ max C0 ((2 : ℝ) ^ k * (C1 * B' + Cv)) * η :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hη0

/-- **The composition-difference bound, every order.** -/
theorem compDiffBound : ∀ k, CompDiffBound k
  | 0 => compDiffBound_zero
  | k + 1 => compDiffBound_succ k (compDiffBound k)

/-! ## Bookkeeping for the tangent-lift induction -/

section Bookkeeping

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `‖D^{n+1} f x - D^{n+1} g x‖ = ‖D^n (Df) x - D^n (Dg) x‖`. -/
theorem norm_iteratedFDeriv_succ_sub (n : ℕ) (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ (n + 1) f x - iteratedFDeriv ℝ (n + 1) g x‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ g) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply]
  rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

/-- `‖D^0 f x - D^0 g x‖ = ‖f x - g x‖`. -/
theorem norm_iteratedFDeriv_zero_sub (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply]
  rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

/-- Restricting to a slice `y ↦ (y, a)` and projecting to the second factor does not increase the
distance between `n`-th derivatives. -/
theorem norm_iteratedFDeriv_slice_snd_sub_le {n : ℕ} {Φ Ψ : E × F → G × F}
    (hΦ : ContDiff ℝ n Φ) (hΨ : ContDiff ℝ n Ψ) (a : F) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => (Φ (y, a)).2) x - iteratedFDeriv ℝ n (fun y => (Ψ (y, a)).2) x‖ ≤
      ‖iteratedFDeriv ℝ n Φ (x, a) - iteratedFDeriv ℝ n Ψ (x, a)‖ := by
  set c : E × F := (0, a)
  set L : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  set S : G × F →L[ℝ] F := ContinuousLinearMap.snd ℝ G F
  have key : ∀ {Θ : E × F → G × F}, ContDiff ℝ n Θ →
      iteratedFDeriv ℝ n (fun y => (Θ (y, a)).2) x =
        S.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ n Θ (x, a)).compContinuousLinearMap fun _ => L) := by
    intro Θ hΘ
    have h1 : (fun y => (Θ (y, a)).2) = S ∘ ((fun z => Θ (z + c)) ∘ L) := by
      funext y; simp [S, L, c]
    have hΘc : ContDiff ℝ n (fun z => Θ (z + c)) := hΘ.comp (contDiff_id.add contDiff_const)
    rw [h1, S.iteratedFDeriv_comp_left (hΘc.comp L.contDiff).contDiffAt le_rfl,
      L.iteratedFDeriv_comp_right hΘc x le_rfl, iteratedFDeriv_comp_add_right' n c]
    simp [L, c]
  rw [key hΦ, key hΨ]
  have hsub : S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n Φ (x, a)).compContinuousLinearMap fun _ => L) -
      S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n Ψ (x, a)).compContinuousLinearMap fun _ => L) =
      S.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n Φ (x, a) - iteratedFDeriv ℝ n Ψ (x, a)).compContinuousLinearMap
          fun _ => L) := by
    ext m; simp
  rw [hsub]
  refine (S.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := G) (F := F))).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E F)

end Bookkeeping

/-! ## The tangent lift and its derivative bounds -/

section TangentLift

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_iteratedFDeriv_comp_fst_le {f : E → G} {n : ℕ} (hf : ContDiff ℝ n f) {i : ℕ}
    (hi : i ≤ n) (p : E × F) :
    ‖iteratedFDeriv ℝ i (fun q : E × F => f q.1) p‖ ≤ ‖iteratedFDeriv ℝ i f p.1‖ := by
  have h := (ContinuousLinearMap.fst ℝ E F).iteratedFDeriv_comp_right hf p
    (by exact_mod_cast hi)
  rw [show (fun q : E × F => f q.1) = f ∘ ContinuousLinearMap.fst ℝ E F from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_fst_le (𝕜 := ℝ) (E := E) (F := F))

theorem norm_iteratedFDeriv_comp_snd_le {f : F → G} {n : ℕ} (hf : ContDiff ℝ n f) {i : ℕ}
    (hi : i ≤ n) (p : E × F) :
    ‖iteratedFDeriv ℝ i (fun q : E × F => f q.2) p‖ ≤ ‖iteratedFDeriv ℝ i f p.2‖ := by
  have h := (ContinuousLinearMap.snd ℝ E F).iteratedFDeriv_comp_right hf p
    (by exact_mod_cast hi)
  rw [show (fun q : E × F => f q.2) = f ∘ ContinuousLinearMap.snd ℝ E F from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_snd_le (𝕜 := ℝ) (E := E) (F := F))

/-- The (cut-off) **tangent lift** `TU(y, A) = (U y, DU(y) ∘ cut A)` of a vector field `U`. -/
noncomputable def tlift (cut : (E →L[ℝ] E) → (E →L[ℝ] E)) (U : E → E)
    (p : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) :=
  (U p.1, (fderiv ℝ U p.1).comp (cut p.2))

theorem contDiff_tlift {cut : (E →L[ℝ] E) → (E →L[ℝ] E)} {U : E → E} {m : ℕ}
    (hcut : ContDiff ℝ m cut) (hU : ContDiff ℝ (m + 1) U) : ContDiff ℝ m (tlift cut U) :=
  ((hU.of_le (by exact_mod_cast (by omega : m ≤ m + 1))).comp contDiff_fst).prodMk
    (((hU.fderiv_right le_rfl).comp contDiff_fst).clm_comp (hcut.comp contDiff_snd))

theorem tlift_sub {cut : (E →L[ℝ] E) → (E →L[ℝ] E)} {U U' : E → E}
    (hU : Differentiable ℝ U) (hU' : Differentiable ℝ U') (p : E × (E →L[ℝ] E)) :
    tlift cut U p - tlift cut U' p = tlift cut (fun y => U y - U' y) p := by
  simp only [tlift, fderiv_fun_sub (hU p.1) (hU' p.1), ContinuousLinearMap.sub_comp]
  rfl

/-- **Derivative bounds of the tangent lift, linear in the bounds of `U`.** If `‖D^i U‖ ≤ β`
for `a ≤ i ≤ m + 1` and `‖D^j cut‖ ≤ Kc` for `j ≤ m`, then `‖D^j TU‖ ≤ (1 + 2^j Kc) β` for
`a ≤ j ≤ m`. With `a = 1` this bounds `TV` and `TW`; with `a = 0` it bounds `TV - TW = T(V - W)`. -/
theorem norm_iteratedFDeriv_tlift_le {cut : (E →L[ℝ] E) → (E →L[ℝ] E)} {U : E → E} {m a : ℕ}
    (ha : a ≤ 1) (hcut : ContDiff ℝ m cut) (hU : ContDiff ℝ (m + 1) U) {β Kc : ℝ} (hβ : 0 ≤ β)
    (hUb : ∀ i, a ≤ i → i ≤ m + 1 → ∀ y, ‖iteratedFDeriv ℝ i U y‖ ≤ β)
    (hKc : ∀ j ≤ m, ∀ A, ‖iteratedFDeriv ℝ j cut A‖ ≤ Kc) :
    ∀ j, a ≤ j → j ≤ m → ∀ p, ‖iteratedFDeriv ℝ j (tlift cut U) p‖ ≤ (1 + 2 ^ j * Kc) * β := by
  intro j haj hjm p
  have hUm : ContDiff ℝ m U := hU.of_le (by exact_mod_cast (by omega : m ≤ m + 1))
  have hDU : ContDiff ℝ m (fderiv ℝ U) := hU.fderiv_right le_rfl
  have h1 : ContDiff ℝ m (fun q : E × (E →L[ℝ] E) => U q.1) := hUm.comp contDiff_fst
  have h2 : ContDiff ℝ m (fun q : E × (E →L[ℝ] E) => fderiv ℝ U q.1) := hDU.comp contDiff_fst
  have h3 : ContDiff ℝ m (fun q : E × (E →L[ℝ] E) => cut q.2) := hcut.comp contDiff_snd
  have hbil : ContDiff ℝ m (fun q : E × (E →L[ℝ] E) => compL ℝ E E E (fderiv ℝ U q.1) (cut q.2)) :=
    h2.clm_comp h3
  have hsplit : tlift cut U =
      (fun q => ContinuousLinearMap.inl ℝ E (E →L[ℝ] E) (U q.1)) +
        (fun q => ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)
          (compL ℝ E E E (fderiv ℝ U q.1) (cut q.2))) := by
    funext q; ext <;> simp [tlift]
  have hj : ((j : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast hjm
  have g1 : ContDiff ℝ j (fun q : E × (E →L[ℝ] E) =>
      ContinuousLinearMap.inl ℝ E (E →L[ℝ] E) (U q.1)) :=
    ((ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)).contDiff.comp h1).of_le hj
  have g2 : ContDiff ℝ j (fun q : E × (E →L[ℝ] E) => ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)
      (compL ℝ E E E (fderiv ℝ U q.1) (cut q.2))) :=
    ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)).contDiff.comp hbil).of_le hj
  rw [hsplit, iteratedFDeriv_add_apply g1.contDiffAt g2.contDiffAt]
  have e1 : ‖iteratedFDeriv ℝ j (fun q => ContinuousLinearMap.inl ℝ E (E →L[ℝ] E) (U q.1)) p‖
      ≤ β := by
    have := (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)).norm_iteratedFDeriv_comp_left
      (h1.contDiffAt (x := p)) hj
    refine this.trans ?_
    have hn := ContinuousLinearMap.norm_inl_le_one ℝ E (E →L[ℝ] E)
    refine (mul_le_of_le_one_left (by positivity) hn).trans ?_
    exact (norm_iteratedFDeriv_comp_fst_le hUm hjm p).trans (hUb j haj (by omega) p.1)
  have e2 : ‖iteratedFDeriv ℝ j (fun q => ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)
      (compL ℝ E E E (fderiv ℝ U q.1) (cut q.2))) p‖ ≤ 2 ^ j * Kc * β := by
    have := (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)).norm_iteratedFDeriv_comp_left
      (hbil.contDiffAt (x := p)) hj
    refine this.trans ?_
    have hn := ContinuousLinearMap.norm_inr_le_one ℝ E (E →L[ℝ] E)
    refine (mul_le_of_le_one_left (by positivity) hn).trans ?_
    refine ((compL ℝ E E E).norm_iteratedFDeriv_le_of_bilinear h2 h3 p hj).trans ?_
    refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by positivity)
      (norm_compL_le ℝ E E E)).trans ?_
    have hsum : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q : E × (E →L[ℝ] E) => fderiv ℝ U q.1) p‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun q : E × (E →L[ℝ] E) => cut q.2) p‖ ≤
            (j.choose i : ℝ) * (Kc * β) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hA : ‖iteratedFDeriv ℝ i (fun q : E × (E →L[ℝ] E) => fderiv ℝ U q.1) p‖ ≤ β := by
        refine (norm_iteratedFDeriv_comp_fst_le hDU (hij.trans hjm) p).trans ?_
        rw [norm_iteratedFDeriv_fderiv]
        exact hUb (i + 1) (by omega) (by omega) p.1
      have hB : ‖iteratedFDeriv ℝ (j - i) (fun q : E × (E →L[ℝ] E) => cut q.2) p‖ ≤ Kc :=
        (norm_iteratedFDeriv_comp_snd_le hcut (by omega) p).trans (hKc (j - i) (by omega) p.2)
      have hKc0 : 0 ≤ Kc := (norm_nonneg _).trans (hKc 0 (Nat.zero_le _) p.2)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ β * Kc := mul_le_mul hA hB (ContinuousMultilinearMap.opNorm_nonneg _) hβ
        _ = Kc * β := by ring
    refine (Finset.sum_le_sum hsum).trans_eq ?_
    rw [← Finset.sum_mul]
    have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    rw [this]; ring
  refine ((ContinuousMultilinearMap.opNorm_add_le _ _).trans (add_le_add e1 e2)).trans_eq ?_
  ring

end TangentLift

end MathlibExt.Analysis.Calculus.CompDifference
