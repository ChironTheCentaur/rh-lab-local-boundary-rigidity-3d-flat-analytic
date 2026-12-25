/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

/-!
# The semigeodesic gauge is a diffeomorphism when it is `C¹`-close to the identity (AH104, 2d-4)

A smooth self-map of a real Banach space whose derivative is everywhere within `k < 1` of the
identity is a homeomorphism with smooth inverse: `ψ - id` is `k`-Lipschitz, so `ψ` approximates
the identity on the whole space (Mathlib's `ApproximatesLinearOn.toHomeomorph`), and each `Dψ(x)`
is invertible (Neumann series), so the inverse is as smooth as `ψ` (`Homeomorph.contDiff_symm`).

Applied to the gauge map `ψ = gaugeMap`, this reduces "ψ is a diffeomorphism" to the `C¹` part of
the smallness estimate for `ψ - id`, which is not proved here.

## Main results
* `exists_homeomorph_of_norm_fderiv_sub_id_le`: the general statement.
* `gaugeMap_diffeo`: the gauge map is a homeomorphism of `ℝ³` with `C^∞` inverse, given
  `‖Dψ(x) - id‖ ≤ k < 1` for all `x`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

open Set
open scoped NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A map `C¹`-close to the identity is a diffeomorphism.** If `ψ : E → E` is `C^n` (`n ≥ 1`)
and `‖Dψ(x) - id‖ ≤ k < 1` for every `x`, then `ψ` is a homeomorphism whose inverse is `C^n`. -/
theorem exists_homeomorph_of_norm_fderiv_sub_id_le {ψ : E → E} {n : WithTop ℕ∞}
    (hψ : ContDiff ℝ n ψ) (hn : 1 ≤ n) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1)
    (hD : ∀ x, ‖fderiv ℝ ψ x - ContinuousLinearMap.id ℝ E‖ ≤ k) :
    ∃ Φ : E ≃ₜ E, ⇑Φ = ψ ∧ ContDiff ℝ n (Φ.symm : E → E) := by
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by rintro rfl; exact absurd hn (by simp))
  set kk : ℝ≥0 := ⟨k, hk0⟩
  have happ : ApproximatesLinearOn ψ
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ kk := by
    intro x _ y _
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := ψ)
      (φ := ContinuousLinearMap.id ℝ E) (fun z _ => hdiff z) (fun z _ => hD z)
      (mem_univ y) (mem_univ x)
    have hkk : ((kk : ℝ≥0) : ℝ) = k := rfl
    rw [hkk]; simpa using h
  have hc : Subsingleton E ∨ kk < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        ext; simp
      rw [h1, inv_one, ← NNReal.coe_lt_coe]
      exact hk
  set Φ := happ.toHomeomorph ψ hc
  have hΦ : ⇑Φ = ψ := rfl
  -- each derivative is invertible
  have hunit : ∀ a, ‖ContinuousLinearMap.id ℝ E - fderiv ℝ ψ a‖ < 1 := fun a => by
    rw [norm_sub_rev]; exact (hD a).trans_lt hk
  set u : E → (E →L[ℝ] E)ˣ := fun a => Units.oneSub _ (hunit a)
  have hu : ∀ a, ((u a : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = fderiv ℝ ψ a := fun a => by
    simp only [u, Units.val_oneSub]
    rw [ContinuousLinearMap.one_def, sub_sub_cancel]
  refine ⟨Φ, hΦ, Φ.contDiff_symm (f₀' := fun a => ContinuousLinearEquiv.unitsEquiv ℝ E (u a))
    (fun a => ?_) (by rw [hΦ]; exact hψ)⟩
  have hcoe : ((ContinuousLinearEquiv.unitsEquiv ℝ E (u a) : E ≃L[ℝ] E) : E →L[ℝ] E) =
      fderiv ℝ ψ a := by
    ext v; rw [← hu a]; rfl
  rw [hcoe, hΦ]
  exact (hdiff a).hasFDerivAt

end General

variable {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The gauge map is a diffeomorphism when `C¹`-close to the identity.** If
`‖Dψ(x) - id‖ ≤ k < 1` for every `x`, the semigeodesic gauge map `ψ` is a homeomorphism of `ℝ³`
whose inverse is `C^n` for every `n`. -/
theorem gaugeMap_diffeo {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) (c : ℝ) {k : ℝ}
    (hk0 : 0 ≤ k) (hk : k < 1)
    (hD : ∀ x, ‖fderiv ℝ (gaugeMap hG hR m c) x - ContinuousLinearMap.id ℝ (Ed 3)‖ ≤ k) :
    ∃ Φ : Ed 3 ≃ₜ Ed 3, ⇑Φ = gaugeMap hG hR m c ∧ ∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3) := by
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_gaugeMap hG hR hm c 1) le_rfl hk0 hk hD
  refine ⟨Φ, hΦ, fun n => ?_⟩
  -- the inverse is `C^n` for every `n`: rerun with the same homeomorphism
  obtain ⟨Ψ, hΨ, hsymm⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_gaugeMap hG hR hm c (n + 1)) (by exact_mod_cast Nat.le_add_left 1 n) hk0 hk hD
  have : Ψ = Φ := Homeomorph.ext fun x => by rw [hΨ, hΦ]
  rw [this] at hsymm
  exact hsymm.of_le (by exact_mod_cast Nat.le_succ n)

end MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

end
