/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

/-!
# Nonpositive Curvature Gives No Conjugate Points (Conformal Metrics)

For the conformal metric `e^{2μ} I` on `ℝᵈ`, let `J` be a Jacobi field along a unit-speed
geodesic `(X, V)` with `J(0) = 0`. Then `f = e^{2μ(X)} ‖J‖²` satisfies
`f'' = 2 e^{2μ} (‖D_t J‖² + curvForm μ X J V)`, where `curvForm` is the curvature form
written out in coordinates (`hasDerivAt_jacobiNormDeriv`). When `curvForm ≥ 0` (curvature
`K ≤ 0`) along the geodesic, `f` is convex, so `f(0) = f(N) = 0` forces `J ≡ 0` and hence
`J'(0) = 0` (`jacobi_deriv_zero_of_convex`). Combined with the polar split of `D exp` and the
Gauss lemma this gives:

* `noConjugatePointsOn_of_curvForm_nonneg`: `curvForm ≥ 0` on `U ⊆ ball 0 R` gives
  `NoConjugatePointsOn hμ hR U`;
* `curvForm_nonneg_of_hessPart_nonneg`: the gradient part of `curvForm` is always `≥ 0`
  (`gradPart_nonneg`), so a nonnegative Hessian part suffices;
* `curvForm_nonneg_of_hessian_zero`: affine `μ` (e.g. the tilt, hyperbolic space);
* `bowl_curvForm_nonneg`, `bowl_noConjugatePointsOn_of_subset`: the bowl `μ = ε ‖x‖²` has no
  conjugate points for **every** `ε ≥ 0` on every `U ⊆ ball 0 R` (no smallness, unlike
  `bowl_noConjugatePointsOn_ball`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

open Real Metric Set Filter _root_.Topology Function
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open scoped RealInnerProductSpace

/-- The real identity behind `‖J‖²_g'' = 2 e^{2μ} (‖D_t J‖² + curvForm)`. -/
lemma jacobi_atom_identity (e gv gj gw gg jj jv jw vv vw ww Hjj Hjv Hvv : ℝ) :
    e * (2 * gv * (2 * gv * jj + 2 * jw) +
      (2 * (Hvv + (-2 * gv * gv + vv * gg)) * jj + 2 * gv * (2 * jw) +
        2 * (ww + (-2 * (Hjv + gw) * jv - 2 * gv * jw + 2 * vw * gj + vv * Hjj)))) =
      2 * e * ((ww + gv ^ 2 * jj + gj ^ 2 * vv + jv ^ 2 * gg + 2 * gv * jw + 2 * gj * vw -
        2 * jv * gw - 2 * gv * gj * jv) +
        ((Hjj - gj ^ 2 + gg * jj / 2) * vv + (Hvv - gv ^ 2 + gg * vv / 2) * jj -
          2 * (Hjv - gj * gv + gg * jv / 2) * jv)) := by
  ring

section SprayDeriv

variable {d : ℕ} {μ : Ed d → ℝ}

/-- `⟪D∇μ(x) a, w⟫ = D²μ(x) a w`. -/
lemma inner_fderiv_gradient (hμ : ContDiff ℝ 2 μ) (x a w : Ed d) :
    ⟪fderiv ℝ (gradient μ) x a, w⟫ = fderiv ℝ (fderiv ℝ μ) x a w := by
  have hF : DifferentiableAt ℝ (fderiv ℝ μ) x :=
    ((hμ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
  have hG : DifferentiableAt ℝ (gradient μ) x :=
    ((contDiff_gradient (n := 1) (by rw [one_add_one_eq_two]; exact hμ)).differentiable (by simp)) x
  have h1 : HasFDerivAt (fun y => ⟪gradient μ y, w⟫)
      ((fderivInnerCLM ℝ (gradient μ x, w)).comp ((fderiv ℝ (gradient μ) x).prod 0)) x :=
    hG.hasFDerivAt.inner ℝ (hasFDerivAt_const w x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ μ y w)
      ((fderiv ℝ (fderiv ℝ μ) x).flip w) x := by
    have := hF.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simpa using this
  have heq : (fun y => ⟪gradient μ y, w⟫) = fun y => fderiv ℝ μ y w := by
    funext y; exact inner_gradient μ y w
  rw [heq] at h1
  have := congrArg (fun A : Ed d →L[ℝ] ℝ => A a) (h1.unique h2)
  simpa [fderivInnerCLM_apply] using this

/-- **The derivative of the conformal spray**, applied to `h = (a, b)`. -/
lemma fderiv_conformalSpray_apply (hμ : ContDiff ℝ 2 μ) (q h : Phase d) :
    fderiv ℝ (conformalSpray μ) q h =
      (h.2, (-2 * (fderiv ℝ (fderiv ℝ μ) q.1 h.1 q.2 + fderiv ℝ μ q.1 h.2)) • q.2 +
        (-2 * fderiv ℝ μ q.1 q.2) • h.2 +
        ((2 * ⟪q.2, h.2⟫) • gradient μ q.1 + ‖q.2‖ ^ 2 • fderiv ℝ (gradient μ) q.1 h.1)) := by
  have hS : ContDiff ℝ 1 (conformalSpray μ) :=
    contDiff_conformalSpray (by rw [one_add_one_eq_two]; exact hμ)
  have hline : HasDerivAt (fun s : ℝ => q + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q
  have h1 := ((hS.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)
  have hx : HasDerivAt (fun s : ℝ => q.1 + s • h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.1).const_add q.1
  have hv : HasDerivAt (fun s : ℝ => q.2 + s • h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h.2).const_add q.2
  have hF : Differentiable ℝ (fderiv ℝ μ) :=
    (hμ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hG : Differentiable ℝ (gradient μ) :=
    (contDiff_gradient (n := 1) (by rw [one_add_one_eq_two]; exact hμ)).differentiable (by simp)
  have hFs : HasDerivAt (fun s : ℝ => fderiv ℝ μ (q.1 + s • h.1))
      (fderiv ℝ (fderiv ℝ μ) q.1 h.1) 0 :=
    (hF _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hx (by simp)
  have hGs : HasDerivAt (fun s : ℝ => gradient μ (q.1 + s • h.1))
      (fderiv ℝ (gradient μ) q.1 h.1) 0 :=
    (hG _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hx (by simp)
  have hFv := hFs.clm_apply hv
  have hn := hv.norm_sq
  have h2 : HasDerivAt (fun s : ℝ => conformalSpray μ (q + s • h))
      (h.2, (-2 * (fderiv ℝ (fderiv ℝ μ) q.1 h.1 q.2 + fderiv ℝ μ q.1 h.2)) • q.2 +
        (-2 * fderiv ℝ μ q.1 q.2) • h.2 +
        ((2 * ⟪q.2, h.2⟫) • gradient μ q.1 + ‖q.2‖ ^ 2 • fderiv ℝ (gradient μ) q.1 h.1)) 0 := by
    have hfun : (fun s : ℝ => conformalSpray μ (q + s • h)) = fun s : ℝ =>
        (q.2 + s • h.2, (-2 * fderiv ℝ μ (q.1 + s • h.1) (q.2 + s • h.2)) • (q.2 + s • h.2) +
          ‖q.2 + s • h.2‖ ^ 2 • gradient μ (q.1 + s • h.1)) := by
      funext s; rfl
    rw [hfun]
    refine hv.prodMk ?_
    have hA := (hFv.const_mul (-2)).smul hv
    have hB := hn.smul hGs
    convert hA.add hB using 1
    simp only [zero_smul, add_zero]
    abel
  exact h1.unique h2

end SprayDeriv

section Convexity

variable {d : ℕ} {μ : Ed d → ℝ}

/-- **The curvature form of `e^{2μ} I`.** With `h(A, B) = D²μ(x) A B - Dμ(x) A · Dμ(x) B
+ ½ ‖∇μ(x)‖² ⟨A, B⟩`, `curvForm μ x X Y = h(X,X) ‖Y‖² + h(Y,Y) ‖X‖² - 2 h(X,Y) ⟨X,Y⟩`. The
Riemann tensor of `g = e^{2μ} I` is `Rm(X, Y, Y, X) = -e^{2μ(x)} curvForm μ x X Y`, so
`curvForm ≥ 0` for all `X, Y` is **nonpositive sectional curvature** at `x`. -/
noncomputable def curvForm (μ : Ed d → ℝ) (x X Y : Ed d) : ℝ :=
  (fderiv ℝ (fderiv ℝ μ) x X X - fderiv ℝ μ x X ^ 2 + ‖gradient μ x‖ ^ 2 * ‖X‖ ^ 2 / 2) *
      ‖Y‖ ^ 2 +
    (fderiv ℝ (fderiv ℝ μ) x Y Y - fderiv ℝ μ x Y ^ 2 + ‖gradient μ x‖ ^ 2 * ‖Y‖ ^ 2 / 2) *
      ‖X‖ ^ 2 -
    2 * (fderiv ℝ (fderiv ℝ μ) x X Y - fderiv ℝ μ x X * fderiv ℝ μ x Y +
      ‖gradient μ x‖ ^ 2 * ⟪X, Y⟫ / 2) * ⟪X, Y⟫

/-- The first derivative of `‖J‖²_g = e^{2μ(x)} ‖J‖²`. -/
noncomputable def jacobiNormDeriv (μ : Ed d → ℝ) (x v j w : Ed d) : ℝ :=
  Real.exp (2 * μ x) * (2 * fderiv ℝ μ x v * ‖j‖ ^ 2 + 2 * ⟪j, w⟫)

lemma hasDerivAt_jacobiNorm (hμ : ContDiff ℝ 2 μ) {X V J W : ℝ → Ed d} {t : ℝ}
    (hX : HasDerivAt X (V t) t) (hJ : HasDerivAt J (W t) t) :
    HasDerivAt (fun s => Real.exp (2 * μ (X s)) * ‖J s‖ ^ 2)
      (jacobiNormDeriv μ (X t) (V t) (J t) (W t)) t := by
  have hμd : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have h1 : HasDerivAt (fun s => μ (X s)) (fderiv ℝ μ (X t) (V t)) t :=
    (hμd _).hasFDerivAt.comp_hasDerivAt t hX
  have h2 := ((h1.const_mul 2).exp).mul hJ.norm_sq
  convert h2 using 1
  unfold jacobiNormDeriv
  ring

/-- **The second derivative of `‖J‖²_g` along a geodesic:**
`(‖J‖²_g)'' = 2 e^{2μ} (‖D_t J‖² + curvForm μ x J ẋ)` for a Jacobi field `J`. -/
lemma hasDerivAt_jacobiNormDeriv (hμ : ContDiff ℝ 3 μ) {X V J W : ℝ → Ed d} {t : ℝ}
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V (conformalSpray μ (X t, V t)).2 t) (hJ : HasDerivAt J (W t) t)
    (hW : HasDerivAt W (fderiv ℝ (conformalSpray μ) (X t, V t) (J t, W t)).2 t) :
    HasDerivAt (fun s => jacobiNormDeriv μ (X s) (V s) (J s) (W s))
      (2 * Real.exp (2 * μ (X t)) *
        (‖W t + fderiv ℝ μ (X t) (V t) • J t + fderiv ℝ μ (X t) (J t) • V t -
            ⟪V t, J t⟫ • gradient μ (X t)‖ ^ 2 +
          curvForm μ (X t) (J t) (V t))) t := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  have hμd : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hF : Differentiable ℝ (fderiv ℝ μ) :=
    (hμ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s => μ (X s)) (fderiv ℝ μ (X t) (V t)) t :=
    (hμd _).hasFDerivAt.comp_hasDerivAt t hX
  have hE := (h1.const_mul 2).exp
  have hFX : HasDerivAt (fun s => fderiv ℝ μ (X s)) (fderiv ℝ (fderiv ℝ μ) (X t) (V t)) t :=
    (hF _).hasFDerivAt.comp_hasDerivAt t hX
  have hgv := hFX.clm_apply hV
  have hjw := hJ.inner ℝ hW
  have hP := ((hgv.const_mul 2).mul hJ.norm_sq).add (hjw.const_mul 2)
  have h2 := hE.mul hP
  unfold jacobiNormDeriv
  convert h2 using 1
  -- the algebra: expand everything into real atoms
  rw [fderiv_conformalSpray_apply hμ2]
  simp only [conformalSpray, curvForm]
  set x := X t; set v := V t; set j := J t; set w := W t
  set g := fderiv ℝ μ x
  set H := fderiv ℝ (fderiv ℝ μ) x
  set G := gradient μ x
  have hGi : ∀ y, ⟪G, y⟫ = g y := fun y => inner_gradient μ x y
  have hGi' : ∀ y, ⟪y, G⟫ = g y := fun y => by rw [real_inner_comm]; exact hGi y
  have hDG : ⟪j, fderiv ℝ (gradient μ) x j⟫ = H j j := by
    rw [real_inner_comm]; exact inner_fderiv_gradient hμ2 x j j
  simp only [Pi.add_apply, Pi.mul_apply, map_add, map_sub, map_smul, smul_eq_mul,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial, hGi, hGi', hDG]
  rw [real_inner_comm v j, real_inner_comm w j, real_inner_comm w v]
  ring

end Convexity

section Convex

variable {d : ℕ}

/-- **Convexity forces a nonzero initial velocity to keep the Jacobi field nonzero.** If
`f ≥ 0` has `f'' ≥ 0` on `[0, N]`, `f 0 = f N = 0`, and `f s = 0` forces `J s = 0`, then
`J' (0) = 0`. -/
lemma jacobi_deriv_zero_of_convex {f f₁ f₂ : ℝ → ℝ} {J W : ℝ → Ed d} {N : ℝ} (hN : 0 < N)
    (hf : ∀ s ∈ Icc 0 N, HasDerivAt f (f₁ s) s) (hf₁ : ∀ s ∈ Icc 0 N, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc 0 N, 0 ≤ f₂ s) (hnn : ∀ s, 0 ≤ f s) (hf0 : f 0 = 0) (hfN : f N = 0)
    (hzero : ∀ s, f s = 0 → J s = 0) (hJ : HasDerivAt J (W 0) 0) : W 0 = 0 := by
  have hint : interior (Icc (0 : ℝ) N) = Ioo 0 N := interior_Icc
  have hconv : ConvexOn ℝ (Icc 0 N) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 N)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt) (f' := f₁) (f'' := f₂)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · rw [hint] at hs; exact (hf s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    · rw [hint] at hs; exact (hf₁ s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    · rw [hint] at hs; exact hf₂ s (Ioo_subset_Icc_self hs)
  have hz : ∀ s ∈ Icc 0 N, f s = 0 := by
    intro s hs
    have h0 : (0 : ℝ) ∈ Icc 0 N := ⟨le_rfl, hN.le⟩
    have hN' : N ∈ Icc 0 N := ⟨hN.le, le_rfl⟩
    have ha : 0 ≤ 1 - s / N := by rw [sub_nonneg, div_le_one hN]; exact hs.2
    have hb : 0 ≤ s / N := div_nonneg hs.1 hN.le
    have h := hconv.2 h0 hN' ha hb (by ring)
    have hs' : (1 - s / N) • (0 : ℝ) + (s / N) • N = s := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
    rw [hs', hf0, hfN] at h
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    exact le_antisymm h (hnn s)
  have hJ0 : HasDerivWithinAt J 0 (Icc 0 N) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 N) (0 : Ed d)).congr
      (fun s hs => hzero s (hz s hs)) (hzero 0 hf0)
  exact (uniqueDiffOn_Icc hN 0 ⟨le_rfl, hN.le⟩).eq_deriv _ hJ.hasDerivWithinAt hJ0

end Convex

section Assembly

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- **No conjugate points from nonpositive curvature, pointwise:** if `U ⊆ ball 0 R` and
`curvForm μ x X Y ≥ 0` for `x ∈ U`, then `D exp_p(v)` is injective on the polar domain. -/
theorem fderiv_expPolar_injective_of_curvForm {U : Set (Ed d)} (hUR : U ⊆ ball 0 R)
    (hK : ∀ x ∈ U, ∀ X Y : Ed d, 0 ≤ curvForm μ x X Y) {p : Ed d} (hp : p ∈ U) {v : Ed d}
    (hv : v ∈ polarDomain hμ hR p U) :
    Injective (fderiv ℝ (expPolar hμ hR p) v) := by
  have hμ3 : ContDiff ℝ 3 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  have hv0 : v ≠ 0 := hv.1
  set θ := polarDir μ p v with hθdef
  set N := polarRadius μ p v with hNdef
  set q0 : Phase d := (p, θ) with hq0
  have hN : 0 < N := polarRadius_pos hv0
  have hE : conformalEnergy μ q0 = 1 := conformalEnergy_polarDir hv0
  have hEs : ∀ s, conformalEnergy μ (φ s q0) = 1 := fun s => by
    rw [conformalGeodesicFlow_energy, hE]
  have htraj : ∀ s ∈ Icc 0 N, (φ s q0).1 ∈ U := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, conformalGeodesicFlow_zero]; exact hp
    · have hs' : s / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 hs.2⟩
      have := hv.2 _ hs'
      rwa [expPolar_smul_eq hμ hR hs'.1, div_mul_cancel₀ _ hN.ne'] at this
  have hlt : ∀ s ∈ Icc 0 N, ‖(φ s q0).1‖ < R := fun s hs =>
    mem_ball_zero_iff.1 (hUR (htraj s hs))
  have hband : ∀ s ∈ Icc 0 N, fderiv ℝ (cutoffField μ hR) (φ s q0) =
      fderiv ℝ (conformalSpray μ) (φ s q0) := fun s hs =>
    fderiv_cutoffField_eq_spray hμ hR (hlt s hs) (by rw [hEs]; norm_num)
  intro b₁ b₂ hb
  rw [← sub_eq_zero]
  set b := b₁ - b₂
  have hb0 : fderiv ℝ (expPolar hμ hR p) v b = 0 := by
    rw [map_sub, hb, sub_self]
  set c := fderiv ℝ (polarDir μ p) v b
  set n := fderiv ℝ (polarRadius μ p) v b
  -- the radial part vanishes (Gauss lemma)
  have hn : n = 0 := by
    have h := expPolar_fderiv_inner hμ hR hv0 (fun s hs => (hlt s hs).le) b
    rw [hb0, inner_zero_left, mul_zero] at h
    exact h.symm
  -- the Jacobi field with initial data `(0, c)`
  set Y : ℝ → Phase d := fun s => fderiv ℝ (φ s) q0 (0, c) with hYdef
  have hYd : ∀ s ∈ Icc 0 N, HasDerivAt Y
      (fderiv ℝ (conformalSpray μ) (φ s q0) (Y s)) s := fun s hs => by
    rw [← hband s hs]; exact hasDerivAt_jacobi hμ hR q0 (0, c) s
  have hY0 : Y 0 = (0, c) := fderiv_flow_zero_apply hμ hR q0 (0, c)
  have hD : fderiv ℝ (expPolar hμ hR p) v b = (Y N).1 + n • (φ N q0).2 := by
    rw [(hasFDerivAt_expPolar_flowPos hμ hR p hv0).fderiv]
    have hsplit : ((c, n) : Ed d × ℝ) = (c, 0) + n • ((0 : Ed d), (1 : ℝ)) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [hsplit, map_add, map_smul, fderiv_flowPos_space, fderiv_flowPos_time,
      cutoffField_eq_spray hR (hlt N (right_mem_Icc.2 hN.le)).le (hEs N)]
    rfl
  have hJN : (Y N).1 = 0 := by rw [← hb0, hD, hn, zero_smul, add_zero]
  -- convexity of `‖J‖²_g`
  set X : ℝ → Ed d := fun s => (φ s q0).1
  set V : ℝ → Ed d := fun s => (φ s q0).2
  set J : ℝ → Ed d := fun s => (Y s).1
  set W : ℝ → Ed d := fun s => (Y s).2
  have hgeo : ∀ s ∈ Icc 0 N, HasDerivAt X (V s) s ∧
      HasDerivAt V (conformalSpray μ (X s, V s)).2 s := fun s hs => by
    obtain ⟨-, h1, h2, -⟩ := conformalGeodesicFlow_isGeodesic hμ hR hE (hlt s hs).le
    exact ⟨h1, h2⟩
  have hJd : ∀ s ∈ Icc 0 N, HasDerivAt J (W s) s := fun s hs => by
    have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
    convert this using 1
    · rfl
    · rw [fderiv_conformalSpray_apply hμ2]; rfl
  have hWd : ∀ s ∈ Icc 0 N, HasDerivAt W
      (fderiv ℝ (conformalSpray μ) (X s, V s) (J s, W s)).2 s := fun s hs =>
    (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
  have hc : W 0 = 0 := by
    refine jacobi_deriv_zero_of_convex (J := J) hN
      (f := fun s => Real.exp (2 * μ (X s)) * ‖J s‖ ^ 2)
      (f₁ := fun s => jacobiNormDeriv μ (X s) (V s) (J s) (W s))
      (f₂ := fun s => 2 * Real.exp (2 * μ (X s)) *
        (‖W s + fderiv ℝ μ (X s) (V s) • J s + fderiv ℝ μ (X s) (J s) • V s -
            ⟪V s, J s⟫ • gradient μ (X s)‖ ^ 2 + curvForm μ (X s) (J s) (V s)))
      (fun s hs => hasDerivAt_jacobiNorm hμ2 (hgeo s hs).1 (hJd s hs))
      (fun s hs => hasDerivAt_jacobiNormDeriv hμ3 (hgeo s hs).1 (hgeo s hs).2 (hJd s hs)
        (hWd s hs))
      (fun s hs => by
        have := hK _ (htraj s hs) (J s) (V s)
        positivity)
      (fun s => by positivity) (by simp [J, hY0]) (by simp [J, hJN]) (fun s hs => ?_)
      (hJd 0 ⟨le_rfl, hN.le⟩)
    have h := (mul_eq_zero.1 hs).resolve_left (Real.exp_pos _).ne'
    exact norm_eq_zero.1 ((pow_eq_zero_iff (n := 2) (by norm_num)).1 h)
  have hc0 : c = 0 := by simpa [W, hY0] using hc
  rw [← polar_fderiv_identity hv0 b]
  change N • c + n • θ = 0
  rw [hc0, hn, smul_zero, zero_smul, add_zero]

/-- **Nonpositive curvature gives no conjugate points** for `e^{2μ} I` on any `U ⊆ ball 0 R`. -/
theorem noConjugatePointsOn_of_curvForm_nonneg {U : Set (Ed d)} (hUR : U ⊆ ball 0 R)
    (hK : ∀ x ∈ U, ∀ X Y : Ed d, 0 ≤ curvForm μ x X Y) : NoConjugatePointsOn hμ hR U :=
  fun _ hp _ hv => LinearMap.injective_iff_surjective.1
    (by exact fderiv_expPolar_injective_of_curvForm hμ hR hUR hK hp hv)

end Assembly

/-! ## When the curvature form is nonnegative -/

section Corollaries

variable {d : ℕ}

/-- The gradient part of `curvForm` is always nonnegative: with `a = ⟪g, X⟫`, `b = ⟪g, Y⟫`,
`a² ‖Y‖² + b² ‖X‖² - 2ab ⟪X, Y⟫ ≤ ‖g‖² (‖X‖² ‖Y‖² - ⟪X, Y⟫²)`. -/
lemma gradPart_nonneg (g X Y : Ed d) :
    0 ≤ ‖g‖ ^ 2 * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2) -
      (⟪g, X⟫ ^ 2 * ‖Y‖ ^ 2 + ⟪g, Y⟫ ^ 2 * ‖X‖ ^ 2 - 2 * ⟪g, X⟫ * ⟪g, Y⟫ * ⟪X, Y⟫) := by
  set a := ⟪g, X⟫
  set b := ⟪g, Y⟫
  set p := ⟪X, Y⟫
  set x := ‖X‖ ^ 2
  set y := ‖Y‖ ^ 2
  set Q := a ^ 2 * y + b ^ 2 * x - 2 * a * b * p
  set U : Ed d := (b * p - a * y) • X - (b * x - a * p) • Y
  have hXX : ⟪X, X⟫ = x := real_inner_self_eq_norm_sq X
  have hYY : ⟪Y, Y⟫ = y := real_inner_self_eq_norm_sq Y
  have hYX : ⟪Y, X⟫ = p := real_inner_comm X Y
  have hgU : ⟪g, U⟫ = -Q := by
    simp only [U, inner_sub_right, real_inner_smul_right]
    simp only [Q]; ring
  have hUU : ⟪U, U⟫ = (x * y - p ^ 2) * Q := by
    simp only [U, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hXX, hYY, hYX]
    simp only [Q]; ring
  have hQ : 0 ≤ Q := by
    have h := real_inner_self_nonneg (x := b • X - a • Y)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hXX, hYY, hYX] at h
    simp only [Q]; nlinarith [h]
  have hgram : 0 ≤ x * y - p ^ 2 := by
    have h := real_inner_mul_inner_self_le X Y
    rw [hXX, hYY] at h; nlinarith [h]
  have hcs := real_inner_mul_inner_self_le g U
  rw [hgU, hUU, real_inner_self_eq_norm_sq] at hcs
  have hG : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  rcases hQ.lt_or_eq with hQp | hQ0
  · have : Q ≤ ‖g‖ ^ 2 * (x * y - p ^ 2) := by
      by_contra hc
      replace hc := not_le.1 hc
      nlinarith [mul_lt_mul_of_pos_left hc hQp]
    linarith
  · rw [← hQ0]; nlinarith [mul_nonneg hG hgram]

/-- `curvForm` is its Hessian part plus the (nonnegative) gradient part. -/
lemma curvForm_nonneg_of_hessPart_nonneg {μ : Ed d → ℝ} {x : Ed d} {X Y : Ed d}
    (hH : 0 ≤ fderiv ℝ (fderiv ℝ μ) x X X * ‖Y‖ ^ 2 + fderiv ℝ (fderiv ℝ μ) x Y Y * ‖X‖ ^ 2 -
      2 * fderiv ℝ (fderiv ℝ μ) x X Y * ⟪X, Y⟫) : 0 ≤ curvForm μ x X Y := by
  have hg := gradPart_nonneg (gradient μ x) X Y
  rw [inner_gradient, inner_gradient] at hg
  have : curvForm μ x X Y = (fderiv ℝ (fderiv ℝ μ) x X X * ‖Y‖ ^ 2 +
      fderiv ℝ (fderiv ℝ μ) x Y Y * ‖X‖ ^ 2 - 2 * fderiv ℝ (fderiv ℝ μ) x X Y * ⟪X, Y⟫) +
      (‖gradient μ x‖ ^ 2 * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2) -
      (fderiv ℝ μ x X ^ 2 * ‖Y‖ ^ 2 + fderiv ℝ μ x Y ^ 2 * ‖X‖ ^ 2 -
        2 * fderiv ℝ μ x X * fderiv ℝ μ x Y * ⟪X, Y⟫)) := by
    simp only [curvForm]; ring
  rw [this]; linarith

/-- **Zero Hessian** (an affine `μ`, e.g. the tilt `μ = ε x₀`, which is hyperbolic space of
curvature `-ε²`): the curvature form is nonnegative. -/
theorem curvForm_nonneg_of_hessian_zero {μ : Ed d → ℝ} {x : Ed d}
    (hH : fderiv ℝ (fderiv ℝ μ) x = 0) (X Y : Ed d) : 0 ≤ curvForm μ x X Y :=
  curvForm_nonneg_of_hessPart_nonneg (by simp [hH])

lemma fderiv_fderiv_bowlFactor (ε : ℝ) (x X Y : Ed d) :
    fderiv ℝ (fderiv ℝ (bowlFactor (d := d) ε)) x X Y = 2 * ε * ⟪X, Y⟫ := by
  have hf : fderiv ℝ (bowlFactor (d := d) ε) =
      ⇑((2 * ε) • innerSL ℝ (E := Ed d) : Ed d →L[ℝ] Ed d →L[ℝ] ℝ) := by
    funext z; ext v
    simp [fderiv_bowlFactor]
  rw [hf, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

/-- **The bowl** `μ = ε ‖x‖²`, `ε ≥ 0`: the curvature form is nonnegative everywhere. -/
theorem bowl_curvForm_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x X Y : Ed d) :
    0 ≤ curvForm (bowlFactor ε) x X Y := by
  refine curvForm_nonneg_of_hessPart_nonneg ?_
  simp only [fderiv_fderiv_bowlFactor, real_inner_self_eq_norm_sq]
  have h := real_inner_mul_inner_self_le X Y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [mul_nonneg hε (sub_nonneg.2 h)]

/-- **No conjugate points for every bowl**, `ε ≥ 0`, on every `U ⊆ ball 0 R`: no smallness. -/
theorem bowl_noConjugatePointsOn_of_subset {ε R : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    {U : Set (Ed d)} (hUR : U ⊆ ball 0 R) :
    NoConjugatePointsOn (contDiff_bowlFactor ε) hR U :=
  noConjugatePointsOn_of_curvForm_nonneg _ hR hUR fun x _ X Y => bowl_curvForm_nonneg hε x X Y

end Corollaries

end MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D
