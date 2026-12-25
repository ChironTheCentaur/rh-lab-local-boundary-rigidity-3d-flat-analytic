/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyModes3D
public import MathlibExt.Analysis.Scattering.CurvedPestovModeInputs3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDecay3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsDegree3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsRegular3D
public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsSplit3D

/-!
# Wiring of curved 3D 2-tensor tomography (AH84, piece W, CONDITIONAL on the mode hypotheses)

Joins rung 4/4b (the transport solution `u^f` of `X u = −f`, with the geometric hypotheses
discharged by a convex foliation) and rung 5a (`degree_le_one_of_geoX_degree_two`: if `X u` has
fibre degree `≤ 2` then `u` has fibre degree `≤ 1`, from the six named mode hypotheses
`ModeDegree`, `ModeSplitX`, `ModeRegular`, `ModeDecay`, `ModeEstimate`, `ModeInjective`, used
here verbatim from `CurvedTensorTomographyModes3D`).

A symmetric 2-tensor `f_ij` on `Ω` becomes the phase-space datum
`tensorDatum μ φ f (x, v) = φ(E(x, v)) Σ f_ij(x) vⁱ vʲ`, with an energy cut-off `φ` supported in
`[a, b] ⊆ [3/4, 5/4]` (`XRayVanishes` of this datum is the vanishing of the geodesic ray transform
of `f` on the energy band). In cone coordinates `tensorDatum ∘ sphereLift` is
`φ(|ξ|²) e^{-2μ} f_ij ξⁱξʲ`, a quadratic form on each sphere `|ξ|² = r`, so `X u` has degree `≤ 2`.

## Main results
* `fibreDegreeLE_two_tensorDatum`: `X u = −tensorDatum ∘ sphereLift` on `Ω` ⇒ degree `≤ 2`.
* `degree_le_one_of_xray_tensor`: convex foliation + `NonTrappingOn` + `K ≤ 0` + the six mode
  hypotheses + vanishing ray transform ⇒ the transport solution is Pestov-admissible, solves
  `X u = −f`, and has fibre degree `≤ 1` over `Ω`.
* `degree_le_one_of_xray_tensor_tilt`: the same on the curved `K ≤ 0` witness `e^{2εx₀}δ`,
  `Ω = ball 0 ρ`, where every geometric hypothesis is proved; only the mode hypotheses remain.
* `degree_le_one_of_xray_tensor_fibreProj`, `degree_le_one_of_xray_tensor_tilt_fibreProj`: with
  `proj = fibreProj` and five of the six mode hypotheses discharged by the rung 5 pieces
  (`modeDegree_fibreProj`, `modeSplitX_fibreProj`, `modeRegular_fibreProj`, `modeDecay_fibreProj`,
  `modeEstimate_fibreProj`); only `ModeInjective μ fibreProj Ω` (piece E2) remains.

## NOT DONE
* `ModeInjective μ fibreProj Ω` (piece E2) is a hypothesis.
* Rung 6 (degree `≤ 1` ⇒ `f = dˢw` with `w = 0` on `∂Ω`) is not attacked.
* Built on the rung 5 statements of #1103 @ ff4ad6293e (`PestovAdmissible` asks `C³` and an
  annulus support in `ξ`; `wNormSq` carries the cone weight `|ξ|²`), so `f` and `φ` are `C³`.
  `Convex ℝ Ω` is not a hypothesis here: it enters when `ModeEstimate` is instantiated through
  `modeEstimate_of_inputs` (for the ball, `convex_ball`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D

open Real Metric Set Filter Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (geoX sphereLift curvForm nsq
  FibreDegreeLE PestovAdmissible ModeDegree ModeSplitX ModeRegular ModeDecay ModeEstimate
  ModeInjective degree_le_one_of_geoX_degree_two fibreProj modeDegree_fibreProj
  modeSplitX_fibreProj modeRegular_fibreProj modeDecay_fibreProj modeEstimate_fibreProj)
open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D (band NonTrappingOn XRayVanishes
  transportSolution)
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D

noncomputable section

local notation "P3" => ConformalGeodesicFlow3D.Phase 3
local notation "E3" => ConformalGeodesicFlow3D.Ed 3

/-- The phase-space datum of a 2-tensor: `φ(E(x, v)) Σ f_ij(x) vⁱ vʲ`. -/
def tensorDatum (μ : E3 → ℝ) (φ : ℝ → ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (p : P3) : ℝ :=
  φ (conformalEnergy μ p) * ∑ i, ∑ j, f i j p.1 * p.2 i * p.2 j

lemma contDiff_tensorDatum {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ n φ) {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ n (f i j)) :
    ContDiff ℝ n (tensorDatum μ φ f) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ n fun p : P3 => p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  exact (hφ.comp (contDiff_conformalEnergy (hμ.of_le (by simp)))).mul
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (((hf i j).comp contDiff_fst).mul (hc i)).mul (hc j))

lemma tensorDatum_sphereLift (μ : E3 → ℝ) (φ : ℝ → ℝ) (f : Fin 3 → Fin 3 → E3 → ℝ) (q : P3) :
    tensorDatum μ φ f (sphereLift μ q) =
      φ (‖q.2‖ ^ 2) * ∑ i, ∑ j, (Real.exp (-μ q.1) ^ 2 * f i j q.1) * q.2 i * q.2 j := by
  simp only [tensorDatum, CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sphereLift, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **`X u` has fibre degree `≤ 2`** when it is minus a tensor datum. -/
theorem fibreDegreeLE_two_tensorDatum {μ : E3 → ℝ} {φ : ℝ → ℝ} {f : Fin 3 → Fin 3 → E3 → ℝ}
    {Ω : Set E3} {u : P3 → ℝ}
    (hX : ∀ q : P3, q.1 ∈ Ω → geoX μ u q = -tensorDatum μ φ f (sphereLift μ q)) :
    FibreDegreeLE 2 (geoX μ u) Ω := by
  intro x hx r
  refine ⟨∑ i, ∑ j, MvPolynomial.C (-(φ r * (Real.exp (-μ x) ^ 2 * f i j x))) *
    MvPolynomial.X i * MvPolynomial.X j, ?_, fun ξ hξ => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    set c : ℝ := -(φ r * (Real.exp (-μ x) ^ 2 * f i j x))
    have h1 := (MvPolynomial.totalDegree_X (R := ℝ) i).le
    have h2 := (MvPolynomial.totalDegree_X (R := ℝ) j).le
    calc (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j :
          MvPolynomial (Fin 3) ℝ).totalDegree
        ≤ (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).totalDegree +
            (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).totalDegree) +
            (MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).totalDegree := by
          gcongr; exact MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 := by rw [MvPolynomial.totalDegree_C]; omega
  · have hr : ‖ξ‖ ^ 2 = r := by
      rw [← hξ, EuclideanSpace.real_norm_sq_eq]; rfl
    rw [hX (x, ξ) hx, tensorDatum_sphereLift, hr]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The transport solution is `Cⁿ` for `Cⁿ` data. -/
lemma contDiff_transportSolution {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) (T : ℝ) (n : ℕ) {F : P3 → ℝ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (transportSolution hμ hR T F) :=
  (((spaceBump hR).contDiff (n := n)).comp contDiff_fst).mul
    ((CurvedPestovFlowSolution3D.contDiff_flowIntegral hμ hR n T hF).comp
      (CurvedPestovFlowSolution3D.contDiff_sphereLift (hμ.of_le (by exact_mod_cast le_top))))

/-- The transport solution vanishes near `ξ = 0` (the energy band is away from `0`). -/
lemma transportSolution_eq_zero_of_norm_lt {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ}
    (hR : 0 < R) (T : ℝ) {F : P3 → ℝ} {a b : ℝ} (ha : 3 / 4 ≤ a)
    (hfE : ∀ p, F p ≠ 0 → conformalEnergy μ p ∈ Icc a b) (x ξ : E3) (hξ : ‖ξ‖ < 1 / 2) :
    transportSolution hμ hR T F (x, ξ) = 0 := by
  have hE : conformalEnergy μ (sphereLift μ (x, ξ)) ∉ Icc a b := by
    rw [CurvedPestovFlowSolution3D.conformalEnergy_sphereLift]
    intro h; nlinarith [h.1, norm_nonneg ξ]
  simp [transportSolution, CurvedPestovFlowSolution3D.flowIntegral_eq_zero_of_energy hμ hR T hfE hE]

/-- **Piece W, conditional on the mode hypotheses.** For `g = e^{2μ}δ` with `K ≤ 0`, a convex
foliation `Ω = {h < 0}`, `Ω ⊆ closedBall 0 R`, non-trapping by time `T`, a `C³` tensor `f`
supported in `Ω`, an energy cut-off `φ` on `[a, b] ⊆ [3/4, 5/4]`, vanishing ray transform of the
datum, and the six named mode hypotheses for some `proj`: the transport solution `u` is
Pestov-admissible, solves `X u = −f`, and has fibre degree `≤ 1` over `Ω`. -/
theorem degree_le_one_of_xray_tensor {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {R : ℝ} (hR : 0 < R) {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ} (hT : 0 ≤ T)
    (hNT : NonTrappingOn hμ hR Ω T)
    (proj : ℕ → (P3 → ℝ) → P3 → ℝ) (hDeg : ModeDegree proj Ω) (hSplit : ModeSplitX μ proj Ω)
    (hReg : ModeRegular μ proj Ω) (hDecay : ModeDecay μ proj Ω) (hEst : ModeEstimate μ proj Ω)
    (hInj : ModeInjective μ proj Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : XRayVanishes hμ hR Ω T (tensorDatum μ φ f)) :
    let u := transportSolution hμ hR T (tensorDatum μ φ f)
    PestovAdmissible Ω u ∧
      (∀ q : P3, q.1 ∈ Ω → geoX μ u q = -tensorDatum μ φ f (sphereLift μ q)) ∧
      FibreDegreeLE 1 u Ω := by
  intro u
  have hfE : ∀ p, tensorDatum μ φ f p ≠ 0 → conformalEnergy μ p ∈ Icc a b := fun p hp =>
    hφE _ (left_ne_zero_of_mul hp)
  have hfΩ' : ∀ p, tensorDatum μ φ f p ≠ 0 → p.1 ∈ Ω := fun p hp => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hp)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact hfΩ i j p.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hj))
  have hF3 : ContDiff ℝ 3 (tensorDatum μ φ f) := contDiff_tensorDatum hμ hφ hf
  obtain ⟨-, hc, hb0, hX⟩ := exists_transport_solution_of_convexFoliation hμ hR hh hfol hΩ hΩR
    hT hNT (hF3.of_le (by norm_num)) hI ha hb hfE hfΩ'
  have hu : ContDiff ℝ 3 u := contDiff_transportSolution hμ hR T 3 hF3
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_lt hh.continuous continuous_const
  have hann : ∃ a > 0, ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0 :=
    ⟨1 / 2, by norm_num, transportSolution_eq_zero_of_norm_lt hμ hR T ha hfE⟩
  refine ⟨⟨hu, hc, hb0, hann⟩, hX, ?_⟩
  exact degree_le_one_of_geoX_degree_two (hμ.of_le (by simp)) hK hΩo proj hDeg hSplit hReg
    hDecay hEst hInj hu hc hb0 hann (fibreDegreeLE_two_tensorDatum hX)

/-- **Piece W on the curved `K ≤ 0` witness** `e^{2εx₀}δ` (`0 ≤ ε`, `ε (R + 1) ≤ 1/6`),
`Ω = ball 0 ρ ⊆ closedBall 0 R`, `T = 20ρ`: every geometric hypothesis is proved, and only the
six mode hypotheses remain. -/
theorem degree_le_one_of_xray_tensor_tilt {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (proj : ℕ → (P3 → ℝ) → P3 → ℝ) (hDeg : ModeDegree proj (ball 0 ρ))
    (hSplit : ModeSplitX (tilt ε) proj (ball 0 ρ)) (hReg : ModeRegular (tilt ε) proj (ball 0 ρ))
    (hDecay : ModeDecay (tilt ε) proj (ball 0 ρ)) (hEst : ModeEstimate (tilt ε) proj (ball 0 ρ))
    (hInj : ModeInjective (tilt ε) proj (ball 0 ρ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hI : XRayVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) (20 * ρ) (tensorDatum (tilt ε) φ f)) :
    let u := transportSolution (contDiff_tilt ε) hR (20 * ρ) (tensorDatum (tilt ε) φ f)
    PestovAdmissible (ball 0 ρ) u ∧
      (∀ q : P3, q.1 ∈ ball (0 : E3) ρ →
        geoX (tilt ε) u q = -tensorDatum (tilt ε) φ f (sphereLift (tilt ε) q)) ∧
      FibreDegreeLE 1 u (ball 0 ρ) :=
  degree_le_one_of_xray_tensor (contDiff_tilt ε) (curvForm_tilt_nonpos ε) hR
    (contDiff_ballDefining ρ) (convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)) (by positivity)
    (nonTrappingOn_tilt hR hε hεR hρ hρR) proj hDeg hSplit hReg hDecay hEst hInj hφ ha hb hφE
    hf hfΩ hI

/-- **Piece W with `proj = fibreProj`**: five mode hypotheses discharged, only `ModeInjective`
(piece E2) remains; `Ω` convex (used by `modeEstimate_fibreProj`). -/
theorem degree_le_one_of_xray_tensor_fibreProj {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (hK : ∀ x ξ (Y : Fin 3 → ℝ), ∑ i, ξ i * Y i = 0 → curvForm μ x ξ Y ≤ 0)
    {R : ℝ} (hR : 0 < R) {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (hfol : ConvexFoliation μ hR h)
    {Ω : Set E3} (hΩ : Ω = {x | h x < 0}) (hΩc : Convex ℝ Ω) (hΩR : Ω ⊆ closedBall 0 R) {T : ℝ}
    (hT : 0 ≤ T) (hNT : NonTrappingOn hμ hR Ω T) (hInj : ModeInjective μ fibreProj Ω)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ Ω)
    (hI : XRayVanishes hμ hR Ω T (tensorDatum μ φ f)) :
    let u := transportSolution hμ hR T (tensorDatum μ φ f)
    PestovAdmissible Ω u ∧
      (∀ q : P3, q.1 ∈ Ω → geoX μ u q = -tensorDatum μ φ f (sphereLift μ q)) ∧
      FibreDegreeLE 1 u Ω := by
  have hμ3 : ContDiff ℝ 3 μ := hμ.of_le (by simp)
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by simp)
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_lt hh.continuous continuous_const
  exact degree_le_one_of_xray_tensor hμ hK hR hh hfol hΩ hΩR hT hNT fibreProj
    (modeDegree_fibreProj Ω) (modeSplitX_fibreProj hμ2 Ω) (modeRegular_fibreProj hμ2 Ω)
    (modeDecay_fibreProj hμ2 Ω) (modeEstimate_fibreProj hμ3 hΩo hΩc) hInj hφ ha hb hφE hf hfΩ hI

/-- **Piece W on the curved `K ≤ 0` witness with `proj = fibreProj`**: `e^{2εx₀}δ`,
`Ω = ball 0 ρ`; every geometric hypothesis and five mode hypotheses are proved, and only
`ModeInjective (tilt ε) fibreProj (ball 0 ρ)` (piece E2) remains. -/
theorem degree_le_one_of_xray_tensor_tilt_fibreProj {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε)
    (hεR : ε * (R + 1) ≤ 1 / 6) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hInj : ModeInjective (tilt ε) fibreProj (ball 0 ρ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : b ≤ 5 / 4)
    (hφE : ∀ t, φ t ≠ 0 → t ∈ Icc a b)
    {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 3 (f i j))
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hI : XRayVanishes (contDiff_tilt ε) hR (ball (0 : E3) ρ) (20 * ρ) (tensorDatum (tilt ε) φ f)) :
    let u := transportSolution (contDiff_tilt ε) hR (20 * ρ) (tensorDatum (tilt ε) φ f)
    PestovAdmissible (ball 0 ρ) u ∧
      (∀ q : P3, q.1 ∈ ball (0 : E3) ρ →
        geoX (tilt ε) u q = -tensorDatum (tilt ε) φ f (sphereLift (tilt ε) q)) ∧
      FibreDegreeLE 1 u (ball 0 ρ) :=
  degree_le_one_of_xray_tensor_fibreProj (contDiff_tilt ε) (curvForm_tilt_nonpos ε) hR
    (contDiff_ballDefining ρ) (convexFoliation_tilt hR hε hεR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by positivity) (nonTrappingOn_tilt hR hε hεR hρ hρR) hInj hφ ha hb hφE hf hfΩ hI

end

end MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D
