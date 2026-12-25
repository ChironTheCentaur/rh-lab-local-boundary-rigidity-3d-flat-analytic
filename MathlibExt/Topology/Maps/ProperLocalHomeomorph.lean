/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proper Local Homeomorphisms onto Simply Connected Spaces Are Homeomorphisms

The topological half of "no conjugate points ⇒ `exp_p` is a diffeomorphism" (AH66E, rung E1),
stated for an arbitrary map so that it applies verbatim to the exponential map of any metric.

## Main results
* `isCoveringMap_of_isProperMap_of_isLocalHomeomorph`: a proper local homeomorphism with
  Hausdorff source is a covering map (fibres are compact and discrete, hence finite).
* `bijective_of_isCoveringMap`: a covering map from a nonempty preconnected space onto a
  simply connected, locally path-connected space is bijective (lift the identity; two lifts of
  the covering map that agree at one point agree everywhere).
* `bijective_of_isProperMap_of_isLocalHomeomorph`: the two combined.
* `bijOn_of_proper_of_isLocalHomeomorphOn`: the set version, `f : X → Y` restricted to
  `D → U` with `U` open and simply connected.
* `bijOn_of_hasStrictFDerivAt_of_proper`: the smooth version used for exponential maps: a map
  of a real normed space with an invertible strict derivative at every point of a nonempty
  preconnected set `D`, carrying `D` into an open simply connected `U`, with compact preimages
  `D ∩ f⁻¹ K` of compact `K ⊆ U`, is a bijection from `D` onto `U`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Topology.ProperLocalHomeomorph

open Set _root_.Topology Function

section General

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-- A proper local homeomorphism with Hausdorff source is a covering map. -/
theorem isCoveringMap_of_isProperMap_of_isLocalHomeomorph [T2Space E] (hp : IsProperMap f)
    (hl : IsLocalHomeomorph f) : IsCoveringMap f := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => ?_)
    (by simpa using hl.isLocalHomeomorphOn)
  refine (hp.isCompact_preimage isCompact_singleton).finite ?_
  exact IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e _ =>
    let ⟨φ, h1, h2⟩ := hl e; ⟨φ, h1, h2.symm⟩

/-- A covering map from a nonempty preconnected space onto a simply connected, locally
path-connected space is bijective. -/
theorem bijective_of_isCoveringMap [PreconnectedSpace E] [Nonempty E] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (cov : IsCoveringMap f) : Bijective f := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) (f e₀) e₀ rfl
  have hfs : ∀ x, f (s x) = x := fun x => congrFun hs x
  have hsf : (s ∘ f) = id :=
    cov.eq_of_comp_eq (s.continuous.comp cov.continuous) continuous_id
      (by funext e; simp [hfs]) e₀ (by simp [hs₀])
  refine ⟨fun a b hab => ?_, fun x => ⟨s x, hfs x⟩⟩
  have ha := congrFun hsf a
  have hb := congrFun hsf b
  simp only [comp_apply, id_eq] at ha hb
  rw [← ha, ← hb, hab]

/-- **A proper local homeomorphism onto a simply connected space is bijective** (hence a
homeomorphism). -/
theorem bijective_of_isProperMap_of_isLocalHomeomorph [T2Space E] [PreconnectedSpace E]
    [Nonempty E] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hp : IsProperMap f)
    (hl : IsLocalHomeomorph f) : Bijective f :=
  bijective_of_isCoveringMap (isCoveringMap_of_isProperMap_of_isLocalHomeomorph hp hl)

end General

section Sets

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
  [LocallyPathConnectedSpace X] {f : E → X} {D : Set E} {U : Set X}

/-- **Set version.** If `f` carries a nonempty preconnected set `D` into an open simply
connected set `U`, is a local homeomorphism at every point of the open set `D`, and the
restriction `D → U` is proper, then `f` is a bijection from `D` onto `U`. -/
theorem bijOn_of_proper_of_isLocalHomeomorphOn (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDne : D.Nonempty) (hU : IsOpen U) (hUs : IsSimplyConnected U) (hmaps : MapsTo f D U)
    (hl : IsLocalHomeomorphOn f D) (hp : IsProperMap hmaps.restrict) : BijOn f D U := by
  have : PreconnectedSpace D := Subtype.preconnectedSpace hDc
  have : Nonempty D := hDne.to_subtype
  have : SimplyConnectedSpace U := hUs.simplyConnectedSpace
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have hcomp : IsLocalHomeomorph ((Subtype.val : U → X) ∘ hmaps.restrict) := by
    have h1 : IsLocalHomeomorphOn (f ∘ (Subtype.val : D → E)) univ :=
      hl.comp (hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
        (fun x _ => x.2)
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr h1
  have hloc : IsLocalHomeomorph hmaps.restrict :=
    hcomp.of_comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph hp.continuous
  have hbij := bijective_of_isProperMap_of_isLocalHomeomorph hp hloc
  refine ⟨hmaps, fun a ha b hb hab => ?_, fun y hy => ?_⟩
  · have := hbij.1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext hab)
    exact congrArg Subtype.val this
  · obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

end Sets

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : V → V}
  {D U : Set V}

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- The restriction `D → U` of a continuous map is proper as soon as the preimages `D ∩ f⁻¹ K`
of compact subsets `K ⊆ U` are compact. -/
theorem isProperMap_restrict_of_isCompact {hmaps : MapsTo f D U} (hc : ContinuousOn f D)
    (hK : ∀ K ⊆ U, IsCompact K → IsCompact (D ∩ f ⁻¹' K)) : IsProperMap hmaps.restrict := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc.mapsToRestrict hmaps, fun {K} hKc => ?_⟩
  have hK' : IsCompact ((Subtype.val : U → V) '' K) := hKc.image continuous_subtype_val
  have hc' := hK _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) hK'
  rw [Subtype.isCompact_iff]
  convert hc' using 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, ⟨_, hx, rfl⟩⟩
  · rintro ⟨hv, y, hy, hyv⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    have hy' : MapsTo.restrict f D U hmaps ⟨v, hv⟩ = y := Subtype.ext hyv.symm
    rw [mem_preimage, hy']
    exact hy

/-- **Global inverse function theorem on sets.** A map of a real normed space with an
invertible strict derivative at every point of a nonempty open preconnected set `D`, carrying
`D` into an open simply connected set `U`, such that `D ∩ f⁻¹ K` is compact for every compact
`K ⊆ U`, is a bijection from `D` onto `U`. -/
theorem bijOn_of_hasStrictFDerivAt_of_proper (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDne : D.Nonempty) (hU : IsOpen U) (hUs : IsSimplyConnected U) (hmaps : MapsTo f D U)
    (hf : ∀ v ∈ D, ∃ f' : V ≃L[ℝ] V, HasStrictFDerivAt f (f' : V →L[ℝ] V) v)
    (hK : ∀ K ⊆ U, IsCompact K → IsCompact (D ∩ f ⁻¹' K)) : BijOn f D U := by
  have hl : IsLocalHomeomorphOn f D := fun v hv =>
    let ⟨_, h⟩ := hf v hv
    ⟨h.toOpenPartialHomeomorph f, h.mem_toOpenPartialHomeomorph_source,
      (h.toOpenPartialHomeomorph_coe).symm⟩
  have hc : ContinuousOn f D := fun v hv =>
    let ⟨_, h⟩ := hf v hv
    h.continuousAt.continuousWithinAt
  exact bijOn_of_proper_of_isLocalHomeomorphOn hD hDc hDne hU hUs hmaps hl
    (isProperMap_restrict_of_isCompact hc hK)

end Smooth

end MathlibExt.Topology.ProperLocalHomeomorph
