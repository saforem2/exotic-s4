import ExoticS4.Paper.Manifold.FourPlatCompactRelativeMeridianWinding
import ExoticS4.Paper.Manifold.FourPlatCrossingCapAccess
import ExoticS4.Paper.Manifold.FourPlatOutsideNativeWords

/-!
# The geometric four-plat presentation in the original cap marking

The geometric bases of the two overlap groups and the two vertex groups
identify the relators used in the four-plat presentation (X, lines 947–958
and 1034–1039).
-/

open Set Metric
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

open private outsideCircleAccess toPathClass_conjPath
  from ExoticS4.Paper.Manifold.FourPlatCrossingCapAccess
open private normalAccess nativeInsideRoundAccess nativeInsideAccess_class insideWhisker_eq
  from ExoticS4.Paper.Manifold.FourPlatCrossingInsideOuterWord

private def vertexWhisker (b : Bool) :
    Path (nativeSideMark b) (overlapIntoSide b (outsideIntoOverlap outsideMark)) :=
  (((outsideCircleAccess b).map (into (roundCover b true)).continuous).map
    (roundIntoSide b).continuous).trans (outsideMarkToCutoffCircle b).symm

private theorem vertexWhisker_class (b : Bool) :
    Path.Homotopic.Quotient.mk (vertexWhisker b) =
      outsideMarkWhisker b (Path.Homotopic.Quotient.mk (outsideCircleAccess b)) :=
  rfl

private theorem arrow_map_id {X : Type*} [TopologicalSpace X] {x y : X} (p : Arrow x y) :
    p.map (ContinuousMap.id X) = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact congrArg Path.Homotopic.Quotient.mk (Path.map_id p)

set_option backward.isDefEq.respectTransparency false in
private theorem mapBasedId_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y z : Y} (f : C(X, Y)) (l : Arrow y (f x)) (k : Arrow z y) :
    (mapBasedLoops (ContinuousMap.id Y) k).comp (mapBasedLoops f l) =
      mapBasedLoops f (k ▷ l) := by
  apply MonoidHom.ext
  intro g
  apply toPathClass_injective z
  simp only [MonoidHom.comp_apply, toPathClass_mapBasedLoops, arrow_map_id, rev_trans,
    Path.Homotopic.Quotient.trans_assoc]

private def vertexConj (b : Bool) :
    Loops (coverSide b) (overlapIntoSide b (outsideIntoOverlap outsideMark)) ≃*
      Loops (coverSide b) (nativeSideMark b) := PathGroup.conjPath (vertexWhisker b)

set_option backward.isDefEq.respectTransparency false in
private theorem vertexConj_eq (b : Bool) :
    (vertexConj b).toMonoidHom = mapBasedLoops (ContinuousMap.id _)
      (outsideMarkWhisker b (Path.Homotopic.Quotient.mk (outsideCircleAccess b))) := by
  apply MonoidHom.ext
  intro g
  apply toPathClass_injective
  let a := outsideMarkWhisker b (Path.Homotopic.Quotient.mk (outsideCircleAccess b))
  change toPathClass (PathGroup.conjPath (vertexWhisker b) g) =
    a ▷ (toPathClass g).map (ContinuousMap.id _) ▷ a.symm
  rw [toPathClass_conjPath, vertexWhisker_class, arrow_map_id]

set_option backward.isDefEq.respectTransparency false in
private theorem vertexConj_outside (b : Bool) :
    (vertexConj b).toMonoidHom.comp
        (mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
          (.refl (overlapIntoSide b (outsideIntoOverlap outsideMark)))) =
      outsideNativeInclusion b := by
  rw [vertexConj_eq, mapBasedId_comp]
  let l := Path.Homotopic.Quotient.mk (outsideCircleAccess b)
  have h := Path.Homotopic.Quotient.trans_refl (outsideMarkWhisker b l)
  rw [h]
  exact (outsideNativeInclusion_eq_of_circleAccess b l).symm

set_option backward.isDefEq.respectTransparency false in
private theorem vertexConj_inside (b : Bool) :
    (vertexConj b).toMonoidHom.comp
        (mapBasedLoops (insideOverlapIntoSide b) (Path.Homotopic.Quotient.mk (normalAccess b))) =
      insideNativeOverlapMap b
        (Path.Homotopic.Quotient.mk (nativeInsideRoundAccess b (outsideCircleAccess b))) := by
  rw [vertexConj_eq, mapBasedId_comp, insideNativeOverlapMap,
    insideWhisker_eq, nativeInsideAccess_class]

private theorem vertexConj_upperOutside (g : crossingChartStar.OverlapGroup () false) :
    vertexConj true (crossingChartStar.left () false g) = outsideNativeInclusion true g :=
  DFunLike.congr_fun (vertexConj_outside true) g

private theorem vertexConj_lowerOutside (g : crossingChartStar.OverlapGroup () false) :
    vertexConj false (crossingChartStar.right () false g) = outsideNativeInclusion false g :=
  DFunLike.congr_fun (vertexConj_outside false) g

private theorem vertexConj_upperInside (g : crossingChartStar.OverlapGroup () true) :
    vertexConj true (crossingChartStar.left () true g) =
      insideNativeOverlapMap true
        (Path.Homotopic.Quotient.mk (nativeInsideRoundAccess true (outsideCircleAccess true))) g :=
  DFunLike.congr_fun (vertexConj_inside true) g

private theorem vertexConj_lowerInside (g : crossingChartStar.OverlapGroup () true) :
    vertexConj false (crossingChartStar.right () true g) =
      insideNativeOverlapMap false
        (Path.Homotopic.Quotient.mk
          (nativeInsideRoundAccess false (outsideCircleAccess false))) g :=
  DFunLike.congr_fun (vertexConj_inside false) g

private def vertexBasis (b : Bool) : Loops (coverSide b) (nativeSideMark b) ≃* FreeGroup (Fin 2) :=
  (exists_nativeSideGroup b).choose

private theorem vertexBasis_letter (b : Bool) (i : Fin 2) :
    vertexBasis b (nativeSideLetter b i) = FreeGroup.of i :=
  (exists_nativeSideGroup b).choose_spec i

private abbrev InsideBasis :=
  FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark ≃* FreeGroup (Fin 2)

private def physicalBases (e : InsideBasis) : CrossingChartBases where
  upper := (vertexConj true).trans (vertexBasis true)
  lower := (vertexConj false).trans (vertexBasis false)
  outside := outsideMarkGeometricGroup
  inside := e

private abbrev Alphabet := Fin 3 ⊕ Bool
private abbrev upperLetter (i : Fin 2) : FreeGroup Alphabet := FreeGroup.of (Sum.inl i.castSucc)
private abbrev lowerLetter (i : Bool) : FreeGroup Alphabet := FreeGroup.of (Sum.inr i)

private def vertexWord (b : Bool) : Loops (coverSide b) (nativeSideMark b) →* FreeGroup Alphabet :=
  (FreeGroup.map (if b then Sum.inl ∘ Fin.castSucc else fun i ↦ Sum.inr (i == 1))).comp
    (vertexBasis b).toMonoidHom

private theorem vertexWord_upper (i : Fin 2) :
    vertexWord true (nativeSideLetter true i) = upperLetter i := by
  simp only [vertexWord, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    vertexBasis_letter, FreeGroup.map.of, ite_true, Function.comp_apply]

private theorem vertexWord_lower (i : Fin 2) :
    vertexWord false (nativeSideLetter false i) = lowerLetter (i == 1) := by
  simp only [vertexWord, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    vertexBasis_letter, FreeGroup.map.of, Bool.false_eq_true, ite_false]

private theorem physicalBases_upperWord (e : InsideBasis) (g : crossingChartStar.CenterGroup) :
    (physicalBases e).upperWord g = vertexWord true (vertexConj true g) := rfl

private theorem physicalBases_lowerWord (e : InsideBasis) (g : crossingChartStar.SideGroup ()) :
    (physicalBases e).lowerWord g = vertexWord false (vertexConj false g) := rfl

open private nativeDiskRelator nativeStrandRelators outsideNativeRelator insideNativeRelator
  nativeTwist nativeMeridian nativeRetained nativeLower
  from ExoticS4.Paper.Manifold.FourPlatCoverPresentation

private def positiveOutsideRelator (i : Fin 3) : FreeGroup Alphabet :=
  ![nativeDiskRelator⁻¹, lowerLetter true * (nativeTwist⁻¹ * (upperLetter 1)⁻¹ * nativeTwist)⁻¹,
    (lowerLetter false)⁻¹ * (upperLetter 1)⁻¹] i

set_option backward.isDefEq.respectTransparency false in
private theorem physicalBases_outsideRelator (e : InsideBasis) (i : Fin 3) :
    (physicalBases e).outsideRelator i = positiveOutsideRelator i := by
  change (physicalBases e).lowerWord
      (crossingChartStar.right () false (outsideMarkedGenerator i)) *
      ((physicalBases e).upperWord
        (crossingChartStar.left () false (outsideMarkedGenerator i)))⁻¹ = _
  rw [physicalBases_lowerWord, physicalBases_upperWord,
    vertexConj_lowerOutside, vertexConj_upperOutside,
    outsideNativeInclusion_lower_words, outsideNativeInclusion_upper_words]
  fin_cases i
  · change vertexWord false (nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹) *
      (vertexWord true (((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
        (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2))⁻¹ = _
    simp only [map_mul, map_inv, map_pow, map_zpow, vertexWord_upper, vertexWord_lower]
    change _ = nativeDiskRelator⁻¹
    simp only [nativeDiskRelator, mul_inv_rev, inv_inv]; rfl
  · let w := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
    change vertexWord false (nativeSideLetter false 1) *
      (vertexWord true (w⁻¹ * w⁻¹ * (nativeSideLetter true 1)⁻¹ * w * w))⁻¹ =
        lowerLetter true * (nativeTwist⁻¹ * (upperLetter 1)⁻¹ * nativeTwist)⁻¹
    dsimp only [w]
    simp only [map_mul, map_inv, vertexWord_upper, vertexWord_lower]
    change lowerLetter true * _ = lowerLetter true * _
    change _ = lowerLetter true *
      ((((upperLetter 0) * (upperLetter 1)⁻¹) ^ 2)⁻¹ * (upperLetter 1)⁻¹ *
        ((upperLetter 0) * (upperLetter 1)⁻¹) ^ 2)⁻¹
    simp only [pow_two]
    group
  · change vertexWord false (nativeSideLetter false 0)⁻¹ *
      (vertexWord true (nativeSideLetter true 1))⁻¹ = _
    rw [map_inv, vertexWord_lower, vertexWord_upper]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem physicalBases_insideRelator (e : InsideBasis)
    (W₀ : InsideMeridianWhisker crossingZeroHeight 0)
    (W₁ : InsideMeridianWhisker crossingZeroHeight 1)
    (hW₀ : ∀ t, (W₀.whisker t).val ∈ ball (-1 : ℂ) 1)
    (hW₁ : ∀ t, (W₁.whisker t).val ∈ ball (-1 : ℂ) 1)
    (h₀ : e (W₀.overlapMeridianClass (by decide) hW₀) = FreeGroup.of 0)
    (h₁ : e (W₁.overlapMeridianClass (by decide) hW₁) = FreeGroup.of 1)
    (i : Fin 2) : (physicalBases e).insideRelator i = insideNativeRelator (i == 1) := by
  obtain ⟨hlo, hup⟩ := insideMarkNativeMeridianWords W₀ W₁ hW₀ hW₁
  have hlo' := hlo (Path.Homotopic.Quotient.mk
    (nativeInsideRoundAccess false (outsideCircleAccess false)))
  have hup' := hup (Path.Homotopic.Quotient.mk
    (nativeInsideRoundAccess true (outsideCircleAccess true)))
  change let g := MulOpposite.op (e.symm (FreeGroup.of i))
    CrossingChartBases.stableWord⁻¹ *
      (physicalBases e).upperWord (crossingChartStar.left () true g) *
      CrossingChartBases.stableWord *
      ((physicalBases e).lowerWord (crossingChartStar.right () true g))⁻¹ = _
  dsimp only
  rw [physicalBases_upperWord, physicalBases_lowerWord, vertexConj_upperInside,
    vertexConj_lowerInside]
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · rw [← h₀, e.symm_apply_apply, hlo'.1, hup'.1, map_inv, vertexWord_lower, vertexWord_upper]
    rfl
  · rw [← h₁, e.symm_apply_apply, hlo'.2, hup'.2]
    simp only [map_mul, map_inv, map_pow, map_zpow, zpow_neg, vertexWord_lower, vertexWord_upper]
    rfl

private def geometricOutsideRelator (i : Fin 3) : FreeGroup Alphabet :=
  ![nativeDiskRelator, outsideNativeRelator true, outsideNativeRelator false] i

private theorem positiveOutsideRelator_eq_one_iff {G : Type*} [Group G]
    (f : FreeGroup Alphabet →* G) (i : Fin 3) :
    f (positiveOutsideRelator i) = 1 ↔ f (geometricOutsideRelator i) = 1 := by
  fin_cases i
  · change f nativeDiskRelator⁻¹ = 1 ↔ f nativeDiskRelator = 1
    rw [map_inv, inv_eq_one]
  · let a := nativeTwist⁻¹ * (upperLetter 1)⁻¹ * nativeTwist
    have ha : a⁻¹ = nativeTwist⁻¹ * upperLetter 1 * nativeTwist := by
      dsimp only [a]
      group
    change f (lowerLetter true * a⁻¹) = 1 ↔ f ((lowerLetter true)⁻¹ *
      (nativeTwist⁻¹ * upperLetter 1 * nativeTwist)⁻¹) = 1
    rw [← ha, inv_inv, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, inv_mul_eq_one]
  · change f ((lowerLetter false)⁻¹ * (upperLetter 1)⁻¹) = 1 ↔
      f (lowerLetter false * upperLetter 1) = 1
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one, mul_eq_one_iff_eq_inv]

private theorem geometricRelators_eq_ranges :
    crossingGeometricRelators =
      range geometricOutsideRelator ∪ range (fun i : Fin 2 ↦ insideNativeRelator (i == 1)) := by
  ext w
  constructor
  · rintro (rfl | (⟨b, rfl⟩ | ⟨b, rfl⟩))
    · exact Or.inl ⟨0, rfl⟩
    · cases b
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
    · cases b
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨true, rfl⟩)
      · exact Or.inr (Or.inl ⟨false, rfl⟩)
    · exact Or.inr (Or.inr ⟨i == 1, rfl⟩)

private theorem physicalBases_relators_eq_closure (e : InsideBasis)
    (hi : ∀ i, (physicalBases e).insideRelator i = insideNativeRelator (i == 1)) :
    Subgroup.normalClosure (physicalBases e).relators =
      Subgroup.normalClosure crossingGeometricRelators := by
  apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · apply PresentedGroup.mk_eq_one_iff.mp
      rw [physicalBases_outsideRelator, positiveOutsideRelator_eq_one_iff]
      exact PresentedGroup.one_of_mem (geometricRelators_eq_ranges ▸ Or.inl (mem_range_self i))
    · rw [hi, geometricRelators_eq_ranges]
      exact Subgroup.subset_normalClosure (Or.inr (mem_range_self i))
  · rw [geometricRelators_eq_ranges]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · apply PresentedGroup.mk_eq_one_iff.mp
      rw [← positiveOutsideRelator_eq_one_iff, ← physicalBases_outsideRelator e]
      exact PresentedGroup.one_of_mem (Or.inl (mem_range_self i))
    · change insideNativeRelator (i == 1) ∈ Subgroup.normalClosure (physicalBases e).relators
      rw [← hi]
      exact Subgroup.subset_normalClosure (Or.inr (mem_range_self i))

set_option backward.isDefEq.respectTransparency false in
private theorem upperFromVertexConj
    (g : Loops (coverSide true) (nativeSideMark true)) :
    crossingChartStar.fromU ((vertexConj true).symm g) =
      nativeSideAtOutside true (Path.Homotopic.Quotient.mk (outsideCircleAccess true)) g := by
  change crossingChartStar.fromU ((PathGroup.conjPath (vertexWhisker true)).symm g) = _
  rw [← PathGroup.conjPath_symm]
  apply toPathClass_injective
  simp only [StarCover.fromU, nativeSideAtOutside, toPathClass_mapBasedLoops,
    toPathClass_conjPath, Path.Homotopic.Quotient.mk_symm, vertexWhisker_class, map_trans,
    map_rev, rev_rev, rev_refl, Path.Homotopic.Quotient.refl_trans]
  erw [Path.Homotopic.Quotient.trans_refl]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem physicalBases_capEquiv_upper (e : InsideBasis) (i : Fin 2) :
    (physicalBases e).capEquiv (PresentedGroup.of (Sum.inl i.castSucc)) =
      crossingChartCapEquiv (nativeSideAtOutside true
        (Path.Homotopic.Quotient.mk (outsideCircleAccess true)) (nativeSideLetter true i)) := by
  rw [CrossingChartBases.capEquiv, MulEquiv.trans_apply,
    (physicalBases e).presentationEquiv_symm_of]
  apply congrArg crossingChartCapEquiv
  have h : (physicalBases e).upper.symm (FreeGroup.of i) =
      (vertexConj true).symm (nativeSideLetter true i) := by
    rw [← vertexBasis_letter true i]
    exact congrArg (vertexConj true).symm ((vertexBasis true).symm_apply_apply _)
  rw [CrossingChartBases.nativeGenerator, Fin.lastCases_castSucc, h, upperFromVertexConj]

private theorem crossingGeometricEquivCover_symm_inl (i : Fin 3) :
    crossingGeometricEquivCover.symm (PresentedGroup.of (Sum.inl i)) =
      (PresentedGroup.of (Sum.inl i))⁻¹ := by
  apply crossingGeometricEquivCover.injective
  rw [MulEquiv.apply_symm_apply, map_inv, crossingGeometricEquivCover_inl, inv_inv]

private def capEquivOfBases (e : InsideBasis)
    (hi : ∀ i, (physicalBases e).insideRelator i = insideNativeRelator (i == 1)) :
    PresentedGroup crossingCoverRelators ≃* PathGroup LinkComplement capTwistBase :=
  crossingGeometricEquivCover.symm.trans <|
    (PresentedGroup.equivOfNormalClosureEq (physicalBases_relators_eq_closure e hi)).symm.trans
      (physicalBases e).capEquiv

private theorem capEquivOfBases_of (e : InsideBasis)
    (hi : ∀ i, (physicalBases e).insideRelator i = insideNativeRelator (i == 1)) (i : Fin 3) :
    capEquivOfBases e hi (PresentedGroup.of (Sum.inl i)) =
      ((physicalBases e).capEquiv (PresentedGroup.of (Sum.inl i)))⁻¹ := by
  rw [capEquivOfBases, MulEquiv.trans_apply, crossingGeometricEquivCover_symm_inl, map_inv,
    MulEquiv.trans_apply, PresentedGroup.equivOfNormalClosureEq_symm_of]

/-- The geometric overlap bases give an equivalence from the four-plat crossing presentation
to the spherical complement, sending all three retained generators to their original cap
loops (X, lines 947–958 and 1034–1039). -/
theorem exists_crossingCoverCapEquiv :
    ∃ E : PresentedGroup crossingCoverRelators ≃* PathGroup LinkComplement capTwistBase,
      E (retainedCrossingWords (FreeGroup.of 0)) = pathClass upperMeridian₁ ∧
      E (retainedCrossingWords (FreeGroup.of 1)) = pathClass upperMeridian₃ ∧
      E (retainedCrossingWords (FreeGroup.of 2)) = capCrossingMeridian := by
  obtain ⟨W, e, hW, _, he⟩ := exists_insideOverlapMeridianBasis 1 zero_lt_one
  have hi := physicalBases_insideRelator e (W 0) (W 1) (hW 0).2.1 (hW 1).2.1 (he 0) (he 1)
  refine ⟨capEquivOfBases e hi, ?_, ?_, ?_⟩
  · change capEquivOfBases e hi (PresentedGroup.of (Sum.inl (Fin.castSucc (0 : Fin 2)))) = _
    rw [capEquivOfBases_of, physicalBases_capEquiv_upper]
    exact (map_inv crossingChartCapEquiv _).symm.trans
      (crossingChartCapEquiv_upperNativeLetters (outsideCircleAccess true)).1
  · change capEquivOfBases e hi (PresentedGroup.of (Sum.inl (Fin.castSucc (1 : Fin 2)))) = _
    rw [capEquivOfBases_of, physicalBases_capEquiv_upper]
    exact (map_inv crossingChartCapEquiv _).symm.trans
      (crossingChartCapEquiv_upperNativeLetters (outsideCircleAccess true)).2
  · change capEquivOfBases e hi (PresentedGroup.of (Sum.inl 2)) = _
    rw [capEquivOfBases_of, (physicalBases e).capEquiv_peripheral.2.2, inv_inv]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

namespace ExoticS4.KnotBar.Satellite.FourPlat

private theorem knotBoundaryMeridian_capTwistBase_relativeSign (w : Circle) :
    ∃ γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w)),
      PathGroup.conjPath γ (pathClass ((knotBoundaryMeridian w).map
        exteriorInComplement.continuous)) =
        (pathClass upperMeridian₁) ^ (-crossingCompactMeridianSign) := by
  let a : unitInterval := ⟨1 / 2, by norm_num⟩
  have ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [a]
  obtain ⟨z, hz⟩ := twistInteriorPlacement_innerLeft ⟨(a : ℝ), ha⟩
  obtain ⟨ρ, _, hρ, _, hsign⟩ :=
    crossingCompactMeridianSign_eq_leftInnerKnotTubeMeridianDegree a ha z hz
  obtain ⟨r, hr, hr₁, hm, γ, hlt, _, hγ⟩ :=
    knotBoundaryMeridian_capTwistBase_orientation_bounded w z hz hρ
  have he := hsign ⟨r, hr, hlt⟩
  change crossingCompactMeridianSign = knotTubeMeridianDegree z r hr hr₁ hm at he
  exact ⟨γ, by rw [hγ, ← he]⟩

/-- The cap-based link isomorphism evaluates the two crossing slopes and the surviving
meridian, with the relative orientation of the two compact tubes
(X, lines 947–961 and 1034–1039). -/
theorem exists_capLinkEquiv_peripheralMeridian :
    ∃ F : PathGroup LinkComplement capTwistBase ≃* LinkGroup,
      F capCrossingMeridian = LinkGroup.mJ⁻¹ ∧
      F (PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskParallel)) =
        LinkGroup.lJ ∧
      ∀ w : Circle, ∃ γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w)),
        F (PathGroup.conjPath γ
          (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous))) =
          LinkGroup.mD ^ (-crossingCompactMeridianSign) := by
  obtain ⟨E, h0, h1, h2⟩ := CrossingOverlap.exists_crossingCoverCapEquiv
  let ψ := E.symm
  have hψ0 := E.symm_apply_eq.mpr h0.symm
  have hψ1 := E.symm_apply_eq.mpr h1.symm
  have hψ2 := E.symm_apply_eq.mpr h2.symm
  obtain ⟨hmer, hlong, _⟩ :=
    crossingCoverPresentation_reads_peripheral ψ.toMonoidHom hψ0 hψ1 hψ2
  let F := ψ.trans crossingCoverEquivLink
  change F capCrossingMeridian = LinkGroup.mJ⁻¹ at hmer
  refine ⟨F, hmer, hlong, ?_⟩
  intro w
  obtain ⟨γ, hγ⟩ := knotBoundaryMeridian_capTwistBase_relativeSign w
  have hu : F (pathClass upperMeridian₁) = LinkGroup.v :=
    (congrArg crossingCoverEquivLink hψ0).trans retainedLinkHom_zero
  obtain ⟨δ, hδ⟩ := pathClass_surjective capTwistBase capCrossingMeridian
  have hc : LinkGroup.mJ⁻¹ * LinkGroup.v * (LinkGroup.mJ⁻¹)⁻¹ = LinkGroup.mD := by
    rw [← LinkGroup.conj_mJ_u]
    group
  refine ⟨δ.trans γ, ?_⟩
  rw [PathGroup.conjPath_trans, PathGroup.conjPath_loop_apply, hδ, map_mul, map_mul,
    map_inv, hmer, hγ, map_zpow, hu]
  exact (map_zpow (MulAut.conj (LinkGroup.mJ⁻¹)) LinkGroup.v _).trans
    (congrArg (fun s : LinkGroup ↦ s ^ (-crossingCompactMeridianSign)) hc)

/-- The compact crossing-torus meridian and preferred longitude have their signed
presentation values under one isomorphism of the exterior group, with one path from
the crossing parallel to the attaching basepoint. In the same presentation, each surviving
meridian has a path from the cap giving `m_D` with the negative of the plotted crossing sign
(X, lines 947–961 and 1034–1039). -/
theorem exists_exteriorLinkEquiv_crossingPair_and_survivingMeridian :
    ∃ (F : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
      (q : Path crossingParallelBase (exteriorInComplement (boundaryMap 1 (1, 1)))),
      let E := (capExteriorRead (twistToCrossingParallel.trans q)).trans F
      E exteriorCrossingRawMeridian = LinkGroup.mJ ^ crossingCompactMeridianSign ∧
      E (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) = LinkGroup.lJ⁻¹ ∧
      ∀ w : Circle, ∃ γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w)),
        F (PathGroup.conjPath γ
          (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous))) =
          LinkGroup.mD ^ (-crossingCompactMeridianSign) := by
  obtain ⟨F, hmer, hlong, hD⟩ := exists_capLinkEquiv_peripheralMeridian
  obtain ⟨q, hm, hl⟩ := capExteriorRead_common_signed_boundary
  refine ⟨F, q, ?_, ?_, hD⟩
  · change F (capExteriorRead (twistToCrossingParallel.trans q) exteriorCrossingRawMeridian) = _
    rw [hm, map_zpow, hmer, inv_zpow, zpow_neg, inv_inv]
  · change F (capExteriorRead (twistToCrossingParallel.trans q)
      (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude))) = _
    rw [hl, ← crossingParallel_word, map_inv, hlong]

open private capUpperWordHom_first capUpperWordHom_third capUpperWordHom_crossing
  from ExoticS4.Paper.Manifold.FourPlatCrossingCapAccess

open private crossingCoverWordsEquiv_symm_mk
  from ExoticS4.Paper.Manifold.FourPlatCoverPresentation

/-- The evaluation of the original cap generators identifies the straight lower-cap
presentation with the spherical four-plat complement (X, lines 947–955 and 1034–1039). -/
theorem straightLowerToCap_bijective : Function.Bijective straightLowerToCap := by
  obtain ⟨E, h0, h1, h2⟩ := CrossingOverlap.exists_crossingCoverCapEquiv
  let F := crossingCoverWordsEquiv.symm.trans E
  have he : E.toMonoidHom.comp retainedCrossingWords = capUpperWordHom := by
    apply FreeGroup.ext_hom
    intro i
    change E (retainedCrossingWords (FreeGroup.of i)) = capUpperWordHom (FreeGroup.of i)
    fin_cases i
    · exact h0.trans capUpperWordHom_first.symm
    · exact h1.trans capUpperWordHom_third.symm
    · exact h2.trans capUpperWordHom_crossing.symm
  have h : F.toMonoidHom = straightLowerToCap := by
    apply MonoidHom.ext
    intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective straightLowerRelators x
    change E (crossingCoverWordsEquiv.symm (PresentedGroup.mk straightLowerRelators w)) =
      straightLowerToCap (PresentedGroup.mk straightLowerRelators w)
    exact (congrArg E (crossingCoverWordsEquiv_symm_mk w)).trans
      ((DFunLike.congr_fun he w).trans (straightLowerToCap_mk w).symm)
  exact h ▸ (show Function.Bijective F.toMonoidHom from F.bijective)

end ExoticS4.KnotBar.Satellite.FourPlat
