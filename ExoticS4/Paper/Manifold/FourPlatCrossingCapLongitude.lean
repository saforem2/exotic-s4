import ExoticS4.Paper.Manifold.FourPlatCrossingAssembly
import ExoticS4.Paper.Manifold.FourPlatCrossingStarCapMeridian
import ExoticS4.Paper.Manifold.FourPlatCrossingStarPresentation
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideMarkUpperWord
import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality

/-!
# The outside crossing circuit in the cap marking

The upper normal semicircle compares the outside circuit to the disk parallel
on the plotted crossing torus. It gives the same change of basepoint as for
the crossing stable letter (X, lines 947–958 and 1034–1039).
-/

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def torusLongitudeAt (u : Circle) : C(Circle, LinkComplement) :=
  crossingPeripheralTorus.comp ((ContinuousMap.const Circle u).prodMk (ContinuousMap.id Circle))

private def torusLongitudeSweep : (torusLongitudeAt 1).Homotopy (torusLongitudeAt (-1)) where
  toFun p := crossingPeripheralTorus (twistBoxLeftHalfCircle p.1, p.2)
  continuous_toFun := crossingPeripheralTorus.continuous.comp
    ((twistBoxLeftHalfCircle.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left z := congrArg (fun u ↦ crossingPeripheralTorus (u, z)) twistBoxLeftHalfCircle.source
  map_one_left z := congrArg (fun u ↦ crossingPeripheralTorus (u, z)) twistBoxLeftHalfCircle.target

private def outsideCircuitChart : Path (crossingMark false) (crossingMark false) :=
  outsideMarkCircuit.map continuous_subtypeVal

private theorem outsideCircuit_torus (t : unitInterval) :
    chartIntoSphereComplement (outsideCircuitChart t) =
      torusLongitudeAt (-1) (Circle.expLoop t) := by
  apply Subtype.ext
  change chart (crossingCirclePoint (Circle.expLoop t), 0) =
    chart (crossingNormalCoord 1 (-1, Circle.expLoop t))
  congr 1; norm_num [crossingCirclePoint, crossingNormalCoord, Complex.real_smul]; ring

private theorem diskParallel_torus (t : unitInterval) :
    crossingDiskParallel t = torusLongitudeAt 1 (Circle.expLoop t) :=
  (congrArg (fun p : Path crossingParallelBase crossingParallelBase ↦ p t)
    torusLongitude_loop).symm

private def insideToOutside :
    Path crossingParallelBase (chartIntoSphereComplement (crossingMark false)) :=
  (crossingUpperArc.map chartIntoSphereComplement.continuous).cast
    crossingInsideMark_sphere.symm rfl

private theorem outsideCircuit_homotopic :
    (crossingDiskParallel.trans insideToOutside).Homotopic
      (insideToOutside.trans (outsideCircuitChart.map chartIntoSphereComplement.continuous)) := by
  refine Path.Homotopic.of_coe_eq ?_ ?_
    (Path.Homotopic.map_trans_evalAt torusLongitudeSweep Circle.expLoop)
  all_goals
    funext t
    simp only [Path.trans_apply, insideToOutside, Path.cast_coe, Path.map_coe, Function.comp_apply,
      diskParallel_torus, outsideCircuit_torus, crossingUpperArc_sphere_apply]
    split <;> rfl

/-- Transport from the outside marking to the upper annular base, using the upper normal
semicircle and the original twist-box basing (X, lines 947–958 and 1034–1039). -/
def crossingChartCapEquiv : Loops ChartLinkComplement crossingChartStar.basepoint ≃*
    PathGroup LinkComplement capTwistBase :=
  (PathGroup.conjPath crossingUpperArc).trans
    (chartPathGroupEquivAtParallel.trans (PathGroup.conjPath twistToCrossingParallel))

/-- In the cap marking, the outside overlap circuit represents the crossing-disk parallel,
with the same upper semicircle used to base the crossing meridian
(X, lines 947–958 and 1034–1039). -/
private theorem crossingChartCapEquiv_outsideCircuit :
    crossingChartCapEquiv (pathClass outsideCircuitChart) =
      pathClass upperMeridian₁ * upperTwistWord⁻¹ *
        (pathClass upperMeridian₁)⁻¹ * upperTwistWord := by
  rw [← crossingParallel_word]
  change PathGroup.conjPath twistToCrossingParallel
    (chartPathGroupEquivAtParallel (PathGroup.conjPath crossingUpperArc
      (pathClass outsideCircuitChart))) = _
  rw [chartPathGroupEquivAtParallel_apply, PathGroup.conjPath_pathClass,
    PathGroup.mapOfEq_pathClass,
    ← conjPath_eq_of_homotopic outsideCircuit_homotopic, PathGroup.conjPath_pathClass]
  rw [PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ _ rfl,
    Path.cast_trans _ _ _ rfl, Path.cast_rfl_rfl]
  rw [insideToOutside, Path.cast_symm]

/-- The counterclockwise circuit about the crossing disk in the preferred overlap component
(X, lines 947–955 and 1034–1039). -/
abbrev outsideCircuitClass : crossingChartStar.OverlapGroup () false :=
  toLoop (Path.Homotopic.Quotient.mk outsideMarkCircuit)

set_option backward.isDefEq.respectTransparency false in
/-- The upper inclusion of an outside overlap loop is its class at the original outside
basepoint of the link complement (X, lines 947–955 and 1034–1039). -/
theorem crossingChartStar_fromU_outside (p : Path outsideMark outsideMark) :
    crossingChartStar.fromU (crossingChartStar.left () false
      (toLoop (Path.Homotopic.Quotient.mk p))) = pathClass (p.map continuous_subtypeVal) := by
  apply toPathClass_injective
  rw [StarCover.fromU, StarCover.left, toPathClass_mapBasedLoops, toPathClass_mapBasedLoops]
  simp only [toPathClass_toLoop,
    show crossingChartStar.leftPath () false = .refl _ from rfl,
    rev_refl, Path.Homotopic.Quotient.refl_trans]
  erw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.mk_map]
  rfl

/-- At the preferred outside marking, both vertex inclusions give the same class
(X, lines 947–955 and 1034–1039). -/
theorem crossingChartStar_fromV_outside (p : crossingChartStar.OverlapGroup () false) :
    crossingChartStar.fromV () (crossingChartStar.right () false p) =
      crossingChartStar.fromU (crossingChartStar.left () false p) := by
  have h : crossingChartStar.stableLetter () false = 1 :=
    crossingChartStar.stableLetter_preferred ()
  simpa only [h, MulAut.conj_apply, one_mul, inv_one, mul_one] using
    (crossingChartStar.compat () false p).symm

/-- The preferred overlap circuit and the nonpreferred stable letter come to the same
upper cap base along the same normal semicircle. Their classes are the positive disk
parallel and the inverse normal meridian (X, lines 947–958 and 1034–1039). -/
theorem crossingChartCapEquiv_peripheral :
    crossingChartCapEquiv
        (crossingChartStar.fromU (crossingChartStar.left () false outsideCircuitClass)) =
        pathClass upperMeridian₁ * upperTwistWord⁻¹ *
          (pathClass upperMeridian₁)⁻¹ * upperTwistWord ∧
      crossingChartCapEquiv (crossingChartStar.stableLetter () true) = capCrossingMeridian⁻¹ :=
  ⟨(congrArg crossingChartCapEquiv (crossingChartStar_fromU_outside outsideMarkCircuit)).trans
      crossingChartCapEquiv_outsideCircuit,
    crossingChartStar_stableLetter_capMeridian⟩

/-- Transport a loop in either native side to the outside mark by reversing the same
cutoff access used to compute the side's word (X, lines 947–955 and 1034–1039). -/
def nativeSideAtOutside (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    Loops (coverSide b) (nativeSideMark b) →*
      PathGroup ChartLinkComplement (crossingMark false) :=
  mapBasedLoops (into (coverSide b)) ((outsideMarkWhisker b l).symm.map (into (coverSide b)))

set_option backward.isDefEq.respectTransparency false in
/-- Basing an outside overlap loop in the native side and returning along the same
access gives its original class at the outside mark (X, lines 947–955 and 1034–1039). -/
theorem nativeSideAtOutside_fromOverlap (b : Bool)
    (l : Arrow (roundStar b).center (cutoffCrossingCircleBase b))
    (p : Path outsideMark outsideMark) :
    nativeSideAtOutside b l (mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
      (outsideMarkWhisker b l) (toLoop (Path.Homotopic.Quotient.mk p))) =
      pathClass (p.map continuous_subtypeVal) := by
  rw [← MonoidHom.comp_apply, nativeSideAtOutside, mapBasedLoops_comp]
  rw [map_rev, Path.Homotopic.Quotient.symm_trans]
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops, toPathClass_toLoop, rev_refl,
    Path.Homotopic.Quotient.refl_trans]
  erw [Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.mk_map]
  rfl

/-- The two native words for the preferred overlap circuit give its two inclusions in the
marked crossing presentation (X, lines 947–955 and 1034–1039). -/
theorem outsideCircuitClass_nativeWords
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    nativeSideAtOutside true u
        (((nativeSideLetter true 1)⁻¹ * nativeSideLetter true 0) ^ (-2 : ℤ) *
          (nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹) ^ 2) =
        crossingChartStar.fromU (crossingChartStar.left () false outsideCircuitClass) ∧
      nativeSideAtOutside false v (nativeSideLetter false 0 * (nativeSideLetter false 1)⁻¹) =
        crossingChartStar.fromV () (crossingChartStar.right () false outsideCircuitClass) := by
  constructor
  · rw [crossingChartStar_fromU_outside outsideMarkCircuit, ← outsideMarkCircuit_upper_word u]
    exact nativeSideAtOutside_fromOverlap true u outsideMarkCircuit
  · rw [crossingChartStar_fromV_outside, crossingChartStar_fromU_outside outsideMarkCircuit,
      ← outsideMarkCircuit_lower_word v]
    exact nativeSideAtOutside_fromOverlap false v outsideMarkCircuit

/-- The marked crossing presentation identified with the group of the spherical link
complement at the upper annular base (X, lines 947–958 and 1034–1039). -/
def CrossingChartBases.capEquiv (B : CrossingChartBases) :
    PresentedGroup B.relators ≃* PathGroup LinkComplement capTwistBase :=
  B.presentationEquiv.symm.trans crossingChartCapEquiv

/-- In the marked presentation, the two images of the preferred overlap circuit represent
the same cap word, and the stable generator is the inverse normal meridian at that same base
(X, lines 947–958 and 1034–1039). -/
theorem CrossingChartBases.capEquiv_peripheral (B : CrossingChartBases) :
    let w := pathClass upperMeridian₁ * upperTwistWord⁻¹ *
      (pathClass upperMeridian₁)⁻¹ * upperTwistWord
    B.capEquiv (PresentedGroup.mk B.relators
        (B.upperWord (crossingChartStar.left () false outsideCircuitClass))) = w ∧
      B.capEquiv (PresentedGroup.mk B.relators
        (B.lowerWord (crossingChartStar.right () false outsideCircuitClass))) = w ∧
      B.capEquiv (PresentedGroup.of (Sum.inl 2)) = capCrossingMeridian⁻¹ := by
  dsimp only
  rw [CrossingChartBases.capEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.trans_apply, ← B.presentationEquiv_upper, ← B.presentationEquiv_lower,
    ← B.presentationEquiv_stable, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, crossingChartStar_fromV_outside]
  exact ⟨crossingChartCapEquiv_peripheral.1, crossingChartCapEquiv_peripheral⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
