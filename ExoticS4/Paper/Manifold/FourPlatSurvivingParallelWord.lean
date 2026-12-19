import ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerAccess
import ExoticS4.Paper.Manifold.SatelliteCompactBoundarySlopes
import ExoticS4.Paper.Manifold.SatelliteSignedAnnulusMeridian

/-!
# The preferred parallel around the surviving four-plat component

The parallel traverses two upper caps, two lower caps and four box strands.
The circle parameter keeps their orientation and the two annular accesses
provide a common basepoint for the product (X, lines 947–961 and 1034–1039).
-/

open TauCeti Set Complex Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private stemParameter stemParameter_source stemParameter_target lowerCapEndpoint
  capEndAccess bottomCapAccess shiftedLowerStem straightBottomPlot_sphere cutRadius_lt_bottomRadius
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerAccess
open private capTrack capOrdinate from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap
open private incomingAccess incomingAtBottom_eq
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelTwistBox

private def lowerStemCore (i : Fin 4) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0) :
    Path (twistBoxStrandParameter i 1)
      (lowerCapParameter (twistBoxIsInner i) a ha (lowerCapEndpoint i)) :=
  let ha₀ : 0 ≤ a := by linarith [ha.1]
  let hb := (cutRadius_lt_bottomRadius i ha hz).le
  (Path.id.map (stemParameter i a ha₀ hb).continuous).cast
    (stemParameter_source i a ha₀ hb).symm (stemParameter_target i a ha₀ hb ha).symm

private def lowerStemEnd (inner right : Bool) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    Path (twistBoxStrandParameter (lowerCapStrand inner right) 1)
      (lowerCapParameter inner a ha (if right then 1 else 0)) := by
  cases inner <;> cases right
  · exact lowerStemCore 0 ε a ha hz
  · exact lowerStemCore 3 ε a ha hz
  · exact lowerStemCore 1 ε a ha hz
  · exact lowerStemCore 2 ε a ha hz

/-- The original core parameter across the lower cap from left to right
(X, lines 947–955 and 1037–1039). -/
def lowerCapCorePath (inner : Bool) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    Path (twistBoxStrandParameter (lowerCapStrand inner false) 1)
      (twistBoxStrandParameter (lowerCapStrand inner true) 1) :=
  ((lowerStemEnd inner false ε a ha hz).trans
    (Path.id.map (lowerCapParameter inner a ha).continuous)).trans
      (lowerStemEnd inner true ε a ha hz).symm

set_option backward.isDefEq.respectTransparency false in
private theorem stemTrack_chart (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let C := capTrack (twistBoxIsInner i) ε a hε hε' ha hz
    let j := lowerCapEndpoint i
    let e : chartIntoSphereComplement (C j) =
      survivingParallel ε hm (lowerCapParameter (twistBoxIsInner i) a ha j) := rfl
    (((bottomCapAccess i ε a hε hε' ha hz hm).map chartIntoSphereComplement.continuous).cast
      (straightBottomPlot_sphere _).symm e.symm).Homotopic
      ((strandParallelBottomAccess i ε hε hm).trans
        ((lowerStemCore i ε a ha hz).map (survivingParallel ε hm).continuous)) := by
  dsimp only
  let A := (incomingAccess i).map twistBoxStraightBottom.continuous
  let S := (((strandParallelBoxHomotopy i ε hε hm).evalAt 1).cast rfl
      (incomingAtBottom_eq i)).symm
  let T := (lowerStemCore i ε a ha hz).map (survivingParallel ε hm).continuous
  have he : ((bottomCapAccess i ε a hε hε' ha hz hm).map
      chartIntoSphereComplement.continuous).cast (straightBottomPlot_sphere _).symm rfl =
        A.trans (S.trans T) := by
    apply Path.ext
    funext t
    unfold A S T
    simp only [bottomCapAccess, shiftedLowerStem, Path.cast_coe, Path.map_coe,
      Function.comp_apply, Path.trans_apply]
    split_ifs
    · exact straightBottomPlot_sphere _
    · rfl
    · rfl
  rw [he]
  exact (Path.Homotopic.trans_assoc A S T).symm

private theorem capEndAccess_chart (inner right : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let C := capTrack inner ε a hε hε' ha hz
    let j : I := if right then 1 else 0
    (((capEndAccess inner right ε a hε hε' ha hz hm).map
      chartIntoSphereComplement.continuous).cast (straightBottomPlot_sphere _).symm
        (show survivingParallel ε hm (lowerCapParameter inner a ha j) =
          chartIntoSphereComplement (C j) from rfl)).Homotopic
      ((strandParallelBottomAccess (lowerCapStrand inner right) ε hε hm).trans
        ((lowerStemEnd inner right ε a ha hz).map (survivingParallel ε hm).continuous)) := by
  cases inner <;> cases right
  · exact stemTrack_chart 0 ε a hε hε' ha hz hm
  · exact stemTrack_chart 3 ε a hε hε' ha hz hm
  · exact stemTrack_chart 1 ε a hε hε' ha hz hm
  · exact stemTrack_chart 2 ε a hε hε' ha hz hm

private def basedSegment {X : Type*} [TopologicalSpace X] {b x y : X}
    (a : Path b x) (p : Path x y) (c : Path b y) : PathGroup X b :=
  pathClass ((a.trans p).trans c.symm)

private theorem basedSegment_trans {X : Type*} [TopologicalSpace X] {b x y z : X}
    (a : Path b x) (p : Path x y) (c : Path b y) (q : Path y z) (d : Path b z) :
    basedSegment a (p.trans q) d = basedSegment a p c * basedSegment c q d := by
  unfold basedSegment
  rw [← pathClass_trans]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk c).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private theorem basedSegment_symm {X : Type*} [TopologicalSpace X] {b x y : X}
    (a : Path b x) (p : Path x y) (c : Path b y) :
    basedSegment c p.symm a = (basedSegment a p c)⁻¹ := by
  unfold basedSegment
  rw [← pathClass_symm]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

private theorem basedSegment_changeBase {X : Type*} [TopologicalSpace X] {b b' x y : X}
    (g : Path b' b) (a : Path b x) (p : Path x y) (c : Path b y) :
    basedSegment (g.trans a) p (g.trans c) = PathGroup.conjPath g (basedSegment a p c) := by
  unfold basedSegment
  rw [PathGroup.conjPath_pathClass]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem lowerCapCorePath_comparison (inner : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let A := strandParallelBottomAccess (lowerCapStrand inner false) ε hε hm
    let B := strandParallelBottomAccess (lowerCapStrand inner true) ε hε hm
    let P := (lowerCapCorePath inner ε a ha hz).map (survivingParallel ε hm).continuous
    ((A.trans P).trans B.symm).Homotopic (lowerCapBasedLoop inner ε a hε hε' ha hz hm) := by
  dsimp only
  let F := survivingParallel ε hm
  let A := strandParallelBottomAccess (lowerCapStrand inner false) ε hε hm
  let B := strandParallelBottomAccess (lowerCapStrand inner true) ε hε hm
  let C := lowerCapParameter inner a ha
  let L := (lowerStemEnd inner false ε a ha hz).map F.continuous
  let R := (lowerStemEnd inner true ε a ha hz).map F.continuous
  let M := (Path.id.map C.continuous).map F.continuous
  have hA := capEndAccess_chart inner false ε a hε hε' ha hz hm
  have hB := capEndAccess_chart inner true ε a hε hε' ha hz hm
  dsimp only [Bool.false_eq_true, ite_false, ite_true] at hA hB
  let A' := ((capEndAccess inner false ε a hε hε' ha hz hm).map
    chartIntoSphereComplement.continuous).cast (straightBottomPlot_sphere _).symm
      (show F (C 0) = _ from rfl)
  let B' := ((capEndAccess inner true ε a hε hε' ha hz hm).map
    chartIntoSphereComplement.continuous).cast (straightBottomPlot_sphere _).symm
      (show F (C 1) = _ from rfl)
  have he : ((A'.trans M).trans B'.symm) = lowerCapBasedLoop inner ε a hε hε' ha hz hm := by
    apply Path.ext
    funext t
    simp only [lowerCapBasedLoop, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.trans_apply,
      Path.symm_apply, A', B', M]
    split_ifs <;> rfl
  rw [← he]
  refine Path.Homotopic.trans ?_ (((hA.hcomp (Path.Homotopic.refl M)).hcomp
    hB.symm₂).symm)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [lowerCapCorePath, Path.map_trans, ← Path.map_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

private theorem lowerCapCorePath_word (inner : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let A := peripheralBoxTrack.trans (strandParallelBottomAccess (lowerCapStrand inner false)
      ε hε hm)
    let B := peripheralBoxTrack.trans (strandParallelBottomAccess (lowerCapStrand inner true)
      ε hε hm)
    basedSegment A ((lowerCapCorePath inner ε a ha hz).map (survivingParallel ε hm).continuous) B =
      capCrossingMeridian⁻¹ := by
  dsimp only
  rw [basedSegment_changeBase, basedSegment,
    pathClass_eq (lowerCapCorePath_comparison inner ε a hε hε' ha hz hm)]
  exact lowerCapBasedLoop_word inner ε a hε hε' ha hz hm

open private circlePoint from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private leftHalf_im rightHalf_im from ExoticS4.Paper.Manifold.FourPlatPeripheral
open private parameter radius strandSide
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelTwistBox
open private stemAbscissa from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerAccess

private def halfPlaneIm (upper : Bool) (z : Circle) : Prop :=
  if upper then 0 ≤ (z : ℂ).im else (z : ℂ).im ≤ 0

private abbrev RealDiameter := Icc (-1 : ℝ) 1

private theorem circleReal_mem (z : Circle) : (z : ℂ).re ∈ RealDiameter := by
  have h := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  exact abs_le.mp h

private def circleReal : C(Circle, RealDiameter) :=
  ⟨fun z ↦ ⟨(z : ℂ).re, circleReal_mem z⟩,
    (Complex.continuous_re.comp continuous_subtypeVal).subtype_mk circleReal_mem⟩

private def circleOfReal (upper : Bool) : C(RealDiameter, Circle) where
  toFun u := circlePoint u (capOrdinate upper u) (by
    have hu : (u : ℝ) ^ 2 ≤ 1 := by
      have hh := (sq_le_sq₀ (abs_nonneg (u : ℝ)) zero_le_one).mpr (abs_le.mpr u.property)
      simpa only [one_pow, sq_abs] using hh
    unfold capOrdinate
    split <;> simp [Real.sq_sqrt (sub_nonneg.mpr hu)])
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun u : RealDiameter ↦ ((u : ℝ), capOrdinate upper u)) by
        unfold capOrdinate
        split <;> fun_prop)).subtype_mk _

private theorem circleOfReal_circleReal (upper : Bool) (z : Circle) (h : halfPlaneIm upper z) :
    circleOfReal upper (circleReal z) = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change capOrdinate upper (z : ℂ).re = (z : ℂ).im
    have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
    have he : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by linarith
    simp only [capOrdinate, he, Real.sqrt_sq_eq_abs]
    cases upper
    · change (z : ℂ).im ≤ 0 at h
      simp [abs_of_nonpos h]
    · change 0 ≤ (z : ℂ).im at h
      simp [abs_of_nonneg h]

private theorem halfCircle_paths_homotopic (upper : Bool) {x y : Circle} (P Q : Path x y)
    (hP : ∀ t, halfPlaneIm upper (P t)) (hQ : ∀ t, halfPlaneIm upper (Q t)) : P.Homotopic Q := by
  have : ContractibleSpace RealDiameter := (convex_Icc (-1 : ℝ) 1).contractibleSpace
    ⟨0, by norm_num⟩
  let f := circleOfReal upper
  have hx₀ : halfPlaneIm upper x := by simpa only [Path.source] using hP 0
  have hy₀ : halfPlaneIm upper y := by simpa only [Path.target] using hP 1
  have hx := circleOfReal_circleReal upper x hx₀
  have hy := circleOfReal_circleReal upper y hy₀
  have H := ((SimplyConnectedSpace.paths_homotopic (P.map circleReal.continuous)
    (Q.map circleReal.continuous)).map f).pathCast hx.symm hy.symm
  have hP' : ((P.map circleReal.continuous).map f.continuous).cast hx.symm hy.symm = P :=
    Path.ext (funext fun t ↦ circleOfReal_circleReal upper (P t) (hP t))
  have hQ' : ((Q.map circleReal.continuous).map f.continuous).cast hx.symm hy.symm = Q :=
    Path.ext (funext fun t ↦ circleOfReal_circleReal upper (Q t) (hQ t))
  rwa [hP', hQ'] at H

private def strandCorePath (i : Fin 4) :
    Path (twistBoxStrandParameter i 0) (twistBoxStrandParameter i 1) :=
  Path.id.map (twistBoxStrandParameter i).continuous

private def upperCapCorePath (right : Bool) :
    Path (twistBoxStrandParameter (upperOuterStrand right) 0)
      (twistBoxStrandParameter (upperInnerStrand right) 0) :=
  (Path.id.map (upperCapParameter right).continuous).cast
    (upperCapParameter_zero right).symm (upperCapParameter_one right).symm

private theorem upperCapCorePath_upper (right : Bool) (t : I) :
    halfPlaneIm true (upperCapCorePath right t) := by
  change 0 ≤ (t : ℝ) / 4
  exact div_nonneg t.property.1 (by norm_num)

private theorem strandCorePath_half (i : Fin 4) (t : I) :
    halfPlaneIm (twistBoxIsInner i) (strandCorePath i t) := by
  change if twistBoxIsInner i then 0 ≤ parameter i (twistBoxHeight t)
    else parameter i (twistBoxHeight t) ≤ 0
  unfold parameter
  split
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (innerParameter_bounds _).1
  · exact (outerParameter_bounds _).2

private theorem capOrdinate_half (upper : Bool) (x : ℝ) (z : Circle)
    (h : (z : ℂ).im = capOrdinate upper x) : halfPlaneIm upper z := by
  unfold halfPlaneIm
  rw [h]
  cases upper
  · exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  · exact Real.sqrt_nonneg _

private theorem lowerStemCore_half (i : Fin 4) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0) (t : I) :
    halfPlaneIm (twistBoxIsInner i) (lowerStemCore i ε a ha hz t) :=
  capOrdinate_half _ (stemAbscissa i a t) _ rfl

private theorem lowerStemEnd_half (inner right : Bool) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) (t : I) :
    halfPlaneIm inner (lowerStemEnd inner right ε a ha hz t) := by
  cases inner <;> cases right
  · exact lowerStemCore_half 0 ε a ha hz t
  · exact lowerStemCore_half 3 ε a ha hz t
  · exact lowerStemCore_half 1 ε a ha hz t
  · exact lowerStemCore_half 2 ε a ha hz t

open private capAbscissa from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap

private theorem halfPlaneIm_trans (b : Bool) {x y z : Circle} {P : Path x y} {Q : Path y z}
    (hP : ∀ t, halfPlaneIm b (P t)) (hQ : ∀ t, halfPlaneIm b (Q t)) (t : I) :
    halfPlaneIm b ((P.trans Q) t) := by
  rw [Path.trans_apply]
  split_ifs
  · exact hP _
  · exact hQ _

private theorem halfPlaneIm_symm (b : Bool) {x y : Circle} {P : Path x y}
    (hP : ∀ t, halfPlaneIm b (P t)) (t : I) : halfPlaneIm b (P.symm t) :=
  hP (unitInterval.symm t)

private theorem lowerCapCorePath_half (inner : Bool) (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) (t : I) :
    halfPlaneIm inner (lowerCapCorePath inner ε a ha hz t) :=
  halfPlaneIm_trans inner
    (halfPlaneIm_trans inner (lowerStemEnd_half inner false ε a ha hz)
      (fun t ↦ capOrdinate_half inner (capAbscissa a t) _ rfl))
    (halfPlaneIm_symm inner (lowerStemEnd_half inner true ε a ha hz)) t

private theorem strandCore_right_top : twistBoxStrandParameter 3 0 = 1 := by
  apply Subtype.ext
  have ho : outerParameter (twistBoxHeight 0) = 0 := by norm_num [outerParameter, twistBoxHeight]
  change (⟨strandSide 3 * radius 3 (twistBoxHeight 0), parameter 3 (twistBoxHeight 0)⟩ : ℂ) =
    ((1 : Circle) : ℂ)
  apply Complex.ext <;>
    norm_num [radius, parameter, strandSide, twistBoxIsInner, outerRadius, ho]

private theorem strandCore_left_top : twistBoxStrandParameter 0 0 = -1 := by
  apply Subtype.ext
  have ho : outerParameter (twistBoxHeight 0) = 0 := by norm_num [outerParameter, twistBoxHeight]
  change (⟨strandSide 0 * radius 0 (twistBoxHeight 0), parameter 0 (twistBoxHeight 0)⟩ : ℂ) =
    ((-1 : Circle) : ℂ)
  apply Complex.ext <;>
    norm_num [radius, parameter, strandSide, twistBoxIsInner, outerRadius, ho]

private def upperCircuit (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound true))
    (hz : lowerCapParallelHeight true ε a = 0) :
    Path (twistBoxStrandParameter 3 0) (twistBoxStrandParameter 0 0) :=
  (((((upperCapCorePath true).trans (strandCorePath 2)).trans
    (lowerCapCorePath true ε a ha hz).symm).trans (strandCorePath 1).symm).trans
      (upperCapCorePath false).symm)

private def lowerCircuit (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound false))
    (hz : lowerCapParallelHeight false ε a = 0) :
    Path (twistBoxStrandParameter 0 0) (twistBoxStrandParameter 3 0) :=
  ((strandCorePath 0).trans (lowerCapCorePath false ε a ha hz)).trans (strandCorePath 3).symm

private theorem upperCircuit_half (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound true))
    (hz : lowerCapParallelHeight true ε a = 0) (t : I) :
    halfPlaneIm true (upperCircuit ε a ha hz t) :=
  halfPlaneIm_trans true
    (halfPlaneIm_trans true
      (halfPlaneIm_trans true
        (halfPlaneIm_trans true (upperCapCorePath_upper true) (strandCorePath_half 2))
        (halfPlaneIm_symm true (lowerCapCorePath_half true ε a ha hz)))
      (halfPlaneIm_symm true (strandCorePath_half 1)))
    (halfPlaneIm_symm true (upperCapCorePath_upper false)) t

private theorem lowerCircuit_half (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound false))
    (hz : lowerCapParallelHeight false ε a = 0) (t : I) :
    halfPlaneIm false (lowerCircuit ε a ha hz t) :=
  halfPlaneIm_trans false
    (halfPlaneIm_trans false (strandCorePath_half 0) (lowerCapCorePath_half false ε a ha hz))
    (halfPlaneIm_symm false (strandCorePath_half 3)) t

private theorem expLoop_circuit (ε a b : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound true))
    (hb : b ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound false))
    (hza : lowerCapParallelHeight true ε a = 0)
    (hzb : lowerCapParallelHeight false ε b = 0) :
    (Circle.expLoop.cast strandCore_right_top strandCore_right_top).Homotopic
      ((upperCircuit ε a ha hza).trans (lowerCircuit ε b hb hzb)) := by
  rw [twistBox_halfCircles, Path.cast_trans _ _ _ strandCore_left_top]
  exact (halfCircle_paths_homotopic true
    (twistBoxLeftHalfCircle.cast strandCore_right_top strandCore_left_top) (upperCircuit ε a ha hza)
    (fun t ↦ leftHalf_im t) (upperCircuit_half ε a ha hza)).hcomp
      (halfCircle_paths_homotopic false
        (twistBoxRightHalfCircle.cast strandCore_left_top strandCore_right_top)
        (lowerCircuit ε b hb hzb)
        (fun t ↦ rightHalf_im t) (lowerCircuit_half ε b hb hzb))

private theorem upperCapCorePath_word (right : Bool) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    basedSegment (strandParallelTopAccess (upperOuterStrand right) ε hε hm)
      ((upperCapCorePath right).map (survivingParallel ε hm).continuous)
      (strandParallelTopAccess (upperInnerStrand right) ε hε hm) = 1 := by
  exact upperCapParallel_word right ε hε hm

private theorem strandCorePath_word (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    basedSegment (strandParallelTopAccess i ε hε hm)
      ((strandCorePath i).map (survivingParallel ε hm).continuous)
      (peripheralBoxTrack.trans (strandParallelBottomAccess i ε hε hm)) =
      (if twistBoxIsInner i then upperTwistWord else 1) := by
  rw [← strandParallelBox_word i ε hε hm]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [strandCorePath, Path.map_map, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]


private theorem upperCircuit_word (ε a : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound true)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound true))
    (hz : lowerCapParallelHeight true ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    basedSegment (strandParallelTopAccess 3 ε hε hm)
      ((upperCircuit ε a ha hz).map (survivingParallel ε hm).continuous)
      (strandParallelTopAccess 0 ε hε hm) =
      upperTwistWord * capCrossingMeridian * upperTwistWord⁻¹ := by
  let top (i : Fin 4) := strandParallelTopAccess i ε hε hm
  let bot (i : Fin 4) := peripheralBoxTrack.trans (strandParallelBottomAccess i ε hε hm)
  have hcap := lowerCapCorePath_word true ε a hε hε' ha hz hm
  change basedSegment (bot 1) _ (bot 2) = capCrossingMeridian⁻¹ at hcap
  have hR := upperCapCorePath_word true ε hε hm
  have hL := upperCapCorePath_word false ε hε hm
  change basedSegment (top 3) _ (top 2) = 1 at hR
  change basedSegment (top 0) _ (top 1) = 1 at hL
  let f := (survivingParallel ε hm).continuous
  let r := (upperCapCorePath true).map f
  let p := (strandCorePath 2).map f
  let c := (lowerCapCorePath true ε a ha hz).map f
  let q := (strandCorePath 1).map f
  let l := (upperCapCorePath false).map f
  have he : (upperCircuit ε a ha hz).map f =
      ((((r.trans p).trans c.symm).trans q.symm).trans l.symm) := by
    unfold upperCircuit
    simp only [Path.map_trans, ← Path.map_symm, r, p, c, q, l]
  rw [he]
  calc
    _ = basedSegment (top 3) (((r.trans p).trans c.symm).trans q.symm) (top 1) *
        basedSegment (top 1) l.symm (top 0) :=
      basedSegment_trans (top 3) _ (top 1) l.symm (top 0)
    _ = (basedSegment (top 3) ((r.trans p).trans c.symm) (bot 1) *
        basedSegment (bot 1) q.symm (top 1)) * basedSegment (top 1) l.symm (top 0) :=
      congrArg (· * basedSegment (top 1) l.symm (top 0))
        (basedSegment_trans (top 3) _ (bot 1) q.symm (top 1))
    _ = ((basedSegment (top 3) (r.trans p) (bot 2) * basedSegment (bot 2) c.symm (bot 1)) *
        basedSegment (bot 1) q.symm (top 1)) * basedSegment (top 1) l.symm (top 0) :=
      congrArg (fun z ↦ z * basedSegment (bot 1) q.symm (top 1) *
        basedSegment (top 1) l.symm (top 0)) (basedSegment_trans (top 3) _ (bot 2) c.symm (bot 1))
    _ = _ := by
      rw [basedSegment_trans (top 3) r (top 2), basedSegment_symm (bot 1) c (bot 2),
        basedSegment_symm (top 1) q (bot 1), basedSegment_symm (top 0) l (top 1),
        hR, hL, hcap, strandCorePath_word 2 ε hε hm, strandCorePath_word 1 ε hε hm]
      simp [twistBoxIsInner]

private theorem lowerCircuit_word (ε a : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound false)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound false))
    (hz : lowerCapParallelHeight false ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    basedSegment (strandParallelTopAccess 0 ε hε hm)
      ((lowerCircuit ε a ha hz).map (survivingParallel ε hm).continuous)
      (strandParallelTopAccess 3 ε hε hm) = capCrossingMeridian⁻¹ := by
  let bot (i : Fin 4) := peripheralBoxTrack.trans (strandParallelBottomAccess i ε hε hm)
  have hcap := lowerCapCorePath_word false ε a hε hε' ha hz hm
  change basedSegment (bot 0) _ (bot 3) = capCrossingMeridian⁻¹ at hcap
  let f := (survivingParallel ε hm).continuous
  let p := (strandCorePath 0).map f
  let c := (lowerCapCorePath false ε a ha hz).map f
  let q := (strandCorePath 3).map f
  let top (i : Fin 4) := strandParallelTopAccess i ε hε hm
  have he : (lowerCircuit ε a ha hz).map f = ((p.trans c).trans q.symm) := by
    unfold lowerCircuit
    simp only [Path.map_trans, ← Path.map_symm, p, c, q]
  rw [he, basedSegment_trans (top 0) _ (bot 3) q.symm (top 3),
    basedSegment_trans (top 0) p (bot 0) c (bot 3), basedSegment_symm (top 3) q (bot 3),
    hcap, strandCorePath_word 0 ε hε hm, strandCorePath_word 3 ε hε hm]
  simp [twistBoxIsInner]

/-- Access to the positively oriented shifted parallel at the original parameter `1`
from the upper annular point (X, lines 947–955 and 1034–1039). -/
def survivingParallelBaseAccess (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path capTwistBase (survivingParallel ε hm 1) :=
  (strandParallelTopAccess 3 ε hε hm).cast rfl (congrArg (survivingParallel ε hm)
    strandCore_right_top).symm

private theorem basedSegment_mapped_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} {b : Y} (F : C(X, Y)) (a : Path b (F x)) (P : Path y y) (h : x = y) :
    basedSegment a ((P.cast h h).map F.continuous) a =
      PathGroup.conjPath (a.cast rfl (congrArg F h).symm) (pathClass (P.map F.continuous)) := by
  subst y
  simp only [Path.cast_rfl_rfl, PathGroup.conjPath_pathClass, basedSegment]

private theorem map_trans_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} {P : Path x z} {Q : Path x y} {R : Path y z} (F : C(X, Y))
    (h : P.Homotopic (Q.trans R)) :
    (P.map F.continuous).Homotopic ((Q.map F.continuous).trans (R.map F.continuous)) := by
  simpa only [Path.map_trans] using h.map F

private theorem basedSegment_homotopic {X : Type*} [TopologicalSpace X] {b x y : X}
    (a : Path b x) (c : Path b y) {P Q : Path x y} (h : P.Homotopic Q) :
    basedSegment a P c = basedSegment a Q c :=
  pathClass_eq (((Path.Homotopic.refl a).hcomp h).hcomp (Path.Homotopic.refl c.symm))

set_option maxHeartbeats 400000 in
-- The concatenation instantiates the casts at all four strand endpoints.
/-- In path order the positive shifted parallel has word `d c d⁻¹ c⁻¹`, where
`d = (u⁻¹ v)²` and `c` is the positive cap crossing meridian
(X, lines 947–961 and 1034–1039). -/
theorem survivingParallel_word (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 8)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    PathGroup.conjPath (survivingParallelBaseAccess ε hε hm)
      (pathClass (Circle.expLoop.map (survivingParallel ε hm).continuous)) =
      upperTwistWord * capCrossingMeridian * upperTwistWord⁻¹ * capCrossingMeridian⁻¹ := by
  have h₁ : ε ≤ lowerCapDisplacementBound true := hsmall
  have h₀ : ε ≤ lowerCapDisplacementBound false :=
    hsmall.trans (by norm_num [lowerCapDisplacementBound])
  obtain ⟨a, ha, hza⟩ := exists_lowerCapParallelHeight_zero hε h₁
  obtain ⟨b, hb, hzb⟩ := exists_lowerCapParallelHeight_zero hε h₀
  let F := survivingParallel ε hm
  let A := strandParallelTopAccess 3 ε hε hm
  let B := strandParallelTopAccess 0 ε hε hm
  let P := (Circle.expLoop.cast strandCore_right_top strandCore_right_top).map F.continuous
  let U := (upperCircuit ε a ha hza).map F.continuous
  let L := (lowerCircuit ε b hb hzb).map F.continuous
  have h : P.Homotopic (U.trans L) :=
    map_trans_homotopic F (expLoop_circuit ε a b ha hb hza hzb)
  have he : basedSegment A P A =
      PathGroup.conjPath (survivingParallelBaseAccess ε hε hm)
        (pathClass (Circle.expLoop.map F.continuous)) :=
    basedSegment_mapped_cast F A Circle.expLoop strandCore_right_top
  calc
    _ = basedSegment A P A := he.symm
    _ = basedSegment A (U.trans L) A := basedSegment_homotopic A A h
    _ = basedSegment A U B * basedSegment B L A := basedSegment_trans A U B L A
    _ = _ := congrArg₂ (· * ·) (upperCircuit_word ε a hε h₁ ha hza hm)
      (lowerCircuit_word ε b hε h₀ hb hzb hm)

open MarkedSatellite.DrilledTube (longitudeWinding)
open private survivingBoundaryIncluded
  from ExoticS4.Paper.Manifold.FourPlatSurvivingPreferredParallel

/-- The compact preferred longitude, based by the upper annular access and the connector
to its boundary torus, has the word of the shifted parallel
(X, lines 947–961 and 1013–1014). -/
theorem exists_compactSurvivingLongitude_word :
    ∃ γ : Path capTwistBase (exteriorInComplement (boundaryMap 0 (1, 1))),
      PathGroup.conjPath γ
        (pathClass ((torusCurve longitudeWinding 1).map survivingBoundaryIncluded.continuous)) =
        upperTwistWord * capCrossingMeridian * upperTwistWord⁻¹ * capCrossingMeridian⁻¹ := by
  obtain ⟨ε, hε, hsmall, hm, p, hP⟩ :=
    exists_survivingParallel_preferredLongitude_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  let F := survivingParallel ε hm
  let P := Circle.expLoop.map F.continuous
  let L := (torusCurve longitudeWinding 1).map survivingBoundaryIncluded.continuous
  have he : pathClass P = PathGroup.conjPath p (pathClass L) := by
    rw [PathGroup.conjPath_pathClass]
    apply pathClass_eq
    have h := hP.hcomp (Path.Homotopic.refl p.symm)
    rw [← Path.Homotopic.Quotient.eq] at h ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm] at h ⊢
    rwa [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h
  refine ⟨(survivingParallelBaseAccess ε hε hm).trans p, ?_⟩
  rw [PathGroup.conjPath_trans, ← he]
  exact survivingParallel_word ε hε hsmall.le hm

/-- In the cap presentation used for the crossing-circle slopes the compact preferred
longitude of the surviving component represents `l_D`
(X, lines 947–961 and 1013–1014). -/
theorem exists_capLinkEquiv_compactSurvivingLongitude :
    ∃ (F : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
      (γ : Path capTwistBase (exteriorInComplement (boundaryMap 0 (1, 1)))),
      F (pathClass upperMeridian₁) = LinkGroup.v ∧
      F (pathClass upperMeridian₃) = LinkGroup.u ∧
      F capCrossingMeridian = LinkGroup.mJ⁻¹ ∧
      F (PathGroup.conjPath twistToCrossingParallel
        (pathClass crossingDiskParallel)) = LinkGroup.lJ ∧
      F (PathGroup.conjPath γ
        (pathClass ((torusCurve longitudeWinding 1).map survivingBoundaryIncluded.continuous))) =
          LinkGroup.lD := by
  obtain ⟨E, h0, h1, h2⟩ := CrossingOverlap.exists_crossingCoverCapEquiv
  obtain ⟨γ, hγ⟩ := exists_compactSurvivingLongitude_word
  let F := E.symm.trans crossingCoverEquivLink
  have hu : F (pathClass upperMeridian₁) = LinkGroup.v :=
    (congrArg crossingCoverEquivLink (E.symm_apply_eq.mpr h0.symm)).trans retainedLinkHom_zero
  have hv : F (pathClass upperMeridian₃) = LinkGroup.u :=
    (congrArg crossingCoverEquivLink (E.symm_apply_eq.mpr h1.symm)).trans retainedLinkHom_one
  have hc : F capCrossingMeridian = LinkGroup.mJ⁻¹ :=
    (congrArg crossingCoverEquivLink (E.symm_apply_eq.mpr h2.symm)).trans retainedLinkHom_two
  have hd : F upperTwistWord = LinkGroup.c⁻¹ := by
    simp only [upperTwistWord, map_mul, map_inv, hu, hv, LinkGroup.c, pow_two]
    group
  have h0' := E.symm_apply_eq.mpr h0.symm
  have h1' := E.symm_apply_eq.mpr h1.symm
  have h2' := E.symm_apply_eq.mpr h2.symm
  have hJ := (crossingCoverPresentation_reads_peripheral E.symm.toMonoidHom h0' h1' h2').2.1
  refine ⟨F, γ, hu, hv, hc, hJ, ?_⟩
  rw [hγ, map_mul, map_mul, map_mul, map_inv, map_inv, hc, hd]
  simp only [inv_inv, LinkGroup.lD]

end ExoticS4.KnotBar.Satellite.FourPlat

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat
open private exists_compactAccess capAccess_homotopic conjPath_eq_of_access_homotopic
  from ExoticS4.Paper.Manifold.SatelliteSignedAnnulusMeridian
open MarkedSatellite.DrilledTube (longitudeWinding)
open private survivingBoundaryIncluded
  from ExoticS4.Paper.Manifold.FourPlatSurvivingPreferredParallel

/-- The height-zero compact-bar longitude has its preferred word in the signed satellite
amalgam, with the access induced by the based four-plat longitude
(X, lines 857–898, 947–961 and 1013–1014). -/
theorem exists_signedSatelliteAnnulusLongitude (p : ℕ) (hp : Odd p) :
    let S := exteriorTorusCover p hp
    ∃ (M : PeripheralMarkingOf S p (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹)
      (γ : Path S.base (meridionalAnnulus p hp (1, 0))),
      M.groupEquiv (pathGroupEquiv (PathGroup.conjPath γ (compactBarLongitude p hp))) =
        signedSatelliteLinkHom p LinkGroup.lD := by
  obtain ⟨E, δ, _, _, hJ, hL, hD⟩ := exists_capLinkEquiv_compactSurvivingLongitude
  obtain ⟨a, ha⟩ := exists_compactAccess (signedCapBasepointPath.symm.trans δ)
  let M := signedCapPeripheralMarking p hp E hJ hL
  refine ⟨M, (signedFromLinkAccess p hp a).trans (compactBarBoundaryBasePath p hp).symm, ?_⟩
  change signedCapGroupEquiv p hp E hJ hL
    (pathGroupEquiv (PathGroup.conjPath
      ((signedFromLinkAccess p hp a).trans (compactBarBoundaryBasePath p hp).symm)
      (compactBarLongitude p hp))) = _
  rw [compactBarLongitude_eq_boundarySlope, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
    MulEquiv.symm_apply_apply, PathGroup.map_pathClass, signedCapGroupEquiv_fromLink_conjPath,
    ← PathGroup.conjPath_trans, conjPath_eq_of_access_homotopic (capAccess_homotopic δ ha)]
  have hLoop : (knotBoundarySlope DrilledTube.longitudeWinding 1).map
      exteriorInComplement.continuous =
        (torusCurve DrilledTube.longitudeWinding 1).map survivingBoundaryIncluded.continuous :=
    Path.ext (funext fun _ ↦ rfl)
  rw [hLoop, hD]

end ExoticS4.KnotBar.Satellite.MarkedSatellite
