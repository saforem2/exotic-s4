import ExoticS4.Paper.Manifold.FourPlatSurvivingPreferredParallel
import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The surviving parallel on the four strands of the twist box

The positive imaginary displacement in straightened coordinates is homotopic
to the box transport of a point in each of the four punctured slices. The endpoint
paths retain the basing at both faces (X, lines 947–955 and 1034–1037).
-/

open Set Complex Topology
open scoped unitInterval
open OAI.AlgebraicTopology.VanKampen (restrictPath)

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private circlePoint innerParameter_sq_lt outerParameter_sq_lt innerParameter_continuous
  twistBoxHeight_continuous twistBoxPlane_inner twistBoxPlane_outer circlePoint_strand
  twistChart_embedding innerParameter_top
  from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private bottomLevelBase_eq from ExoticS4.Paper.Manifold.FourPlatPeripheral

/-- Whether the strand, indexed in order from the left at the upper face, belongs to the
rotating pair (X, lines 947–950 and 1034–1035). -/
def twistBoxIsInner (i : Fin 4) : Bool := i == 1 || i == 2

private def strandSide (i : Fin 4) : ℝ := if i.val < 2 then -1 else 1

private theorem side_sq (i : Fin 4) : strandSide i ^ 2 = 1 := by
  unfold strandSide
  split <;> norm_num

private def parameter (i : Fin 4) (h : TwistHeight) : ℝ :=
  if twistBoxIsInner i then innerParameter h else outerParameter h

private def radius (i : Fin 4) (h : TwistHeight) : ℝ :=
  if twistBoxIsInner i then innerRadius h else outerRadius h

private theorem radius_pos (i : Fin 4) (h : TwistHeight) : 0 < radius i h := by
  unfold radius
  split
  · exact innerRadius_pos h
  · exact outerRadius_pos h

private theorem radius_sq (i : Fin 4) (h : TwistHeight) :
    radius i h ^ 2 = 1 - parameter i h ^ 2 := by
  unfold radius parameter
  split
  · exact Real.sq_sqrt (sub_nonneg.mpr (innerParameter_sq_lt h).le)
  · exact Real.sq_sqrt (sub_nonneg.mpr (outerParameter_sq_lt h).le)

private theorem parameter_continuous (i : Fin 4) : Continuous (parameter i) := by
  unfold parameter
  split
  · exact innerParameter_continuous
  · unfold outerParameter
    fun_prop

private theorem radius_continuous (i : Fin 4) : Continuous (radius i) := by
  have he (h : TwistHeight) : radius i h = √(1 - parameter i h ^ 2) := by
    unfold radius parameter
    split <;> rfl
  rw [funext he]
  exact Real.continuous_sqrt.comp (continuous_const.sub ((parameter_continuous i).pow 2))

private theorem sideRadius_sq (i : Fin 4) (h : TwistHeight) :
    (strandSide i * radius i h) ^ 2 + parameter i h ^ 2 = 1 := by
  rw [mul_pow, side_sq, one_mul, radius_sq, sub_add_cancel]

/-- The downward core parameter on any of the four strands (X, lines 947–950
and 1034–1035). -/
def twistBoxStrandParameter (i : Fin 4) : C(I, Circle) where
  toFun t := circlePoint (strandSide i * radius i (twistBoxHeight t))
    (parameter i (twistBoxHeight t))
    (sideRadius_sq i (twistBoxHeight t))
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul ((radius_continuous i).comp twistBoxHeight_continuous)).prodMk
        ((parameter_continuous i).comp twistBoxHeight_continuous))).subtype_mk _

private theorem strandParameter_height (i : Fin 4) (t : I) :
    (strand (twistBoxStrandParameter i t)).2 = (twistBoxHeight t : ℝ) := by
  have hs : parameter i (twistBoxHeight t) = innerParameter (twistBoxHeight t) ∨
      parameter i (twistBoxHeight t) = outerParameter (twistBoxHeight t) := by
    unfold parameter
    split <;> simp
  exact congrArg Prod.snd (circlePoint_strand _ _ _ (sideRadius_sq i (twistBoxHeight t)) hs)

private def modelRadius (i : Fin 4) : ℝ := if twistBoxIsInner i then 1 / 2 else 1

private theorem modelRadius_pos (i : Fin 4) : 0 < modelRadius i := by
  unfold modelRadius
  split <;> norm_num

private def parallelPoint (i : Fin 4) : ↥((range boxModelPuncture)ᶜ) :=
  ⟨⟨strandSide i * (4 / 5) * modelRadius i, (3 / 5) * modelRadius i⟩, by
    rintro ⟨j, hj⟩
    have he := congrArg Complex.im hj
    have hp := modelRadius_pos i
    fin_cases j <;> norm_num [boxModelPuncture] at he <;> linarith⟩

private theorem parallelPoint_norm (i : Fin 4) : ‖(parallelPoint i : ℂ)‖ = modelRadius i := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (modelRadius_pos i).le, ← Complex.normSq_eq_norm_sq]
  simp only [parallelPoint, Complex.normSq_apply, ← sq, mul_pow, side_sq]
  ring

private def shiftedChord (i : Fin 4) (ε : ℝ) (p : I × I) : ℂ :=
  let r := radius i (twistBoxHeight p.2)
  ⟨strandSide i * (1 - (p.1 : ℝ) / 5) * r, (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * (3 / 5) * r⟩

private theorem shiftedChord_im_pos (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    0 < (shiftedChord i ε p).im := by
  by_cases ht : (p.1 : ℝ) = 0
  · simpa [shiftedChord, ht] using hε
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr p.1.property.2) hε.le)
      (mul_pos (mul_pos (lt_of_le_of_ne p.1.property.1 (Ne.symm ht)) (by norm_num))
        (radius_pos i _))

private theorem shiftedChord_continuous (i : Fin 4) (ε : ℝ) :
    Continuous (shiftedChord i ε) := by
  have hr : Continuous (fun p : I × I ↦ radius i (twistBoxHeight p.2)) :=
    (radius_continuous i).comp (twistBoxHeight_continuous.comp continuous_snd)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun p : I × I ↦
      (strandSide i * (1 - (p.1 : ℝ) / 5) * radius i (twistBoxHeight p.2),
        (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * (3 / 5) * radius i (twistBoxHeight p.2))) by
      fun_prop)

private def shiftedRadius (i : Fin 4) (ε : ℝ) (p : I × I) : ℝ :=
  √(radius i (twistBoxHeight p.2) ^ 2 + (1 - (p.1 : ℝ)) * ε ^ 2)

private theorem shiftedRadius_pos (i : Fin 4) (ε : ℝ) (p : I × I) :
    0 < shiftedRadius i ε p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (radius_pos i _))
    (mul_nonneg (sub_nonneg.mpr p.1.property.2) (sq_nonneg ε)))

private def shiftedCoordinate (i : Fin 4) (ε : ℝ) (p : I × I) : ℂ :=
  (shiftedRadius i ε p / ‖shiftedChord i ε p‖) • shiftedChord i ε p

private theorem shiftedCoordinate_im_pos (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    0 < (shiftedCoordinate i ε p).im := by
  have hi := shiftedChord_im_pos i ε hε p
  rw [shiftedCoordinate, Complex.smul_im]
  exact mul_pos (div_pos (shiftedRadius_pos i ε p) (hi.trans_le (Complex.im_le_norm _))) hi

private theorem shiftedCoordinate_norm (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    ‖shiftedCoordinate i ε p‖ = shiftedRadius i ε p := by
  have hn := (shiftedChord_im_pos i ε hε p).trans_le (Complex.im_le_norm _)
  rw [shiftedCoordinate, norm_smul, Real.norm_of_nonneg (div_nonneg (shiftedRadius_pos i ε p).le
    hn.le), div_mul_cancel₀ _ hn.ne']

private def shiftedBoxChart (i : Fin 4) (ε : ℝ) (hε : 0 < ε) : C(I × I, ℂ × ℝ) :=
  straightenCoordinates.toContinuousMap.comp
    ⟨fun p ↦ (shiftedCoordinate i ε p, parameter i (twistBoxHeight p.2)), by
      have hr : Continuous (fun p : I × I ↦ radius i (twistBoxHeight p.2)) :=
        (radius_continuous i).comp (twistBoxHeight_continuous.comp continuous_snd)
      have hw := shiftedChord_continuous i ε
      have hn (p : I × I) : ‖shiftedChord i ε p‖ ≠ 0 :=
        ((shiftedChord_im_pos i ε hε p).trans_le (Complex.im_le_norm _)).ne'
      refine Continuous.prodMk ?_
        ((parameter_continuous i).comp (twistBoxHeight_continuous.comp continuous_snd))
      unfold shiftedCoordinate shiftedRadius
      fun_prop (disch := exact hn _)⟩

private theorem shiftedBoxChart_height (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    (shiftedBoxChart i ε hε p).2 = (twistBoxHeight p.2 : ℝ) + 2 * (1 - (p.1 : ℝ)) * ε ^ 2 := by
  change 2 * normSq (shiftedCoordinate i ε p) - 1 + parameter i (twistBoxHeight p.2) / 2 = _
  rw [normSq_eq_norm_sq, shiftedCoordinate_norm i ε hε, shiftedRadius,
    Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp (shiftedRadius_pos i ε p)))]
  have hh := strandParameter_height i p.2
  change 2 * (strandSide i * radius i (twistBoxHeight p.2)) ^ 2 - 1 +
    parameter i (twistBoxHeight p.2) / 2 = _ at hh
  rw [mul_pow, side_sq, one_mul] at hh
  linarith

private theorem shiftedBoxChart_mem (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (p : I × I) :
    shiftedBoxChart i ε hε p ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · rw [← straightenCoordinates_circle z] at hz
    have h := straightenCoordinates.injective hz
    exact (shiftedCoordinate_im_pos i ε hε p).ne' (congrArg (fun q : ℂ × ℝ ↦ q.1.im) h).symm
  · have hp : 0 < (shiftedBoxChart i ε hε p).2 := by
      rw [shiftedBoxChart_height]
      linarith [(twistBoxHeight p.2).property.1,
        mul_nonneg (sub_nonneg.mpr p.1.property.2) (sq_nonneg ε)]
    exact hp.ne' (congrArg Prod.snd hz).symm

private def shiftedBoxSweep (i : Fin 4) (ε : ℝ) (hε : 0 < ε) : C(I × I, LinkComplement) :=
  chartIntoSphereComplement.comp
    ⟨fun p ↦ ⟨shiftedBoxChart i ε hε p, shiftedBoxChart_mem i ε hε p⟩,
      (shiftedBoxChart i ε hε).continuous.subtype_mk _⟩

private theorem shiftedCoordinate_endpoints (i : Fin 4) (ε : ℝ) (t : I)
    (s : I) (hs : s = 0 ∨ s = 1) :
    shiftedCoordinate i ε (s, t) = shiftedChord i ε (s, t) := by
  have hn : ‖shiftedChord i ε (s, t)‖ = shiftedRadius i ε (s, t) := by
    rw [shiftedRadius, ← Real.sqrt_sq (norm_nonneg (shiftedChord i ε (s, t))),
      ← normSq_eq_norm_sq]
    congr 1
    rcases hs with rfl | rfl <;>
      norm_num [shiftedChord, normSq_apply, ← sq, mul_pow, side_sq]; ring
  rw [shiftedCoordinate, hn, div_self (shiftedRadius_pos i ε _).ne', one_smul]

/-- On every strand the shifted parallel is homotopic to the transport of a fixed point in
the punctured box plane, with the two tracks at the ends retained
(X, lines 947–955 and 1034–1037). -/
def strandParallelBoxHomotopy (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    ((survivingParallel ε hm).comp (twistBoxStrandParameter i)).Homotopy
      (twistBoxComplement.comp ⟨fun t ↦ (t, parallelPoint i),
        continuous_id.prodMk continuous_const⟩) where
  toFun := shiftedBoxSweep i ε hε
  continuous_toFun := (shiftedBoxSweep i ε hε).continuous
  map_zero_left t := by
    apply Subtype.ext
    change chart (shiftedBoxChart i ε hε (0, t)) =
      (survivingParallel ε hm (twistBoxStrandParameter i t)).val
    rw [survivingParallel_apply]
    apply congrArg (chart ∘ straightenCoordinates)
    apply Prod.ext
    · change shiftedCoordinate i ε (0, t) = _
      rw [shiftedCoordinate_endpoints i ε t 0 (Or.inl rfl)]
      apply Complex.ext <;> simp [shiftedChord]; rfl
    · rfl
  map_one_left t := by
    apply Subtype.ext
    change chart (shiftedBoxChart i ε hε (1, t)) =
      chart (twistBoxPlane t (parallelPoint i), (twistBoxHeight t : ℝ))
    apply congrArg chart
    apply Prod.ext
    · change shiftedCoordinate i ε (1, t) * (turn (parameter i (twistBoxHeight t)) : ℂ) = _
      rw [shiftedCoordinate_endpoints i ε t 1 (Or.inr rfl)]
      by_cases hi : twistBoxIsInner i = true
      · rw [twistBoxPlane_inner t (by rw [parallelPoint_norm]; simp [modelRadius, hi])]
        rw [show parameter i (twistBoxHeight t) = innerParameter (twistBoxHeight t) by
          simp [parameter, hi]]
        change shiftedChord i ε (1, t) * (innerPhase (twistBoxHeight t) : ℂ) = _
        rw [Complex.real_smul, ← mul_assoc]
        congr 1
        apply Complex.ext <;>
          norm_num [shiftedChord, radius, hi, parallelPoint, modelRadius, Complex.mul_re,
            Complex.mul_im] <;> ring
      · rw [twistBoxPlane_outer t (by rw [parallelPoint_norm]; simp [modelRadius, hi])]
        have hl := turn_low ((outerParameter_bounds (twistBoxHeight t)).2.trans (by norm_num))
        simp only [parameter, hi, Bool.false_eq_true, ↓reduceIte, hl, Circle.coe_one, mul_one]
        apply Complex.ext <;>
          norm_num [shiftedChord, radius, hi, parallelPoint, modelRadius, Complex.smul_re,
            Complex.smul_im] <;> ring
    · rw [shiftedBoxChart_height]
      simp

private abbrev ModelPlane := ↥((range boxModelPuncture)ᶜ)

private theorem modelPoint_mem_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    z ∈ (range boxModelPuncture)ᶜ := by
  rintro ⟨i, hi⟩
  have he := congrArg Complex.im hi
  fin_cases i <;> norm_num [boxModelPuncture] at he <;> exact hz.ne' he.symm

private theorem segment_im (z w : ℂ) (t : I) :
    (Path.segment z w t).im = (1 - (t : ℝ)) * z.im + (t : ℝ) * w.im := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]

private theorem segment_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (t : I) :
    0 < (Path.segment z w t).im := by
  rw [segment_im]
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simpa only [← ht, sub_zero, one_mul, zero_mul, add_zero] using hz
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hz.le)
      (mul_pos ht hw)

private def positiveSegment (z w : ModelPlane) (hz : 0 < (z : ℂ).im) (hw : 0 < (w : ℂ).im) :
    Path z w :=
  restrictPath (Path.segment (z : ℂ) (w : ℂ)) _
    (fun t ↦ modelPoint_mem_of_im_pos (segment_im_pos hz hw t))

private theorem innerAnnularBase_val :
    (twistBoxInnerAnnularBase : ℂ) = (5 / 8 : ℝ) • Complex.I := by
  change ((5 / 8 : ℝ) • Complex.I) * ((1 : Circle) : ℂ) = _
  simp

private theorem annularBase_val : (twistBoxAnnularBase : ℂ) = (3 / 4 : ℝ) • Complex.I :=
  twistBoxAnnularSweep_eval_outer 0

private theorem parallelPoint_im_pos (i : Fin 4) : 0 < (parallelPoint i : ℂ).im :=
  mul_pos (by norm_num) (modelRadius_pos i)

private def innerAccess (i : Fin 4) : Path twistBoxInnerAnnularBase (parallelPoint i) :=
  positiveSegment _ _ (by rw [innerAnnularBase_val]; norm_num [Complex.smul_im])
    (parallelPoint_im_pos i)

private theorem innerAccess_norm (i : Fin 4) (hi : twistBoxIsInner i = true) (t : I) :
    ‖(innerAccess i t : ℂ)‖ ≤ 5 / 8 := by
  change ‖Path.segment (twistBoxInnerAnnularBase : ℂ) (parallelPoint i : ℂ) t‖ ≤ _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    Real.norm_of_nonneg t.property.1, parallelPoint_norm, innerAnnularBase_val]
  norm_num [norm_smul, modelRadius, hi]
  linarith [t.property.1]

private def imaginaryPoint : ModelPlane := ⟨Complex.I, modelPoint_mem_of_im_pos (by simp)⟩

private def outerAccess (i : Fin 4) : Path twistBoxAnnularBase (parallelPoint i) :=
  (positiveSegment _ imaginaryPoint (by rw [annularBase_val]; norm_num [Complex.smul_im])
    (by simp [imaginaryPoint])).trans
      (positiveSegment imaginaryPoint _ (by simp [imaginaryPoint]) (parallelPoint_im_pos i))

private theorem outerAccess_norm (i : Fin 4) (hi : twistBoxIsInner i ≠ true) (t : I) :
    3 / 4 ≤ ‖(outerAccess i t : ℂ)‖ := by
  simp only [outerAccess, Path.trans_apply]
  split_ifs with ht
  · let s : I := ⟨2 * (t : ℝ), by
      constructor <;> linarith [t.property.1]⟩
    refine le_trans ?_ (Complex.im_le_norm _)
    change 3 / 4 ≤ (Path.segment (twistBoxAnnularBase : ℂ) Complex.I s).im
    rw [segment_im, annularBase_val]
    simp only [Complex.smul_im, I_im, smul_eq_mul, mul_one]
    linarith [s.property.1]
  · let s : I := ⟨2 * (t : ℝ) - 1, by
      constructor <;> linarith [le_of_not_ge ht, t.property.2]⟩
    change 3 / 4 ≤ ‖Path.segment Complex.I (parallelPoint i : ℂ) s‖
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [← normSq_eq_norm_sq, normSq_apply, Path.segment_apply, AffineMap.lineMap_apply_module]
    simp only [Complex.add_re, Complex.smul_re, I_re, mul_zero, zero_add, Complex.add_im,
      Complex.smul_im, I_im, smul_eq_mul, mul_one, parallelPoint, modelRadius, hi,
      Bool.false_eq_true, ite_false]
    rw [← sq, ← sq, mul_pow, mul_pow, side_sq, one_mul]
    nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]

private def incomingAccess (i : Fin 4) : Path twistBoxAnnularBase (parallelPoint i) :=
  if twistBoxIsInner i then twistBoxIncomingBasing.trans (innerAccess i) else outerAccess i

private def outgoingAccess (i : Fin 4) : Path twistBoxAnnularBase (parallelPoint i) :=
  if twistBoxIsInner i then twistBoxOutgoingBasing.trans (innerAccess i) else outerAccess i

private theorem outgoingAccess_apply (i : Fin 4) (t : I) :
    (outgoingAccess i t : ℂ) = twistBoxEndpoint (incomingAccess i t : ℂ) := by
  by_cases hi : twistBoxIsInner i = true
  · simp only [outgoingAccess, incomingAccess, hi, ↓reduceIte, Path.trans_apply]
    split_ifs
    · exact twistBoxOutgoingBasing_apply _
    · exact (twistBoxEndpoint_fixes _ (Or.inl (innerAccess_norm i hi _))).symm
  · simp only [outgoingAccess, incomingAccess, hi]
    exact (twistBoxEndpoint_fixes _ (Or.inr (outerAccess_norm i hi t))).symm

private def boxReturn (i : Fin 4) : Path twistBoxAnnularBase twistBoxAnnularBase :=
  (outgoingAccess i).trans (incomingAccess i).symm

private theorem boxReturn_class (i : Fin 4) (hi : twistBoxIsInner i = true) :
    pathClass (boxReturn i) =
      (PathGroup.conjPath twistBoxIncomingBasing (pathClass twistBoxInnerBoundaryLoop)) ^ 2 := by
  rw [← map_pow, pow_two, ← pathClass_trans, PathGroup.conjPath_pathClass]
  apply pathClass_eq
  simp only [boxReturn, outgoingAccess, hi, ↓reduceIte]
  have H := twistBoxOutgoingBasing_homotopic.symm.hcomp (Path.Homotopic.refl (innerAccess i))
  refine ((H.hcomp (Path.Homotopic.refl (incomingAccess i).symm)).trans ?_)
  rw [← Path.Homotopic.Quotient.eq]
  simp only [incomingAccess, hi, ↓reduceIte, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (innerAccess i)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private theorem lowerTwistBoxRead_boxReturn (i : Fin 4) :
    lowerTwistBoxRead (pathClass (boxReturn i)) =
      if twistBoxIsInner i then upperTwistWord else 1 := by
  by_cases hi : twistBoxIsInner i = true
  · rw [ite_eq_left hi, boxReturn_class i hi, map_pow, twistBoxInnerBoundaryLoop_product,
      map_mul, map_mul]
    change ((lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxLeftDiskLoop)) *
      (lowerTwistBoxRead (withTwistBoxIncomingBasing twistBoxRightDiskLoop))) ^ 2 = upperTwistWord
    rw [lowerTwistBoxRead_middle.1, lowerTwistBoxRead_middle.2]
    simp only [upperTwistWord, pow_two]
    group
  · rw [ite_eq_right hi, boxReturn]
    simp only [incomingAccess, outgoingAccess, ite_eq_right hi]
    have he := pathClass_eq (Path.Homotopic.trans_symm (outerAccess i))
    rw [he, pathClass_refl, map_one]

private theorem incomingAtBottom_eq (i : Fin 4) :
    twistBoxStraightBottom (parallelPoint i) = twistBoxLevel 1 (parallelPoint i) := by
  apply Subtype.ext
  rw [twistBoxStraightBottom_apply]
  change chart (twistBoxRadial (twistBoxHeight 1) (parallelPoint i), 3 / 4) =
    chart (twistBoxPlane 1 (parallelPoint i), (twistBoxHeight 1 : ℝ))
  rw [twistBoxPlane_bottom,
    twistBoxEndpoint_fixes _ (by
      rw [parallelPoint_norm]
      unfold modelRadius
      split <;> norm_num)]
  norm_num [twistBoxHeight]

private theorem outgoingAtBottom (i : Fin 4) :
    ((incomingAccess i).map (twistBoxLevel 1).continuous).cast
        bottomLevelBase_eq (incomingAtBottom_eq i) =
      (outgoingAccess i).map twistBoxStraightBottom.continuous := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change chart (twistBoxPlane 1 ((incomingAccess i) t), (twistBoxHeight 1 : ℝ)) =
    (twistBoxStraightBottom ((outgoingAccess i) t)).val
  rw [twistBoxStraightBottom_apply]
  rw [twistBoxPlane_bottom, outgoingAccess_apply]
  norm_num [twistBoxHeight]

private theorem movingAccess (i : Fin 4) :
    Path.Homotopic (((incomingAccess i).map (twistBoxLevel 0).continuous).trans
      ((twistBoxLevelHomotopy.evalAt (parallelPoint i)).cast rfl (incomingAtBottom_eq i)))
      (peripheralBoxTrack.trans ((outgoingAccess i).map twistBoxStraightBottom.continuous)) := by
  have h := (Path.Homotopic.map_trans_evalAt twistBoxLevelHomotopy (incomingAccess i)).pathCast
    rfl (incomingAtBottom_eq i)
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ bottomLevelBase_eq,
    Path.cast_rfl_rfl, outgoingAtBottom] at h
  exact h

/-- The upper annular access to the shifted parallel on a strand, through the
positive imaginary part of the punctured slice (X, lines 947–950 and 1034–1035). -/
def strandParallelTopAccess (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path capTwistBase (survivingParallel ε hm (twistBoxStrandParameter i 0)) :=
  ((incomingAccess i).map (twistBoxLevel 0).continuous).trans
    ((strandParallelBoxHomotopy i ε hε hm).evalAt 0).symm

/-- The straight lower annular access to the same parallel,
with the endpoint track of the shift retained (X, lines 947–950 and 1034–1035). -/
def strandParallelBottomAccess (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path (twistBoxStraightBottom twistBoxAnnularBase)
      (survivingParallel ε hm (twistBoxStrandParameter i 1)) :=
  ((incomingAccess i).map twistBoxStraightBottom.continuous).trans
    (((strandParallelBoxHomotopy i ε hε hm).evalAt 1).cast rfl (incomingAtBottom_eq i)).symm

private theorem basedParallelBox_transport (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    (((strandParallelTopAccess i ε hε hm).trans
      (Path.id.map ((survivingParallel ε hm).comp (twistBoxStrandParameter i)).continuous)).trans
      (strandParallelBottomAccess i ε hε hm).symm).Homotopic
      (peripheralBoxTrack.trans ((boxReturn i).map twistBoxStraightBottom.continuous)) := by
  let H := strandParallelBoxHomotopy i ε hε hm
  let P := Path.id.map ((survivingParallel ε hm).comp (twistBoxStrandParameter i)).continuous
  have ht := (Path.Homotopic.map_trans_evalAt H Path.id).pathCast rfl (incomingAtBottom_eq i)
  change (P.trans ((H.evalAt 1).cast rfl (incomingAtBottom_eq i))).Homotopic
    ((H.evalAt 0).trans
      ((twistBoxLevelHomotopy.evalAt (parallelPoint i)).cast rfl (incomingAtBottom_eq i))) at ht
  have ha := movingAccess i
  rw [← Path.Homotopic.Quotient.eq] at ht ha ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at ht ha
  unfold strandParallelTopAccess strandParallelBottomAccess boxReturn
  simp only [Path.map_trans, Path.map_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  let top := Path.Homotopic.Quotient.mk ((incomingAccess i).map (twistBoxLevel 0).continuous)
  let bottom := Path.Homotopic.Quotient.mk
    ((incomingAccess i).map twistBoxStraightBottom.continuous)
  let shiftTop : Path.Homotopic.Quotient (survivingParallel ε hm (twistBoxStrandParameter i 0))
      (twistBoxLevel 0 (parallelPoint i)) :=
    Path.Homotopic.Quotient.mk (H.evalAt 0)
  let shiftBottom := Path.Homotopic.Quotient.mk
    ((H.evalAt 1).cast rfl (incomingAtBottom_eq i))
  let box := Path.Homotopic.Quotient.mk
    ((twistBoxLevelHomotopy.evalAt (parallelPoint i)).cast rfl (incomingAtBottom_eq i))
  let outer := Path.Homotopic.Quotient.mk peripheralBoxTrack
  let outgoing := Path.Homotopic.Quotient.mk
    ((outgoingAccess i).map twistBoxStraightBottom.continuous)
  change (top.trans shiftTop.symm).trans
    ((Path.Homotopic.Quotient.mk P).trans (shiftBottom.trans bottom.symm)) =
      outer.trans (outgoing.trans bottom.symm)
  change (Path.Homotopic.Quotient.mk P).trans shiftBottom = shiftTop.trans box at ht
  change top.trans box = outer.trans outgoing at ha
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk P), ht,
    Path.Homotopic.Quotient.trans_assoc top,
    ← Path.Homotopic.Quotient.trans_assoc shiftTop.symm,
    ← Path.Homotopic.Quotient.trans_assoc shiftTop.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc top, ha, Path.Homotopic.Quotient.trans_assoc]

/-- Descending the shifted parallel with the straight annular accesses contributes
`d = (u⁻¹ v)²` on each inner strand and the identity on each outer strand.
The return to the upper basepoint uses the reverse of `peripheralBoxTrack`
(X, lines 947–955 and 1034–1037). -/
theorem strandParallelBox_word (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    pathClass ((((strandParallelTopAccess i ε hε hm).trans
      (Path.id.map ((survivingParallel ε hm).comp (twistBoxStrandParameter i)).continuous)).trans
      (strandParallelBottomAccess i ε hε hm).symm).trans peripheralBoxTrack.symm) =
      (if twistBoxIsInner i then upperTwistWord else 1) := by
  rw [pathClass_eq ((basedParallelBox_transport i ε hε hm).hcomp
    (Path.Homotopic.refl peripheralBoxTrack.symm)), ← PathGroup.conjPath_pathClass,
    ← PathGroup.map_pathClass]
  exact lowerTwistBoxRead_boxReturn i

/-- The downward core parameter on strand 2 (X, lines 947–950 and 1034–1035). -/
abbrev leftInnerBoxParameter := twistBoxStrandParameter 1

/-- The shifted comparison point for strand 2 (X, lines 947–950). -/
abbrev leftInnerParallelPoint := parallelPoint 1

/-- The box homotopy on strand 2 (X, lines 947–955 and 1034–1037). -/
abbrev leftInnerParallelBoxHomotopy := strandParallelBoxHomotopy 1

/-- The upper access for the parallel on strand 2 (X, lines 947–950 and 1034–1035). -/
abbrev leftInnerParallelTopAccess := strandParallelTopAccess 1

/-- The lower access for the parallel on strand 2 (X, lines 947–950 and 1034–1035). -/
abbrev leftInnerParallelBottomAccess := strandParallelBottomAccess 1

/-- The shifted segment on strand 2 and the box transport agree with both endpoint tracks
(X, lines 947–955 and 1034–1037). -/
theorem leftInnerParallelBox_transport (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let H := leftInnerParallelBoxHomotopy ε hε hm
    ((Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous).trans
      (H.evalAt 1)).Homotopic
      ((H.evalAt 0).trans (twistBoxLevelHomotopy.evalAt leftInnerParallelPoint)) :=
  Path.Homotopic.map_trans_evalAt (leftInnerParallelBoxHomotopy ε hε hm) Path.id

/-- Descent along strand 2 contributes the positive twist word
(X, lines 947–955 and 1034–1037). -/
theorem leftInnerParallelBox_word (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    pathClass ((((leftInnerParallelTopAccess ε hε hm).trans
      (Path.id.map ((survivingParallel ε hm).comp leftInnerBoxParameter).continuous)).trans
      (leftInnerParallelBottomAccess ε hε hm).symm).trans peripheralBoxTrack.symm) =
      upperTwistWord :=
  strandParallelBox_word 1 ε hε hm

private def upperRegion : Set (ℂ × ℝ) :=
  {q | 0 < q.1.im ∧ 1 ≤ q.2}

private theorem upperRegion_subset : upperRegion ⊆ ChartLinkComplement := by
  rintro q ⟨him, hh⟩ (⟨z, hz⟩ | ⟨z, hz⟩)
  · have hheight : (1 : ℝ) ≤ (strand z).2 := (congrArg Prod.snd hz).symm ▸ hh
    have hs : (z : ℂ).im ≤ 1 / 4 := by
      have hc : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
      change 1 ≤ 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 at hheight
      by_contra! h
      nlinarith [mul_pos (by linarith : 0 < (z : ℂ).im) (sub_pos.mpr h)]
    have he := congrArg Complex.im (congrArg Prod.fst hz)
    simp [strand, turn_low hs] at he
    exact him.ne' he.symm
  · have he : (0 : ℝ) = q.2 := congrArg Prod.snd hz
    linarith

private def upperRegionInSphere : C(upperRegion, LinkComplement) :=
  chartIntoSphereComplement.comp
    ⟨fun q ↦ ⟨q.val, upperRegion_subset q.property⟩, continuous_subtypeVal.subtype_mk _⟩

private theorem upperRegionInSphere_embedding : IsEmbedding upperRegionInSphere := by
  apply (IsEmbedding.of_comp_iff (g := Subtype.val) IsEmbedding.subtypeVal).mp
  exact twistChart_embedding.isEmbedding.comp IsEmbedding.subtypeVal

private theorem upperRegionInSphere_convex : Convex ℝ upperRegion := by
  exact ((convex_Ioi (0 : ℝ)).linear_preimage
    (Complex.imCLM.toLinearMap.comp (LinearMap.fst ℝ ℂ ℝ))).inter
    ((convex_Ici (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℝ))

private theorem upperRegion_loop_null {x : LinkComplement} (γ : Path x x)
    (hγ : ∀ t, γ t ∈ Set.range upperRegionInSphere) :
    γ.Homotopic (Path.refl x) := by
  have : ContractibleSpace upperRegion :=
    upperRegionInSphere_convex.contractibleSpace ⟨(Complex.I, 1), by simp [upperRegion]⟩
  let e := upperRegionInSphere_embedding.toHomeomorph
  have hx : x ∈ Set.range upperRegionInSphere := by simpa only [Path.source] using hγ 0
  let p := restrictPath γ _ hγ
  let δ := p.map e.symm.continuous
  have hδ := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map upperRegionInSphere
  have he : ∀ t, upperRegionInSphere (δ t) = γ t := fun t ↦
    congrArg Subtype.val (e.apply_symm_apply (p t))
  have hx' : upperRegionInSphere (e.symm ⟨x, hx⟩) = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hδ' := hδ.pathCast hx'.symm hx'.symm
  have hp : (δ.map upperRegionInSphere.continuous).cast hx'.symm hx'.symm = γ :=
    Path.ext (funext he)
  have hq : ((Path.refl (e.symm ⟨x, hx⟩)).map upperRegionInSphere.continuous).cast
      hx'.symm hx'.symm = Path.refl x := Path.ext (funext fun _ ↦ hx')
  rwa [hp, hq] at hδ'

private theorem incomingAccess_im_pos (i : Fin 4) (t : I) :
    0 < (incomingAccess i t : ℂ).im := by
  by_cases hi : twistBoxIsInner i = true
  · simp only [incomingAccess, hi, ↓reduceIte, Path.trans_apply]
    split_ifs
    · rename_i ht
      let s : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1]⟩
      change 0 < (twistBoxIncomingBasing s : ℂ).im
      rw [twistBoxIncomingBasing_apply]
      simp only [Complex.smul_im, I_im, smul_eq_mul, mul_one]
      linarith [s.property.2]
    · exact segment_im_pos (by rw [innerAnnularBase_val]; norm_num [Complex.smul_im])
        (parallelPoint_im_pos i) _
  · simp only [incomingAccess, ite_eq_right hi, outerAccess, Path.trans_apply]
    split_ifs
    · exact segment_im_pos (by rw [annularBase_val]; norm_num [Complex.smul_im])
        (by simp [imaginaryPoint]) _
    · exact segment_im_pos (by simp [imaginaryPoint]) (parallelPoint_im_pos i) _

set_option backward.isDefEq.respectTransparency false in
private theorem topAccess_in_upperRegion (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) (t : I) :
    strandParallelTopAccess i ε hε hm t ∈ Set.range upperRegionInSphere := by
  unfold strandParallelTopAccess
  rw [Path.trans_apply]
  split_ifs
  · rename_i ht
    let s : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.property.1]⟩
    let z := incomingAccess i s
    have hq : (twistBoxPlane 0 (z : ℂ), (twistBoxHeight 0 : ℝ)) ∈ upperRegion := by
      refine ⟨?_, by norm_num [twistBoxHeight]⟩
      rw [twistBoxPlane_top]
      obtain ⟨r, hr, hp⟩ := twistBoxRadial_pos_smul (twistBoxHeight 0) (z : ℂ)
      rw [hp, Complex.smul_im, smul_eq_mul]
      exact mul_pos hr (incomingAccess_im_pos i s)
    exact ⟨⟨_, hq⟩, rfl⟩
  · rename_i ht
    let s : I := unitInterval.symm ⟨2 * (t : ℝ) - 1, by
      constructor <;> linarith [le_of_not_ge ht, t.property.2]⟩
    have hq : shiftedBoxChart i ε hε (s, 0) ∈ upperRegion := by
      refine ⟨?_, ?_⟩
      · change 0 < (shiftedCoordinate i ε (s, 0) *
          (turn (parameter i (twistBoxHeight 0)) : ℂ)).im
        have hp : parameter i (twistBoxHeight 0) ≤ 1 / 4 := by
          unfold parameter
          split
          · exact innerParameter_top.le
          · exact (outerParameter_bounds _).2.trans (by norm_num)
        rw [turn_low hp, Circle.coe_one, mul_one]
        exact shiftedCoordinate_im_pos i ε hε _
      · rw [shiftedBoxChart_height]
        norm_num [twistBoxHeight]
        exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr s.property.2)) (sq_nonneg ε)
    exact ⟨⟨_, hq⟩, rfl⟩

/-- The outer strand at the chosen upper cap (X, lines 947–950). -/
abbrev upperOuterStrand (right : Bool) : Fin 4 := if right then 3 else 0

/-- The inner strand at the chosen upper cap (X, lines 947–950). -/
abbrev upperInnerStrand (right : Bool) : Fin 4 := if right then 2 else 1

private def upperCapOrdinate (t : I) : ℝ := (t : ℝ) / 4

private theorem upperCapOrdinate_nonneg (t : I) : 0 ≤ upperCapOrdinate t :=
  div_nonneg t.property.1 (by norm_num)

private theorem upperCapOrdinate_le (t : I) : upperCapOrdinate t ≤ 1 / 4 := by
  unfold upperCapOrdinate
  linarith [t.property.2]

private theorem upperCapOrdinate_sq_le (t : I) : upperCapOrdinate t ^ 2 ≤ 1 := by
  simpa using (sq_le_sq₀ (upperCapOrdinate_nonneg t) zero_le_one).mpr
    ((upperCapOrdinate_le t).trans (by norm_num))

/-- The upper cap on either side of the box from the outer strand to the inner strand
(X, lines 947–950 and 1034–1035). -/
def upperCapParameter (right : Bool) : C(I, Circle) where
  toFun t := circlePoint
    (strandSide (upperOuterStrand right) * √(1 - upperCapOrdinate t ^ 2)) (upperCapOrdinate t) (by
      rw [mul_pow, side_sq, one_mul, Real.sq_sqrt (sub_nonneg.mpr (upperCapOrdinate_sq_le t)),
        sub_add_cancel])
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : I ↦
        (strandSide (upperOuterStrand right) * √(1 - upperCapOrdinate t ^ 2),
          upperCapOrdinate t)) by
        unfold upperCapOrdinate
        fun_prop)).subtype_mk _

/-- The source of the upper cap is on the outer strand (X, lines 947–950). -/
theorem upperCapParameter_zero (right : Bool) :
    upperCapParameter right 0 = twistBoxStrandParameter (upperOuterStrand right) 0 := by
  have ho : outerParameter (twistBoxHeight 0) = 0 := by norm_num [outerParameter, twistBoxHeight]
  apply Subtype.ext
  change (⟨strandSide (upperOuterStrand right) * √(1 - upperCapOrdinate 0 ^ 2),
      upperCapOrdinate 0⟩ : ℂ) =
    ⟨strandSide (upperOuterStrand right) * radius (upperOuterStrand right) (twistBoxHeight 0),
      parameter (upperOuterStrand right) (twistBoxHeight 0)⟩
  cases right <;>
    norm_num [upperCapOrdinate, parameter, radius, outerRadius, ho, upperOuterStrand,
      twistBoxIsInner]

/-- The target of the upper cap is on the inner strand (X, lines 947–950). -/
theorem upperCapParameter_one (right : Bool) :
    upperCapParameter right 1 = twistBoxStrandParameter (upperInnerStrand right) 0 := by
  apply Subtype.ext
  change (⟨strandSide (upperOuterStrand right) * √(1 - upperCapOrdinate 1 ^ 2),
      upperCapOrdinate 1⟩ : ℂ) =
    ⟨strandSide (upperInnerStrand right) * radius (upperInnerStrand right) (twistBoxHeight 0),
      parameter (upperInnerStrand right) (twistBoxHeight 0)⟩
  cases right <;>
    norm_num [upperCapOrdinate, parameter, radius, innerRadius, innerParameter_top,
      upperOuterStrand, upperInnerStrand, strandSide, twistBoxIsInner]

private theorem upperCapParallel_in_upperRegion (right : Bool) (ε : ℝ) (hε : 0 < ε) (t : I) :
    survivingParallelChart (ε, upperCapParameter right t) ∈ upperRegion := by
  let s := upperCapOrdinate t
  let x := strandSide (upperOuterStrand right) * √(1 - s ^ 2)
  have hx : x ^ 2 = 1 - s ^ 2 := by
    rw [show x = strandSide (upperOuterStrand right) * √(1 - s ^ 2) from rfl,
      mul_pow, side_sq, one_mul, Real.sq_sqrt (sub_nonneg.mpr (upperCapOrdinate_sq_le t))]
  have hs : s ≤ 1 / 4 := upperCapOrdinate_le t
  have h₀ : 0 ≤ s := upperCapOrdinate_nonneg t
  change straightenCoordinates ((x : ℂ) + (ε : ℂ) * Complex.I, s) ∈ upperRegion
  constructor
  · change 0 < (((x : ℂ) + (ε : ℂ) * Complex.I) * (turn s : ℂ)).im
    simpa [turn_low hs] using hε
  · change 1 ≤ 2 * normSq ((x : ℂ) + (ε : ℂ) * Complex.I) - 1 + s / 2
    simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, zero_add, mul_one, ← sq]
    nlinarith [hx, mul_nonneg h₀ (sub_nonneg.mpr hs), sq_nonneg ε]

/-- The shifted upper cap, based at the upper annular point by the same strand accesses
used in `strandParallelBox_word`, represents the identity on either side
(X, lines 947–950 and 1034–1035). -/
theorem upperCapParallel_word (right : Bool) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let F := survivingParallel ε hm
    let P := (Path.id.map (F.comp (upperCapParameter right)).continuous).cast
      (congrArg F (upperCapParameter_zero right)).symm
      (congrArg F (upperCapParameter_one right)).symm
    pathClass (((strandParallelTopAccess (upperOuterStrand right) ε hε hm).trans P).trans
      (strandParallelTopAccess (upperInnerStrand right) ε hε hm).symm) = 1 := by
  dsimp only
  rw [← pathClass_refl]
  apply pathClass_eq
  apply upperRegion_loop_null
  intro t
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact topAccess_in_upperRegion _ ε hε hm _
  · exact ⟨⟨_, upperCapParallel_in_upperRegion right ε hε _⟩, rfl⟩
  · exact topAccess_in_upperRegion _ ε hε hm _

end ExoticS4.KnotBar.Satellite.FourPlat
