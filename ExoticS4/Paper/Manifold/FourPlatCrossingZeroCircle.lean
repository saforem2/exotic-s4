import ExoticS4.Paper.Manifold.FourPlatCrossingCircleSubdivision
import ExoticS4.Paper.Manifold.PathSquare

/-!
# The crossing circle based at the original outside marking

The counterclockwise circle with radius `13 / 12` about `-1` starts at the original
outside marking in the common zero plane. Its image in either round half is
homotopic to the physical cutoff circle with an explicit change of basepoint.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The height of the common horizontal plane (X, lines 947–955). -/
def crossingZeroHeight : Height := ⟨0, by norm_num⟩

private def overlapCircuitFamily : C(Height × Circle, crossingOverlap) where
  toFun q := ⟨⟨(crossingCirclePoint q.2, q.1.val), by
    rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · exact crossingCirclePoint_not_mem q.1 q.2 ⟨z, hz⟩
    · have he : (z : ℂ) - 1 = crossingCirclePoint q.2 := congrArg Prod.fst hz
      have hn : ‖crossingCirclePoint q.2 + 1‖ = 1 := by
        rw [← he, sub_add_cancel, Circle.norm_coe]
      rw [norm_crossingCirclePoint_add_one] at hn
      norm_num at hn⟩, by
    change |q.1.val| < 1 / 12 ∧ ‖crossingCirclePoint q.2 + 1‖ ≠ 1
    rw [abs_lt, norm_crossingCirclePoint_add_one]
    exact ⟨⟨by linarith [q.1.property.1], q.1.property.2⟩, by norm_num⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((crossingCircleMap crossingZeroHeight).continuous.subtypeVal.comp continuous_snd).prodMk
      (continuous_subtypeVal.comp continuous_fst)

/-- The original outside marking, viewed as a point of the overlap
(X l.947–955 and 1034–1039). -/
def outsideCrossingMark : crossingOverlap := overlapCircuitFamily (crossingZeroHeight, 1)

@[simp]
theorem outsideCrossingMark_val : outsideCrossingMark.val = crossingMark false := by
  apply Subtype.ext
  change (crossingCirclePoint 1, (0 : ℝ)) = ((13 / 12 : ℝ) • Complex.I - 1, 0)
  congr 1
  simp only [crossingCirclePoint, Circle.coe_one, mul_one, Complex.real_smul]
  ring

/-- The counterclockwise push-off of the crossing circle at height zero in the
original overlap, based at `crossingMark false` (X l.947–955 and 1034–1039). -/
def outsideOverlapCircuit : Path outsideCrossingMark outsideCrossingMark :=
  Circle.expLoop.map (overlapCircuitFamily.continuous.comp
    (continuous_const.prodMk continuous_id) :
    Continuous (fun z : Circle ↦ overlapCircuitFamily (crossingZeroHeight, z)))

/-- The original positive circuit in the common zero plane
(X l.947–955 and 1034–1039). -/
def outsideZeroCircuit : Path (overlapProjectionZero outsideCrossingMark)
    (overlapProjectionZero outsideCrossingMark) :=
  outsideOverlapCircuit.map overlapProjectionZero.continuous

/-- In the height-zero plane, band straightening fixes every point (X, lines 947–955). -/
theorem bandStraighten_zero_height (w : ℂ) :
    (bandStraighten (crossingZeroHeight, w)).2 = w := by
  let s (l r a x : ℝ) := x + (a - a) * max 0 (min ((x - l) / (a - l)) ((r - x) / (r - a)))
  change ((s (7 / 4) 2 (1 + outer crossingZeroHeight) (s 1 (7 / 4) (1 + inner crossingZeroHeight)
    (s (1 / 4) 1 (1 - inner crossingZeroHeight) (s (1 / 10) (1 / 4)
      (1 - outer crossingZeroHeight) ‖w + 1‖)))) / ‖w + 1‖) • (w + 1) - 1 = w
  simp only [s, sub_self, zero_mul, add_zero]
  by_cases hz : w + 1 = 0
  · simp only [hz, norm_zero, div_zero, zero_smul, zero_sub]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  · rw [div_self (norm_ne_zero_iff.mpr hz), one_smul, add_sub_cancel_right]

/-- Every point of the circuit is on the physical radius-`13 / 12` circle in the
outside part of the punctured zero plane (X l.947–955 and 1034–1039). -/
theorem outsideZeroCircuit_coordinates (t : I) :
    (outsideZeroCircuit t).val = crossingCirclePoint (Circle.expLoop t) :=
  bandStraighten_zero_height _

theorem outsideZeroCircuit_outside (t : I) : 1 < ‖(outsideZeroCircuit t).val + 1‖ := by
  rw [outsideZeroCircuit_coordinates, norm_crossingCirclePoint_add_one]
  norm_num

/-- The round image uses the actual overlap inclusion transported to the chosen
cutoff, with the original marking at time zero (X l.947–955 and 1034–1039). -/
theorem outsideZeroCircuit_round_apply (b : Bool) (t : I) :
    zeroToRoundHalf b (outsideZeroCircuit t) =
      heightHalfRound b (cutoffOverlap b (outsideOverlapCircuit t)) :=
  (ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) (outsideOverlapCircuit t)).symm

private def circuitHeight (b : Bool) (t : I) : Height :=
  ⟨t.val * (cutoffHeight b).val,
    by
      simpa [crossingZeroHeight, smul_eq_mul] using convex_Ioo (-1 / 12 : ℝ) (1 / 12)
        crossingZeroHeight.property (cutoffHeight b).property
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

private theorem circuitHeight_zero (b : Bool) : circuitHeight b 0 = crossingZeroHeight :=
  Subtype.ext (zero_mul _)

private theorem circuitHeight_one (b : Bool) : circuitHeight b 1 = cutoffHeight b :=
  Subtype.ext (one_mul _)

private def circuitSquare (b : Bool) : C(I × I, roundHalf b) := by
  have hh : Continuous (circuitHeight b) := (continuous_subtypeVal.mul_const _).subtype_mk _
  let f : C(I × I, Height × Circle) :=
    ⟨fun p ↦ (circuitHeight b p.2, Circle.expLoop p.1),
      (hh.comp continuous_snd).prodMk (Circle.expLoop.continuous.comp continuous_fst)⟩
  exact (zeroToRoundHalf b).comp (overlapProjectionZero.comp (overlapCircuitFamily.comp f))

/-- The physical crossing circle at the actual cutoff, expressed in the round half
by angular untwisting (X l.947–955 and 1034–1039). -/
def cutoffCrossingCircle (b : Bool) :
    Path (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
        (crossingCircleMap (cutoffHeight b) 1))
      (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
        (crossingCircleMap (cutoffHeight b) 1)) :=
  (crossingCircleUntwisted (cutoffHeight b)).map
    (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)).continuous

/-- The terminal circle is the actual native slice inclusion in round coordinates
(X l.947–955 and 1034–1039). -/
theorem cutoffCrossingCircle_apply (b : Bool) (t : I) :
    cutoffCrossingCircle b t = heightHalfRound b
      (nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b)
        (crossingCircleSlice (cutoffHeight b) t)) :=
  (heightHalfRound_nativeSliceInclusion b (cutoffHeight b) (cutoffHeight_le b)
    (crossingCircleSlice (cutoffHeight b) t)).symm

private theorem circuitSquare_cutoff (b : Bool) (s : I) :
    circuitSquare b (s, 1) = cutoffCrossingCircle b s := by
  change zeroToRoundHalf b (overlapProjectionZero
    (overlapCircuitFamily (circuitHeight b 1, Circle.expLoop s))) = _
  rw [circuitHeight_one]
  have he : overlapProjectionZero (overlapCircuitFamily (cutoffHeight b, Circle.expLoop s)) =
      bandSliceToZero (cutoffHeight b) (crossingCircleSlice (cutoffHeight b) s) :=
    Subtype.ext rfl
  rw [he]
  change roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
    (slicePlanarAuto (cutoffHeight b) ((bandSliceToZero (cutoffHeight b)).symm
      (bandSliceToZero (cutoffHeight b) (crossingCircleSlice (cutoffHeight b) s)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The basepoint follows the top of the original radius-`13 / 12` circle from
height zero to the cutoff, projected through the common plane into the round half
(X l.947–955 and 1034–1039). -/
def outsideCircuitCutoffTrace (b : Bool) : Path
    (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))
    (roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
      (crossingCircleMap (cutoffHeight b) 1)) where
  toFun t := circuitSquare b (0, t)
  continuous_toFun := (circuitSquare b).continuous.comp
    (continuous_const.prodMk continuous_id)
  source' := by
    change zeroToRoundHalf b (overlapProjectionZero
      (overlapCircuitFamily (circuitHeight b 0, Circle.expLoop 0))) = _
    rw [circuitHeight_zero, Circle.expLoop.source]
    rfl
  target' := (circuitSquare_cutoff b 0).trans (cutoffCrossingCircle b).source

/-- The cutoff image of a point on the upward exterior radius is in the positive
transverse piece (X, lines 947–955 and 1034–1039). -/
theorem zeroToRoundHalf_exterior_radius_mem (b : Bool) (z : ZeroSlice) {r : ℝ}
    (hr : 1 < r) (hz : z.val = r • Complex.I - 1) :
    zeroToRoundHalf b z ∈ roundCover b true := by
  let h := cutoffHeight b
  obtain ⟨s, hs, he⟩ := bandStraighten_symm_outside_vertical h r hr
  let x := (bandSliceToZero h).symm z
  have hx : x.val = s • Complex.I - 1 := by
    change (bandStraighten.symm (h, z.val)).2 = _
    rw [hz, he]
  have hfix : slicePlanarAuto h x = x := by
    apply Subtype.ext
    change slicePlanarHomeo h.val x.val = x.val
    rw [slicePlanarHomeo_apply]
    apply congrArg Prod.fst (planarize_slice_fixed x.val h.val (Or.inr ?_))
    rw [hx, Complex.normSq_apply]
    simp [Complex.real_smul]
    nlinarith [h.property.2, sq_nonneg s]
  change 0 < (roundSliceLevel b h (cutoffHeight_le b) (slicePlanarAuto h x)).val.1 +
    roundGap (roundSliceLevel b h (cutoffHeight_le b) (slicePlanarAuto h x)).val.2
  rw [hfix]
  apply add_pos_of_pos_of_nonneg _ (abs_nonneg _)
  change 0 < x.val.im
  simpa [hx, Complex.real_smul] using (zero_lt_one.trans hs)

/-- The basepoint trace of the outside circuit stays in the positive transverse piece
of either round half (X, lines 947–955 and 1034–1039). -/
theorem outsideCircuitCutoffTrace_mem (b : Bool) (t : I) :
    outsideCircuitCutoffTrace b t ∈ roundCover b true := by
  change zeroToRoundHalf b (overlapProjectionZero
    (overlapCircuitFamily (circuitHeight b t, Circle.expLoop 0))) ∈ roundCover b true
  rw [Circle.expLoop.source]
  obtain ⟨s, hs, he⟩ := bandStraighten_outside_vertical (circuitHeight b t) (13 / 12) (by norm_num)
  apply zeroToRoundHalf_exterior_radius_mem b _ hs
  change (bandStraighten (circuitHeight b t, crossingCirclePoint 1)).2 = _
  have h : crossingCirclePoint 1 = (13 / 12 : ℝ) • Complex.I - 1 := by
    simp [crossingCirclePoint, Complex.real_smul]
    ring
  rwa [h]

/-- In either round half, the original outside circuit is based-homotopic to the
physical cutoff circle whiskered by the explicit trace of its top point
(X l.947–955 and 1034–1039). -/
theorem outsideZeroCircuit_round_homotopic (b : Bool) :
    (outsideZeroCircuit.map (zeroToRoundHalf b).continuous).Homotopic
      (((outsideCircuitCutoffTrace b).trans (cutoffCrossingCircle b)).trans
        (outsideCircuitCutoffTrace b).symm) := by
  have hh := homotopic_of_square (circuitSquare b)
    (outsideZeroCircuit.map (zeroToRoundHalf b).continuous)
    (outsideCircuitCutoffTrace b) (outsideCircuitCutoffTrace b)
    (cutoffCrossingCircle b) (fun s ↦ ?_) (fun t ↦ ?_) (fun _ ↦ rfl)
    (fun s ↦ (circuitSquare_cutoff b s).symm)
  · rw [← Path.Homotopic.Quotient.eq] at hh ⊢
    simp only [Path.Homotopic.Quotient.mk_trans] at hh
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [← hh, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  · change zeroToRoundHalf b (overlapProjectionZero
      (overlapCircuitFamily (crossingZeroHeight, Circle.expLoop s))) = zeroToRoundHalf b
        (overlapProjectionZero (overlapCircuitFamily (circuitHeight b 0, Circle.expLoop s)))
    rw [circuitHeight_zero]
  · change zeroToRoundHalf b (overlapProjectionZero
      (overlapCircuitFamily (circuitHeight b t, Circle.expLoop 0))) = zeroToRoundHalf b
        (overlapProjectionZero (overlapCircuitFamily (circuitHeight b t, Circle.expLoop 1)))
    rw [Circle.expLoop.source, Circle.expLoop.target]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
