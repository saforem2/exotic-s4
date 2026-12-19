import ExoticS4.Paper.Manifold.FourPlatCrossingCoverMarking
import ExoticS4.Paper.Manifold.FourPlatLowerCaps

/-!
# The crossing cover's meridian paths

The upper and lower normal semicircles run between the two markings of the
crossing collar. Their concatenation gives the same based crossing meridian
as the peripheral torus (X l.947–955, l.1037–1039).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

private def normalPlot (u : Circle) : ℂ × ℝ :=
  ((1 - (u : ℂ).re / 12) • Complex.I - 1, (u : ℂ).im / 12)

private theorem normalPlot_sphere (u : Circle) :
    chart (normalPlot u) = (crossingPeripheralTorus (u, 1)).val := by
  change chart (normalPlot u) = chart (crossingNormalCoord 1 (u, 1))
  simp only [normalPlot, crossingNormalCoord, one_mul, Circle.coe_one, mul_one]

private theorem normalPlot_mem (u : Circle) : normalPlot u ∈ ChartLinkComplement := by
  intro hu
  apply (crossingPeripheralTorus (u, 1)).property
  rw [← normalPlot_sphere]
  rcases hu with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact mem_iUnion_of_mem 0 ⟨z, congrArg chart hz⟩
  · exact mem_iUnion_of_mem 1 ⟨z, congrArg chart hz⟩

private def normalPlotLoop : C(Circle, ChartLinkComplement) :=
  ⟨fun u ↦ ⟨normalPlot u, normalPlot_mem u⟩, (show Continuous normalPlot from by
    unfold normalPlot
    fun_prop).subtype_mk normalPlot_mem⟩

private theorem normalPlotLoop_one : normalPlotLoop 1 = crossingMark true := by
  apply Subtype.ext
  change ((1 - (1 : ℂ).re / 12) • Complex.I - 1, (1 : ℂ).im / 12) =
    ((11 / 12 : ℝ) • Complex.I - 1, 0)
  norm_num

private theorem normalPlotLoop_neg_one : normalPlotLoop (-1) = crossingMark false := by
  apply Subtype.ext
  change ((1 - (-1 : ℂ).re / 12) • Complex.I - 1, (-1 : ℂ).im / 12) =
    ((13 / 12 : ℝ) • Complex.I - 1, 0)
  norm_num

/-- The directed normal semicircle in the upper crossing region (X l.947–955). -/
def crossingUpperArc : Path (crossingMark true) (crossingMark false) :=
  (twistBoxLeftHalfCircle.map normalPlotLoop.continuous).cast
    normalPlotLoop_one.symm normalPlotLoop_neg_one.symm

/-- The return normal semicircle in the lower crossing region (X l.947–955). -/
def crossingLowerArc : Path (crossingMark false) (crossingMark true) :=
  (twistBoxRightHalfCircle.map normalPlotLoop.continuous).cast
    normalPlotLoop_neg_one.symm normalPlotLoop_one.symm

private theorem crossingMark_overlap (b : Bool) : crossingMark b ∈ crossingOverlap := by
  cases b
  · change |(0 : ℝ)| < 1 / 12 ∧ ‖((13 / 12 : ℝ) • Complex.I - 1) + 1‖ ≠ 1
    norm_num [norm_smul, Complex.norm_I]
  · change |(0 : ℝ)| < 1 / 12 ∧ ‖((11 / 12 : ℝ) • Complex.I - 1) + 1‖ ≠ 1
    norm_num [norm_smul, Complex.norm_I]

/-- The upper semicircle stays in the upper member of the crossing cover
(X l.947–955). -/
theorem crossingUpperArc_mem (t : I) : crossingUpperArc t ∈ crossingUpper := by
  by_cases ht : t = 0
  · rw [ht, crossingUpperArc.source]
    exact Or.inr (crossingMark_overlap true)
  by_cases hs : t = 1
  · rw [hs, crossingUpperArc.target]
    exact Or.inr (crossingMark_overlap false)
  apply Or.inl
  change 0 < (Circle.exp (Real.pi * (t : ℝ)) : ℂ).im / 12
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos
    (lt_of_le_of_ne t.property.1 (fun e ↦ ht (Subtype.ext e.symm))))
    (mul_lt_of_lt_one_right Real.pi_pos
      (lt_of_le_of_ne t.property.2 (fun e ↦ hs (Subtype.ext e))))) (by norm_num)

/-- The lower semicircle stays in the lower member of the crossing cover
(X l.947–955). -/
theorem crossingLowerArc_mem (t : I) : crossingLowerArc t ∈ crossingLower := by
  by_cases ht : t = 0
  · rw [ht, crossingLowerArc.source]
    exact Or.inr (crossingMark_overlap false)
  by_cases hs : t = 1
  · rw [hs, crossingLowerArc.target]
    exact Or.inr (crossingMark_overlap true)
  apply Or.inl
  change (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im / 12 < 0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
  have ht₀ : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun e ↦ ht (Subtype.ext e.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ hs (Subtype.ext e))
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht₀)
      (mul_lt_of_lt_one_right Real.pi_pos ht₁))) (by norm_num)

/-- The inside marking is the base of the disk parallel (X l.947–955). -/
theorem crossingInsideMark_sphere :
    chartIntoSphereComplement (crossingMark true) = crossingParallelBase := by
  apply Subtype.ext
  rw [← crossingDiskParallel.source, crossingDiskParallel_chart]
  change chart ((11 / 12 : ℝ) • Complex.I - 1, 0) = _
  simp [Complex.real_smul, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

/-- The upper normal semicircle is the basepoint track on the plotted crossing torus
as the normal phase runs from `1` to `-1` (X, lines 947–955). -/
theorem crossingUpperArc_sphere_apply (t : I) :
    chartIntoSphereComplement (crossingUpperArc t) =
      crossingPeripheralTorus (twistBoxLeftHalfCircle t, 1) :=
  Subtype.ext (normalPlot_sphere _)

/-- The crossing cover's two semicircles give the same meridian as the
peripheral torus, at the same basepoint (X l.947–955). -/
theorem crossingArcs_meridian :
    (((crossingUpperArc.trans crossingLowerArc).map chartIntoSphereComplement.continuous).cast
      crossingInsideMark_sphere.symm crossingInsideMark_sphere.symm) = crossingDiskMeridian := by
  have h : crossingUpperArc.trans crossingLowerArc =
      (Circle.expLoop.map normalPlotLoop.continuous).cast
        normalPlotLoop_one.symm normalPlotLoop_one.symm := by
    rw [twistBox_halfCircles, Path.map_trans]
    exact (Path.cast_trans _ _ _ normalPlotLoop_neg_one.symm _).symm
  rw [h]
  apply Path.ext
  funext t
  apply Subtype.ext
  exact normalPlot_sphere _

/-- The crossing cover loop reads as the meridian marked at the upper
annular base (X l.947–955, l.1037–1039). -/
theorem crossingArcs_capMeridian :
    PathGroup.conjPath twistToCrossingParallel
      (PathGroup.mapOfEq chartIntoSphereComplement crossingInsideMark_sphere
        (pathClass (crossingUpperArc.trans crossingLowerArc))) = capCrossingMeridian := by
  rw [PathGroup.mapOfEq_pathClass, crossingArcs_meridian, capCrossingMeridian]

end

end ExoticS4.KnotBar.Satellite.FourPlat
