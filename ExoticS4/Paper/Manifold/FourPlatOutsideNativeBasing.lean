import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularTransport
import ExoticS4.Paper.Manifold.FourPlatOutsideMarkedMeridianTransport

/-!
# Common preferred basing for the marked outside inclusion

The two cutoff traces end at the disk circle and at the outer annular
endpoint. In the round half both admit representatives in the positive
transverse piece (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

open private radiusOrder radiusOrder_zero planeFiber planeFiber_apply
  from ExoticS4.Paper.Manifold.FourPlatCrossingBandStraighten
open private overlapCircuitFamily circuitHeight
  from ExoticS4.Paper.Manifold.FourPlatCrossingZeroCircle

private theorem bandStraighten_im_nonneg (h : Height) (w : ℂ) (hw : 0 ≤ w.im) :
    0 ≤ (bandStraighten (h, w)).2.im := by
  have hr : 0 ≤ radiusOrder h ‖w + 1‖ := by
    rw [← radiusOrder_zero h]
    exact (radiusOrder h).monotone (norm_nonneg _)
  change 0 ≤ (planeFiber h w).im
  simpa [planeFiber_apply, Complex.real_smul, Complex.mul_im] using
    mul_nonneg (div_nonneg hr (norm_nonneg _)) hw

private theorem outsideCircuitCutoffTrace_vertical (b : Bool) (t : I) :
    ∃ (z : ZeroSlice) (r : ℝ), 1 < r ∧ z.val = r • Complex.I - 1 ∧
      outsideCircuitCutoffTrace b t = zeroToRoundHalf b z := by
  let z := overlapProjectionZero (overlapCircuitFamily (circuitHeight b t, Circle.expLoop 0))
  have he : crossingCirclePoint 1 = (13 / 12 : ℝ) • Complex.I - 1 := by
    simp only [crossingCirclePoint, Circle.coe_one, mul_one, Complex.real_smul]
    ring
  have hs : ∃ r : ℝ, 1 < r ∧ z.val = r • Complex.I - 1 := by
    change ∃ r : ℝ, 1 < r ∧
      (bandStraighten (circuitHeight b t, crossingCirclePoint (Circle.expLoop 0))).2 =
        r • Complex.I - 1
    rw [Circle.expLoop.source, he]
    exact bandStraighten_outside_vertical _ _ (by norm_num)
  obtain ⟨r, hr, hz⟩ := hs
  exact ⟨z, r, hr, hz, rfl⟩

private theorem outsideMarkToCutoffCircle_decomp (b : Bool) :
    outsideMarkToCutoffCircle b = (outsideMarkToRoundMark b).trans
      ((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous) :=
  Path.ext rfl

private theorem fixedExterior_mem_positive (b : Bool) (w : Slice (cutoffHeight b))
    (him : 0 ≤ w.val.im) (hr : (cutoffHeight b).val / 2 + 7 / 16 ≤ normSq w.val) :
    roundSliceLevel b (cutoffHeight b) (cutoffHeight_le b)
      (slicePlanarAuto (cutoffHeight b) w) ∈ roundCover b true := by
  have hf : slicePlanarAuto (cutoffHeight b) w = w := by
    apply Subtype.ext
    change w.val * (↑((turn (sliceTurnParam (cutoffHeight b).val w.val))⁻¹) : ℂ) = w.val
    rw [turn_low (by unfold sliceTurnParam; linarith), inv_one]
    simp
  rw [hf]
  exact roundSliceLevel_mem_cover_of_weak_sign b true _ _ w him

private theorem normSq_ge_imSq (z : ℂ) : z.im ^ 2 ≤ normSq z := by
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

private theorem zeroVertical_mem_positive (b : Bool) (z : ZeroSlice) (r : ℝ)
    (hr : 1 < r) (hz : z.val = r • Complex.I - 1) :
    zeroToRoundHalf b z ∈ roundCover b true := by
  let h := cutoffHeight b
  let w := (bandSliceToZero h).symm z
  obtain ⟨s, hs, hval⟩ := bandStraighten_symm_outside_vertical h r hr
  have hw : w.val = s • Complex.I - 1 := by
    change (bandStraighten.symm (h, z.val)).2 = _
    rw [hz, hval]
  have hi : w.val.im = s := by rw [hw]; simp
  have hrad : h.val / 2 + 7 / 16 ≤ normSq w.val := by
    have hsq : 1 < s ^ 2 := by
      simpa using (sq_lt_sq₀ (by norm_num : 0 ≤ (1 : ℝ)) (by linarith : 0 ≤ s)).mpr hs
    have he := normSq_ge_imSq w.val
    rw [hi] at he
    linarith [h.property.2]
  exact fixedExterior_mem_positive b w (hi.symm ▸ (by linarith : 0 ≤ s)) hrad

/-- The marked disk trace lies in the positive transverse piece at the cutoff
(X, lines 947–955 and 1034–1039). -/
theorem outsideCircuitCutoffTrace_mem_positive (b : Bool) (t : I) :
    outsideCircuitCutoffTrace b t ∈ roundCover b true := by
  obtain ⟨z, r, hr, hz, ht⟩ := outsideCircuitCutoffTrace_vertical b t
  rw [ht]
  exact zeroVertical_mem_positive b z r hr hz

private abbrev outsideMarkRoundBase (b : Bool) : roundCover b true :=
  ⟨zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark), by
    have H := outsideCircuitCutoffTrace_mem_positive b 0
    rwa [(outsideCircuitCutoffTrace b).source] at H⟩

private theorem upper_point_avoids_slice (h : Height) (z : ℂ) (hz : 0 < z.im) :
    z ∈ (strandSlice h.val)ᶜ := by
  rw [mem_compl_iff, strandSlice_eq h]
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro (he | he | he | he) <;> rw [he, Complex.ofReal_im] at hz <;> exact lt_irrefl _ hz

private theorem exists_annular_round_positive_access (b : Bool) :
    ∃ p : Path (outsideMarkRoundBase b).val (outsideCutoffAnnularBase b).val,
      (∀ t, p t ∈ roundCover b true) ∧ (outsideMarkAnnularRoundPath b).Homotopic p := by
  let h := cutoffHeight b
  let z := overlapProjectionZero outsideCrossingMark
  let w := (bandSliceToZero h).symm z
  let v := sliceAnnularPoint h (0, 1)
  let r := Real.sqrt (h.val / 2 + 7 / 16)
  have hz : z.val = (13 / 12 : ℝ) • Complex.I - 1 := outsideProjection_val
  obtain ⟨s, hs, hval⟩ := bandStraighten_symm_outside_vertical h (13 / 12) (by norm_num)
  have hw : w.val = s • Complex.I - 1 := by
    change (bandStraighten.symm (h, z.val)).2 = _
    rw [hz, hval]
  have hwi : w.val.im = s := by rw [hw]; simp
  have hv : v.val = (r : ℂ) * Complex.I := by
    rw [sliceAnnularPoint_outer_val]
    simp [r, sliceAnnulusRadiusSq]
  have hvi : v.val.im = r := by rw [hv]; simp [Complex.mul_im]
  have hval0 : 0 < h.val / 2 + 7 / 16 := by linarith [h.property.1]
  have hr0 : 0 < r := Real.sqrt_pos.mpr hval0
  have hr2 : r ^ 2 = h.val / 2 + 7 / 16 := Real.sq_sqrt hval0.le
  have hr1 : r < 1 := by
    apply (sq_lt_sq₀ hr0.le (by norm_num : 0 ≤ (1 : ℝ))).mp
    rw [hr2]
    linarith [h.property.2]
  let α (t : I) : ℂ := (1 - t.val) • w.val + t.val • v.val
  have hi (t : I) : r ≤ (α t).im := by
    simp only [α, Complex.add_im, Complex.smul_im, smul_eq_mul, hwi, hvi]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (show 0 ≤ s - r by linarith)]
  let a : Path w v :=
    { toFun := fun t ↦ ⟨α t, upper_point_avoids_slice h _ (hr0.trans_le (hi t))⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        unfold α
        fun_prop
      source' := Subtype.ext (by simp [α])
      target' := Subtype.ext (by simp [α]) }
  let a₀ : Path z (annularBaseZero b) :=
    (a.map (bandSliceToZero h).continuous).cast ((bandSliceToZero h).apply_symm_apply z).symm rfl
  have hα (t : I) : 0 ≤ (a₀ t).val.im :=
    bandStraighten_im_nonneg h (a t).val (hr0.le.trans (hi t))
  let p := (a₀.map (zeroToRoundHalf b).continuous).cast rfl (zeroToRoundHalf_annularBaseZero b).symm
  have hp (t : I) : p t ∈ roundCover b true := by
    change roundSliceLevel b h (cutoffHeight_le b)
      (slicePlanarAuto h ((bandSliceToZero h).symm (bandSliceToZero h (a t)))) ∈ roundCover b true
    rw [Homeomorph.symm_apply_apply]
    apply fixedExterior_mem_positive b (a t) (hr0.le.trans (hi t))
    rw [← hr2]
    exact ((sq_le_sq₀ hr0.le (hr0.le.trans (hi t))).mpr (hi t)).trans (normSq_ge_imSq _)
  have hrel : (outsideMarkAnnularZeroPath b).Homotopic a₀ :=
    homotopic_of_im_nonneg (P := (strandSlice 0)ᶜ) (upper_point_avoids_slice ⟨0, by norm_num⟩)
      _ _ (fun t ↦ (outsideMarkAnnularZeroPath_im_pos b t).le) hα
  exact ⟨p, hp, (hrel.map (zeroToRoundHalf b)).pathCast rfl
    (zeroToRoundHalf_annularBaseZero b).symm⟩

set_option maxHeartbeats 600000 in
-- Rewriting mapped quotient classes compares the round cover and star-cover subtype endpoints.
/-- The disk circuit and the two annular meridian words use the same preferred outside whisker
in the native side (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkAnnularWhisker_eq_outsideMarkWhisker (b : Bool)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b))
    (k : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    outsideMarkAnnularWhisker b l = outsideMarkWhisker b k := by
  obtain ⟨p, hp, h⟩ := exists_annular_round_positive_access b
  let P : Arrow (outsideMarkRoundBase b) (outsideCutoffAnnularBase b) :=
    Path.Homotopic.Quotient.mk (restrictPath p (roundCover b true) hp)
  let Q : Arrow (outsideMarkRoundBase b) (cutoffCrossingCircleBase b) :=
    Path.Homotopic.Quotient.mk
      (restrictPath (outsideCircuitCutoffTrace b) (roundCover b true)
        (outsideCircuitCutoffTrace_mem_positive b))
  let j := into (roundCover b true)
  let f := roundIntoSide b
  have hP : P.map j = Path.Homotopic.Quotient.mk (outsideMarkAnnularRoundPath b) :=
    (show P.map j = Path.Homotopic.Quotient.mk p from rfl).trans
      (Path.Homotopic.Quotient.eq.mpr h).symm
  have hQ : Q.map j = Path.Homotopic.Quotient.mk (outsideCircuitCutoffTrace b) := rfl
  have hc := @SimplyConnectedSpace.ofContractible (roundCover b true) _
    (roundCover_contractible b true)
  let : Unique (Arrow (roundStar b).center (outsideMarkRoundBase b)) :=
    ((simply_connected_iff_unique_homotopic _).mp hc).2 _ _ |>.some
  have he : l ▷ P.symm = k ▷ Q.symm := Subsingleton.elim _ _
  have transport {v : roundCover b true} (a : Arrow (roundStar b).center v)
      (S : Arrow (outsideMarkRoundBase b) v)
      (q : Path (outsideMarkRoundBase b).val v.val) (hq : S.map j = .mk q) :
      ((a ▷ S.symm).map j).map f =
        (a.map j).map f ▷ (Path.Homotopic.Quotient.mk (q.map f.continuous)).symm := by
    calc
      _ = ((a.map j ▷ S.symm.map j).map f) :=
        congrArg (fun γ ↦ γ.map f) (OAI.AlgebraicTopology.VanKampen.map_trans j a S.symm)
      _ = _ := by
        erw [OAI.AlgebraicTopology.VanKampen.map_rev j S, hq,
          OAI.AlgebraicTopology.VanKampen.map_trans f,
          OAI.AlgebraicTopology.VanKampen.map_rev f,
          ← Path.Homotopic.Quotient.mk_map]
        rfl
  let T : Arrow (overlapIntoSide b (outsideIntoOverlap outsideMark))
      (f (outsideMarkRoundBase b).val) :=
    Path.Homotopic.Quotient.mk (outsideMarkToRoundMark b)
  let A (p : Arrow (roundStar b).center (outsideMarkRoundBase b)) :
      Arrow (nativeSideMark b) (overlapIntoSide b (outsideIntoOverlap outsideMark)) :=
    (p.map j).map f ▷ T.symm
  have HL : A (l ▷ P.symm) = outsideMarkAnnularWhisker b l := by
    change ((l ▷ P.symm).map j).map f ▷ T.symm =
      (l.map j).map f ▷ (Path.Homotopic.Quotient.mk (outsideMarkToAnnularBase b)).symm
    erw [transport l P (outsideMarkAnnularRoundPath b) hP, outsideMarkToAnnularBase_decomp]
    simp only [Path.Homotopic.Quotient.mk_trans, rev_trans, T]
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  have HR : A (k ▷ Q.symm) = outsideMarkWhisker b k := by
    change ((k ▷ Q.symm).map j).map f ▷ T.symm =
      (k.map j).map f ▷ (Path.Homotopic.Quotient.mk (outsideMarkToCutoffCircle b)).symm
    erw [transport k Q (outsideCircuitCutoffTrace b) hQ, outsideMarkToCutoffCircle_decomp]
    simp only [Path.Homotopic.Quotient.mk_trans, rev_trans, T]
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
  exact HL.symm.trans ((congrArg A he).trans HR)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
