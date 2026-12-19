import ExoticS4.Paper.Manifold.FourPlatCrossingInsideOuterWord
import ExoticS4.Paper.Manifold.FourPlatUpperCapMeridians

/-!
# The upper cap access in the positive transverse region

The path from the original upper annular base to the inside crossing mark
descends through the twist box, traverses the bottom-slice comparison, and
follows the vertical path to the crossing disk (X, lines 947–958 and 1034–1039).
-/

open Set Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

open private boxRotation twistAtRadius boxCutoff boxRadial_apply boxRadius twistBoxAngle
  from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private bottomComparisonPath compareCoord bottomProfileCoord leftProfile modelLeftProfile
  parallelCoord radialPush pushAt push_base modelLeftProfile_top
  from ExoticS4.Paper.Manifold.FourPlatPeripheral
open private sideToRound sideToRound_section sideToRound_vertical_mem sideToRound_nativeMark
  sideToRound_arrow_injective nativeInsideAccess nativeInsideAccess_round_mem
  nativeInsideAccess_class normalAccess
  from ExoticS4.Paper.Manifold.FourPlatCrossingInsideOuterWord

private def annularRadius (h : TwistHeight) : ℝ := (innerRadius h + outerRadius h) / 2

private theorem annularRadius_pos (h : TwistHeight) : 0 < annularRadius h := by
  unfold annularRadius
  linarith [innerRadius_pos h, outerRadius_pos h]

private theorem annularRadius_sq_ge (h : TwistHeight) :
    (h : ℝ) / 2 + 7 / 16 ≤ annularRadius h ^ 2 := by
  have hi := innerParameter_bounds h
  have ho := outerParameter_bounds h
  have hi' : innerParameter h ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2)
      (show 0 ≤ innerParameter h + 1 / 2 by linarith [hi.1])]
  have ho' : outerParameter h ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (show 0 ≤ outerParameter h + 1 / 4 by linarith [ho.1])
      (show 0 ≤ 1 / 4 - outerParameter h by linarith [ho.2])]
  have hiSq : innerRadius h ^ 2 = 1 - innerParameter h ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hoSq : outerRadius h ^ 2 = 1 - outerParameter h ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hd := Real.sq_sqrt (show 0 ≤ 33 - 32 * (h : ℝ) by linarith [h.property.2])
  have hsum : innerRadius h ^ 2 + outerRadius h ^ 2 = 15 / 16 + (h : ℝ) := by
    rw [hiSq, hoSq]
    unfold innerParameter outerParameter
    nlinarith
  have hil : 3 / 4 ≤ innerRadius h := by
    apply (sq_le_sq₀ (by norm_num) (innerRadius_pos h).le).mp
    rw [hiSq]
    linarith
  have hou : outerRadius h ≤ 1 := by
    apply (sq_le_sq₀ (outerRadius_pos h).le (by norm_num)).mp
    rw [hoSq]
    nlinarith [sq_nonneg (outerParameter h)]
  have hgap := innerRadius_lt_outerRadius h
  have hgapSq : (outerRadius h - innerRadius h) ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg
      (show 0 ≤ 1 / 4 - (outerRadius h - innerRadius h) by linarith)
      (show 0 ≤ 1 / 4 + (outerRadius h - innerRadius h) by linarith)]
  unfold annularRadius
  nlinarith

private theorem twistBoxAnnularBase_coord :
    (twistBoxAnnularBase : ℂ) = (3 / 4 : ℝ) • Complex.I := by
  rw [← twistBoxIncomingBasing.source, twistBoxIncomingBasing_apply]
  norm_num

private theorem twistBoxRadial_annularBase (h : TwistHeight) :
    twistBoxRadial h twistBoxAnnularBase = annularRadius h • Complex.I := by
  have hn : ‖(twistBoxAnnularBase : ℂ)‖ = 3 / 4 := by
    rw [twistBoxAnnularBase_coord]
    norm_num [norm_smul]
  rw [boxRadial_apply, hn, twistBoxAnnularBase_coord, smul_smul]
  congr 1
  norm_num [boxRadius, annularRadius]
  ring

private theorem twistBoxPlane_annularBase (t : I) :
    twistBoxPlane t twistBoxAnnularBase = annularRadius (twistBoxHeight t) • Complex.I := by
  have hn : ‖(twistBoxAnnularBase : ℂ)‖ = 3 / 4 := by
    rw [twistBoxAnnularBase_coord]
    norm_num [norm_smul]
  change twistBoxRadial (twistBoxHeight t) (twistAtRadius (twistBoxAngle t) twistBoxAnnularBase) = _
  have hf : twistAtRadius (twistBoxAngle t) twistBoxAnnularBase = (twistBoxAnnularBase : ℂ) := by
    simp [twistAtRadius, hn, boxCutoff]
  rw [hf, twistBoxRadial_annularBase]

private theorem bottomComparison_im (t : I) :
    (compareCoord t 1).im =
      (1 - t.val) * (11 / 12) + t.val * annularRadius (twistBoxHeight 1) := by
  have hb : bottomProfileCoord 1 = annularRadius (twistBoxHeight 1) • Complex.I := by
    unfold bottomProfileCoord
    change twistBoxRadial (twistBoxHeight 1) (radialPush 1 (leftProfile 1)) = _
    have hbase : pushAt 1 (modelLeftProfile 1) = twistBoxAnnularBase := by
      rw [modelLeftProfile_top, push_base]
    change twistBoxRadial (twistBoxHeight 1) ((pushAt 1 (modelLeftProfile 1) : _) : ℂ) = _
    rw [hbase, twistBoxRadial_annularBase]
  simp [compareCoord, hb, parallelCoord, Complex.real_smul]

private theorem bottomComparison_positive (t : I) :
    0 < (compareCoord t 1).im ∧ (3 / 4 : ℝ) / 2 + 7 / 16 ≤ normSq (compareCoord t 1) := by
  let ρ := Real.sqrt (13 / 16)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρSq : ρ ^ 2 = 13 / 16 := Real.sq_sqrt (by norm_num)
  have hl : ρ ≤ 11 / 12 := by
    apply (sq_le_sq₀ hρ.le (by norm_num)).mp
    rw [hρSq]
    norm_num
  have hr : ρ ≤ annularRadius (twistBoxHeight 1) := by
    apply (sq_le_sq₀ hρ.le (annularRadius_pos _).le).mp
    rw [hρSq]
    norm_num [twistBoxHeight] at ⊢
    have h := annularRadius_sq_ge (twistBoxHeight 1)
    norm_num [twistBoxHeight] at h
    exact h
  have him : ρ ≤ (compareCoord t 1).im := by
    rw [bottomComparison_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hl),
      mul_nonneg t.property.1 (sub_nonneg.mpr hr)]
  refine ⟨hρ.trans_le him, ?_⟩
  have hsq := (sq_le_sq₀ hρ.le (hρ.le.trans him)).mpr him
  rw [hρSq] at hsq
  rw [normSq_apply]
  nlinarith [sq_nonneg (compareCoord t 1).re]

private def capTrackCoordinates (q : ℂ × ℝ) : Prop :=
  (cutoff ≤ q.2 ∧ 0 < q.1.im ∧ q.2 / 2 + 7 / 16 ≤ normSq q.1) ∨
    (q.1 = (11 / 12 : ℝ) • Complex.I - 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 / 4)

private theorem capTrack_has_coordinates (t : I) :
    ∃ q : ℂ × ℝ, chart q = (twistToCrossingParallel t).val ∧ capTrackCoordinates q := by
  simp only [twistToCrossingParallel, Path.trans_apply, Path.symm_apply]
  split_ifs
  · refine ⟨(twistBoxPlane _ twistBoxAnnularBase, twistBoxHeight _), rfl, Or.inl ?_⟩
    rw [Prod.fst, Prod.snd, twistBoxPlane_annularBase]
    refine ⟨(by norm_num [cutoff] : cutoff ≤ 3 / 4).trans (twistBoxHeight _).property.1,
      ?_, ?_⟩
    · simpa [Complex.real_smul] using annularRadius_pos (twistBoxHeight _)
    · simp only [Complex.real_smul, normSq_mul, normSq_ofReal, normSq_I, mul_one]
      simpa only [pow_two] using annularRadius_sq_ge (twistBoxHeight _)
  · refine ⟨(compareCoord _ 1, 3 / 4), rfl, Or.inl ?_⟩
    exact ⟨by norm_num [cutoff], bottomComparison_positive _⟩
  · refine ⟨(parallelCoord 1, (3 / 4 : ℝ) * _), rfl, Or.inr ?_⟩
    refine ⟨by simp [parallelCoord], mul_nonneg (by norm_num) (unitInterval.symm _).property.1,
      mul_le_of_le_one_right (by norm_num) (unitInterval.symm _).property.2⟩

private def capTrackPlot (t : I) : ℂ × ℝ := (capTrack_has_coordinates t).choose

private theorem capTrackPlot_chart (t : I) :
    chart (capTrackPlot t) = (twistToCrossingParallel t).val :=
  (capTrack_has_coordinates t).choose_spec.1

private theorem capTrackPlot_mem (t : I) : capTrackPlot t ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · exact (twistToCrossingParallel t).property
      (mem_iUnion_of_mem 0 ⟨z, (congrArg chart hz).trans (capTrackPlot_chart t)⟩)
  · exact (twistToCrossingParallel t).property
      (mem_iUnion_of_mem 1 ⟨z, (congrArg chart hz).trans (capTrackPlot_chart t)⟩)

private def capTrackPoint (t : I) : ChartLinkComplement := ⟨capTrackPlot t, capTrackPlot_mem t⟩

private theorem capTrackPoint_upper (t : I) : capTrackPoint t ∈ coverSide true := by
  change 0 < (capTrackPlot t).2 ∨ capTrackPoint t ∈ crossingOverlap
  have hc : capTrackCoordinates (capTrackPlot t) := (capTrack_has_coordinates t).choose_spec.2
  rcases hc with ⟨hh, _, _⟩ | ⟨hz, hn, _⟩
  · exact Or.inl ((by norm_num [cutoff] : 0 < cutoff).trans_le hh)
  · rcases eq_or_lt_of_le hn with he | hh
    · right
      change |(capTrackPlot t).2| < 1 / 12 ∧ ‖(capTrackPlot t).1 + 1‖ ≠ 1
      rw [← he, hz, sub_add_cancel]
      norm_num [norm_smul]
    · exact Or.inl hh

private abbrev nativeCapBase : coverSide true := roundIntoSide true capUpperPositiveBase.val
private abbrev nativeInsideBase : coverSide true := insideOverlapIntoSide true insideMark

private theorem nativeCapBase_chart :
    chartIntoSphereComplement nativeCapBase.val = capTwistBase := by
  change chartIntoSphereComplement ((heightHalfRound true).symm
    (heightHalfRound true (capTopLevel twistBoxAnnularBase))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

private def capTrackNative : Path nativeCapBase nativeInsideBase where
  toFun t := ⟨capTrackPoint t, capTrackPoint_upper t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    apply (chart_embedding.isEmbedding.continuous_iff).mpr
    exact (continuous_subtypeVal.comp twistToCrossingParallel.continuous).congr
      (fun t ↦ (capTrackPlot_chart t).symm)
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    apply chart_embedding.isEmbedding.injective
    exact (capTrackPlot_chart 0).trans ((congrArg Subtype.val twistToCrossingParallel.source).trans
      (congrArg Subtype.val nativeCapBase_chart).symm)
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    apply chart_embedding.isEmbedding.injective
    exact (capTrackPlot_chart 1).trans ((congrArg Subtype.val twistToCrossingParallel.target).trans
      (congrArg Subtype.val crossingInsideMark_sphere).symm)

private theorem sideToRound_mem_positive_of_fixed (x : coverSide true)
    (h : cutoff ≤ x.val.val.2) (hi : 0 < x.val.val.1.im)
    (hn : x.val.val.2 / 2 + 7 / 16 ≤ normSq x.val.val.1) :
    sideToRound true x ∈ roundCover true true := by
  let y : heightHalf true := ⟨x.val, h⟩
  have hy : (heightHalfEquiv true).invFun x = y :=
    Subtype.ext (congrArg (fun z : coverSide true ↦ z.val) (sideMotion_fixed true 1 x h))
  change heightHalfRound true ((heightHalfEquiv true).invFun x) ∈ roundCover true true
  rw [hy]
  change 0 < (planarize x.val.val).1.im + roundGap _
  rw [planarize_slice_fixed _ _ (Or.inr hn)]
  exact add_pos_of_pos_of_nonneg hi (abs_nonneg _)

private theorem capTrackNative_round_mem (t : I) :
    sideToRound true (capTrackNative t) ∈ roundCover true true := by
  let x := capTrackNative t
  have hc : capTrackCoordinates x.val.val := (capTrack_has_coordinates t).choose_spec.2
  rcases hc with ⟨hh, hi, hn⟩ | ⟨hz, h0, h3⟩
  · exact sideToRound_mem_positive_of_fixed x hh hi hn
  · by_cases hh : cutoff ≤ x.val.val.2
    · apply sideToRound_mem_positive_of_fixed x hh
      · simp [hz, Complex.real_smul]
      · rw [normSq_apply, hz]
        norm_num [Complex.real_smul]
        linarith
    · exact sideToRound_vertical_mem true x (by norm_num) hz
        (by rw [abs_of_nonneg h0]; linarith [show cutoff = 1 / 24 from rfl]) h0

private def nativeCapAccess
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) :
    Path (nativeSideMark true) nativeCapBase :=
  (nativeInsideAccess true u).trans capTrackNative.symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCapAccess_round_mem
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) (t : I) :
    sideToRound true (nativeCapAccess u t) ∈ roundCover true true := by
  simp only [nativeCapAccess, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact nativeInsideAccess_round_mem true u _
  · exact capTrackNative_round_mem _

private def roundCapAccess
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) :
    Path (roundStar true).center capUpperPositiveBase :=
  (restrictPath ((nativeCapAccess u).map (sideToRound true).continuous)
    (roundCover true true) (nativeCapAccess_round_mem u)).cast
      (Subtype.ext (sideToRound_nativeMark true).symm)
      (Subtype.ext (sideToRound_section true capUpperPositiveBase.val).symm)

private def roundCapAccessNative
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) :
    Path (nativeSideMark true) nativeCapBase :=
  ((roundCapAccess u).map (into (roundCover true true)).continuous).map
    (roundIntoSide true).continuous

set_option backward.isDefEq.respectTransparency false in
private theorem roundCapAccessNative_class
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) :
    Path.Homotopic.Quotient.mk (roundCapAccessNative u) =
      Path.Homotopic.Quotient.mk (nativeCapAccess u) := by
  apply sideToRound_arrow_injective true
  change (Path.Homotopic.Quotient.mk (roundCapAccessNative u)).map (sideToRound true) =
    (Path.Homotopic.Quotient.mk (nativeCapAccess u)).map (sideToRound true)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change sideToRound true (roundIntoSide true _) = _
  exact sideToRound_section true _

private def nativeCapDisk (left : Bool) : Path nativeCapBase nativeCapBase :=
  (((capUpperDiskLoop left).map (heightHalfRound true).continuous).map
    (roundIntoSide true).continuous)

private theorem toPathClass_conjPath {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (g : PathGroup X y) :
    toPathClass (PathGroup.conjPath p g) =
      Path.Homotopic.Quotient.mk p ▷ toPathClass g ▷ (Path.Homotopic.Quotient.mk p).symm := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective y g
  rw [PathGroup.conjPath_pathClass]
  exact Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p)
    (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk p.symm)

private theorem toPathClass_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (e : f x = y) (g : PathGroup X x) :
    toPathClass (PathGroup.mapOfEq f e g) = ((toPathClass g).map f).cast e.symm e.symm := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective x g
  rw [PathGroup.mapOfEq_pathClass]
  rfl

private theorem toPathClass_map_native (x : coverSide true) (g : PathGroup (coverSide true) x) :
    toPathClass (PathGroup.map (into (coverSide true)) x g) =
      (toPathClass g).map (into (coverSide true)) := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective x g
  rw [PathGroup.map_pathClass]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCapDisk_word
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) (left : Bool) :
    PathGroup.conjPath (nativeCapAccess u) (pathClass (nativeCapDisk left)) =
      if left then nativeSideLetter true 0 else (nativeSideLetter true 1)⁻¹ := by
  let l := Path.Homotopic.Quotient.mk (roundCapAccess u)
  let a := l.map (into (roundCover true true))
  let g := toLoop (a ▷ Path.Homotopic.Quotient.mk
      ((capUpperDiskLoop left).map (heightHalfRound true).continuous) ▷ a.symm)
  have hg : PathGroup.conjPath (nativeCapAccess u) (pathClass (nativeCapDisk left)) =
      nativeSideLoopTransport true g := by
    apply toPathClass_injective
    rw [toPathClass_conjPath, nativeSideLoopTransport_toPathClass]
    simp only [g, a, l, toPathClass_toLoop, map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map]
    rw [← roundCapAccessNative_class u]
    rfl
  have hw : g = (if left then (roundStar true).stableLetter () 0
      else ((roundStar true).stableLetter () 1)⁻¹) := capUpperDiskLoop_word left l
  rw [hg, hw]
  cases left <;> simp [nativeSideLetter]

private theorem normalAccess_upper :
    (normalAccess true).map (into (coverSide true)).continuous = crossingUpperArc.symm :=
  Path.ext rfl

set_option backward.isDefEq.respectTransparency false in
private theorem capDisk_inside
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (g : PathGroup (coverSide true) nativeCapBase) :
    PathGroup.conjPath crossingUpperArc
      (nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
        (PathGroup.conjPath (nativeCapAccess u) g)) =
      PathGroup.map (into (coverSide true)) nativeInsideBase
        (PathGroup.conjPath capTrackNative.symm g) := by
  apply toPathClass_injective
  rw [toPathClass_map_native, nativeSideAtOutside, toPathClass_conjPath,
    toPathClass_mapBasedLoops, toPathClass_conjPath, toPathClass_conjPath]
  simp only [nativeCapAccess, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    nativeInsideAccess_class, map_trans, map_rev, rev_trans, rev_rev,
    ← Path.Homotopic.Quotient.mk_map, normalAccess_upper,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    left_cancelled, right_cancelled, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

private def nativeIntoSphere : C(coverSide true, LinkComplement) :=
  chartIntoSphereComplement.comp (into (coverSide true))

private theorem nativeIntoSphere_cap : nativeIntoSphere nativeCapBase = capTwistBase :=
  nativeCapBase_chart

private theorem nativeIntoSphere_inside :
    nativeIntoSphere nativeInsideBase = crossingParallelBase :=
  crossingInsideMark_sphere

private theorem capTrackNative_map :
    ((capTrackNative.map nativeIntoSphere.continuous).cast
      nativeIntoSphere_cap.symm nativeIntoSphere_inside.symm) = twistToCrossingParallel :=
  Path.ext (funext fun t ↦ Subtype.ext (capTrackPlot_chart t))

set_option backward.isDefEq.respectTransparency false in
private theorem chartAtParallel_map_native (g : PathGroup (coverSide true) nativeInsideBase) :
    chartPathGroupEquivAtParallel (PathGroup.map (into (coverSide true)) nativeInsideBase g) =
      PathGroup.mapOfEq nativeIntoSphere nativeIntoSphere_inside g := by
  obtain ⟨γ, rfl⟩ := pathClass_surjective nativeInsideBase g
  rw [chartPathGroupEquivAtParallel_apply, PathGroup.map_pathClass,
    PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass, Path.map_map]

private theorem cancelMappedConjugation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : X} {a' b' : Y} (p : Path a b) (ha : f a = a') (hb : f b = b')
    (g : PathGroup X a) :
    PathGroup.conjPath ((p.map f.continuous).cast ha.symm hb.symm)
      (PathGroup.mapOfEq f hb (PathGroup.conjPath p.symm g)) = PathGroup.mapOfEq f ha g := by
  subst a' b'
  obtain ⟨γ, rfl⟩ := pathClass_surjective a g
  simp only [Path.cast_rfl_rfl, PathGroup.conjPath_pathClass, PathGroup.mapOfEq_pathClass,
    Path.map_trans, ← Path.map_symm, Path.symm_symm]
  apply toPathClass_injective
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, right_cancelled,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

set_option backward.isDefEq.respectTransparency false in
private theorem capDisk_atCap
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (g : PathGroup (coverSide true) nativeCapBase) :
    crossingChartCapEquiv (nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
        (PathGroup.conjPath (nativeCapAccess u) g)) =
      PathGroup.mapOfEq nativeIntoSphere nativeIntoSphere_cap g := by
  change PathGroup.conjPath twistToCrossingParallel
    (chartPathGroupEquivAtParallel (PathGroup.conjPath crossingUpperArc _)) = _
  rw [capDisk_inside, chartAtParallel_map_native, ← capTrackNative_map]
  exact cancelMappedConjugation nativeIntoSphere capTrackNative
    nativeIntoSphere_cap nativeIntoSphere_inside g

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCapDisk_sphere (left : Bool) :
    PathGroup.mapOfEq nativeIntoSphere nativeIntoSphere_cap (pathClass (nativeCapDisk left)) =
      pathClass ((capUpperDiskLoop left).map capUpperInclusion.continuous) := by
  rw [PathGroup.mapOfEq_pathClass]
  apply congrArg pathClass
  apply Path.ext
  funext t
  change chartIntoSphereComplement
    ((heightHalfRound true).symm (heightHalfRound true (capUpperDiskLoop left t))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Using the original twist-box track and upper normal semicircle, the inverse upper
native letters are the original first and third cap meridians (X, lines 926–955 and 1034–1039).
The outside path lies in the positive transverse piece of the round half. -/
theorem crossingChartCapEquiv_upperNativeLetters
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    crossingChartCapEquiv ((U (nativeSideLetter true 0))⁻¹) = pathClass upperMeridian₁ ∧
      crossingChartCapEquiv ((U (nativeSideLetter true 1))⁻¹) = pathClass upperMeridian₃ := by
  let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
  have h₀ := capDisk_atCap u (pathClass (nativeCapDisk true))
  have h₁ := capDisk_atCap u (pathClass (nativeCapDisk false))
  rw [nativeCapDisk_word u true, ite_eq_left (show true = true from rfl),
    nativeCapDisk_sphere] at h₀
  rw [nativeCapDisk_word u false, ite_eq_right Bool.false_ne_true,
    nativeCapDisk_sphere, map_inv U] at h₁
  exact ⟨(map_inv crossingChartCapEquiv _).trans
      ((congrArg Inv.inv h₀).trans upperMeridian₁_capUpperDiskLoop.symm),
    h₁.trans upperMeridian₃_capUpperDiskLoop.symm⟩

private def outsideCircleAccess (b : Bool) :
    Path (roundStar b).center (cutoffCrossingCircleBase b) := by
  let : PathConnectedSpace (roundCover b true) := (roundStar b).connU
  exact PathConnectedSpace.somePath _ _

private theorem mapOuterCapConjugation {G H : Type*} [Group G] [Group H]
    (f : G ≃* H) (q a b : G) (m u v : H)
    (h : q⁻¹ * a * q = b) (hq : f q = m⁻¹) (hu : f a = u) (hv : f b = v) :
    m * u * m⁻¹ = v := by
  have h' := congrArg f h
  simpa only [map_mul, map_inv, hq, inv_inv, hu, hv] using h'

set_option backward.isDefEq.respectTransparency false in
/-- The original crossing meridian conjugates the first retained meridian to the third
at the original upper annular base, closing the lower cap 14
(X, lines 947–955 and 1034–1039). -/
theorem lowerCap14_relation :
    capCrossingMeridian * pathClass upperMeridian₁ * capCrossingMeridian⁻¹ =
      pathClass upperMeridian₃ := by
  let u := outsideCircleAccess true
  let v := outsideCircleAccess false
  let F : PathGroup ChartLinkComplement (crossingMark false) ≃*
      PathGroup LinkComplement capTwistBase := crossingChartCapEquiv
  let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
  let q : PathGroup ChartLinkComplement (crossingMark false) :=
    crossingChartStar.stableLetter () true
  exact mapOuterCapConjugation F q (U (nativeSideLetter true 0))⁻¹
    (U (nativeSideLetter true 1))⁻¹ capCrossingMeridian (pathClass upperMeridian₁)
    (pathClass upperMeridian₃) (outerMeridians_chart_relation u v)
    crossingChartCapEquiv_peripheral.2 (crossingChartCapEquiv_upperNativeLetters u).1
    (crossingChartCapEquiv_upperNativeLetters u).2

/-- The lower cap 23 relation in the same cap marking follows using the two commuting
slopes of the actual crossing torus (X, lines 953–958 and 1037–1039). -/
theorem lowerCap23_relation :
    capCrossingMeridian * (upperTwistWord⁻¹ * (pathClass upperMeridian₁)⁻¹ * upperTwistWord) *
        capCrossingMeridian⁻¹ =
      upperTwistWord⁻¹ * (pathClass upperMeridian₃)⁻¹ * upperTwistWord :=
  lowerCap_relations_iff.mp lowerCap14_relation

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

namespace ExoticS4.KnotBar.Satellite.FourPlat

private theorem capUpperWordHom_first :
    capUpperWordHom (FreeGroup.of 0) = pathClass upperMeridian₁ := FreeGroup.lift_apply_of

private theorem capUpperWordHom_third :
    capUpperWordHom (FreeGroup.of 1) = pathClass upperMeridian₃ := FreeGroup.lift_apply_of

private theorem capUpperWordHom_crossing :
    capUpperWordHom (FreeGroup.of 2) = capCrossingMeridian := FreeGroup.lift_apply_of

private theorem capUpperWordHom_relator14 : capUpperWordHom linkRelatorOne = 1 := by
  simp only [linkRelatorOne, map_mul, map_inv, capUpperWordHom_first,
    capUpperWordHom_third, capUpperWordHom_crossing, mul_inv_eq_one]
  exact CrossingOverlap.lowerCap14_relation

private theorem capUpperWordHom_relator23 : capUpperWordHom straightLowerRelator = 1 := by
  simp only [straightLowerRelator, map_mul, map_inv, capUpperWordHom_first,
    capUpperWordHom_third, capUpperWordHom_crossing, capUpperWordHom_twist]
  rw [CrossingOverlap.lowerCap23_relation]
  group

/-- The three original cap loops define the homomorphism from the straight lower-cap
presentation to the spherical link complement (X, lines 947–955 and 1034–1039). -/
def straightLowerToCap : StraightLowerGroup →* PathGroup LinkComplement capTwistBase :=
  PresentedGroup.toGroup (rels := straightLowerRelators)
    (f := ![pathClass upperMeridian₁, pathClass upperMeridian₃, capCrossingMeridian]) (by
    change ∀ r ∈ straightLowerRelators, capUpperWordHom r = 1
    intro r hr
    rcases (show r = linkRelatorOne ∨ r = straightLowerRelator by
      simpa only [straightLowerRelators, Set.mem_insert_iff, Set.mem_singleton_iff] using hr)
      with rfl | rfl
    · exact capUpperWordHom_relator14
    · exact capUpperWordHom_relator23)

/-- The homomorphism uses the exact upper annular marking on every retained word
(X, lines 947–955 and 1034–1039). -/
theorem straightLowerToCap_mk (w : FreeGroup (Fin 3)) :
    straightLowerToCap (PresentedGroup.mk straightLowerRelators w) = capUpperWordHom w :=
  rfl

end ExoticS4.KnotBar.Satellite.FourPlat
