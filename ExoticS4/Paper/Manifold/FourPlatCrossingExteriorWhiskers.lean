import ExoticS4.Paper.Manifold.FourPlatCrossingCapLongitude
import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideHeightTransport
import ExoticS4.Paper.Manifold.FourPlatOutsideMarkStrandWords

/-!
# Common exterior basing for the crossing circuit and strand meridians

The two accesses to the exterior cutoff slice agree in the positive transverse piece
after the common track to the cutoff (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Complex Metric
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def exteriorAccess (s a : ℝ) : Path (s • Complex.I - 1) (a • Complex.I) :=
  (Path.segment _ (s • Complex.I)).trans (Path.segment _ _)

private theorem exteriorAccess_bounds {s a : ℝ} (hs : 1 < s) (ha : 0 < a) (has : a ≤ s)
    (t : I) :
    0 < (exteriorAccess s a t).im ∧
      1 < ‖exteriorAccess s a t + 1‖ ∧ a ^ 2 ≤ normSq (exteriorAccess s a t) := by
  rw [exteriorAccess, Path.trans_apply]
  split_ifs
  · let w := Path.segment (s • Complex.I - 1) (s • Complex.I)
    have hi (u : I) : (w u).im = s := by
      simp [w, Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        Complex.real_smul, Complex.mul_im]
    have hb (u : I) : 0 < (w u).im ∧ 1 < ‖w u + 1‖ ∧ a ^ 2 ≤ normSq (w u) := by
      refine ⟨by rw [hi]; linarith, ?_, ?_⟩
      · have hnorm := Complex.im_le_norm (w u + 1)
        simp only [Complex.add_im, Complex.one_im, add_zero, hi] at hnorm
        exact hs.trans_le hnorm
      · rw [Complex.normSq_apply, hi]
        nlinarith [sq_nonneg (w u).re, mul_nonneg (sub_nonneg.mpr has) (by linarith : 0 ≤ s + a)]
    exact hb _
  · let w := Path.segment (s • Complex.I) (a • Complex.I)
    have hval (u : I) : w u = (s + u.val * (a - s)) • Complex.I := by
      simp only [w, Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    have hb (u : I) : 0 < (w u).im ∧ 1 < ‖w u + 1‖ ∧ a ^ 2 ≤ normSq (w u) := by
      let r := s + u.val * (a - s)
      have hr : a ≤ r := by
        dsimp [r]
        nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr has)]
      rw [hval]
      refine ⟨by simpa [Complex.real_smul] using ha.trans_le hr,
        one_lt_norm_imaginary_add_one r (ha.trans_le hr), ?_⟩
      simpa [Complex.normSq_apply, Complex.real_smul, sq] using
        (sq_le_sq₀ ha.le (ha.trans_le hr).le).2 hr
    exact hb _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
-- The restriction to the cutoff slice and both changes of coordinates involve nested subtypes.
private theorem exists_roundAnnularAccess (b : Bool) :
    ∃ p : Path (overlapProjectionZero outsideCrossingMark) (annularBaseZero b),
      (∀ t, 0 < (p t).val.im ∧ 1 < ‖(p t).val + 1‖) ∧
      ∀ t, zeroToRoundHalf b (p t) ∈ roundCover b true := by
  let h := cutoffHeight b
  let z := overlapProjectionZero outsideCrossingMark
  let y := (bandSliceToZero h).symm z
  let a := Real.sqrt (sliceAnnulusRadiusSq h 0)
  have ha : 0 < a := Real.sqrt_pos.mpr (sliceAnnulusRadiusSq_pos _ _)
  have ha₂ : a ^ 2 = h.val / 2 + 7 / 16 := by
    rw [Real.sq_sqrt (sliceAnnulusRadiusSq_pos _ _).le]
    simp [sliceAnnulusRadiusSq]
  have ha₁ : a < 1 := by
    nlinarith [h.property.2]
  have hz : z.val = (13 / 12 : ℝ) • Complex.I - 1 := outsideProjection_val
  obtain ⟨s, hs, he⟩ := bandStraighten_symm_outside_vertical h (13 / 12) (by norm_num)
  have hy : y.val = s • Complex.I - 1 := by
    change (bandStraighten.symm (h, z.val)).2 = _
    rw [hz, he]
  let e := exteriorAccess s a
  have hb := exteriorAccess_bounds hs ha (ha₁.le.trans hs.le)
  have hv (t : I) : e t ∈ (strandSlice h.val)ᶜ := by
    intro ht
    have hi : (e t).im = 0 := by
      rw [strandSlice_eq h] at ht
      rcases ht with H | H | H | H <;> rw [H] <;> simp
    exact (hb t).1.ne' hi
  let v : Slice h := sliceAnnularPoint h (0, 1)
  have hv' : v.val = a • Complex.I := sliceAnnularPoint_outer_val h
  have he₀ : y = ⟨s • Complex.I - 1, e.source ▸ hv 0⟩ := Subtype.ext hy
  have he₁ : v = ⟨a • Complex.I, e.target ▸ hv 1⟩ := Subtype.ext hv'
  let q : Path y v := (restrictPath e (strandSlice h.val)ᶜ hv).cast he₀ he₁
  let p : Path z (annularBaseZero b) :=
    (q.map (bandSliceToZero h).continuous).cast ((bandSliceToZero h).apply_symm_apply z).symm rfl
  have hp (t : I) : 0 < (p t).val.im ∧ 1 < ‖(p t).val + 1‖ := by
    change 0 < (bandStraighten (h, e t)).2.im ∧ 1 < ‖(bandStraighten (h, e t)).2 + 1‖
    exact bandStraighten_upper_outside h (hb t).1 (hb t).2.1
  refine ⟨p, hp, fun t ↦ ?_⟩
  have hq (t : I) : slicePlanarAuto h (q t) = q t := by
    apply Subtype.ext
    change slicePlanarHomeo h.val (e t) = e t
    rw [slicePlanarHomeo_apply]
    exact congrArg Prod.fst (planarize_slice_fixed _ _ (Or.inr (ha₂.ge.trans (hb t).2.2)))
  have heq : zeroToRoundHalf b (p t) = roundSliceLevel b h (cutoffHeight_le b) (q t) := by
    change roundSliceLevel b h (cutoffHeight_le b)
      (slicePlanarAuto h ((bandSliceToZero h).symm (bandSliceToZero h (q t)))) = _
    rw [Homeomorph.symm_apply_apply, hq]
  rw [heq]
  exact add_pos_of_pos_of_nonneg (hb t).1 (abs_nonneg _)

private theorem outsideMarkAnnularRoundPath_homotopic (b : Bool) :
    ∃ p : Path (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))
        (outsideCutoffAnnularBase b).val,
      (outsideMarkAnnularRoundPath b).Homotopic p ∧ ∀ t, p t ∈ roundCover b true := by
  obtain ⟨p, hp, hround⟩ := exists_roundAnnularAccess b
  let q := outsideMarkAnnularZeroPath b
  let y : OutsideZeroSlice := ⟨annularBaseZero b, (annularBaseZero_upper_outside b).2⟩
  let p' : Path outsideZeroMark y :=
    (restrictPath p {z : ZeroSlice | 1 < ‖z.val + 1‖} (fun t ↦ (hp t).2)).cast
      (Subtype.ext rfl) (Subtype.ext rfl)
  let q' : Path outsideZeroMark y :=
    (restrictPath q {z : ZeroSlice | 1 < ‖z.val + 1‖}
      (outsideMarkAnnularZeroPath_outside b)).cast
      (Subtype.ext rfl) (Subtype.ext rfl)
  let f : C(OutsideZeroSlice, roundHalf b) :=
    (zeroToRoundHalf b).comp (into {z : ZeroSlice | 1 < ‖z.val + 1‖})
  have h := outsideUpperAccess_homotopic q' p'
    (fun t ↦ (outsideMarkAnnularZeroPath_im_pos b t).le) (fun t ↦ (hp t).1.le)
  exact ⟨(p.map (zeroToRoundHalf b).continuous).cast rfl (zeroToRoundHalf_annularBaseZero b).symm,
    (h.map f).pathCast rfl (zeroToRoundHalf_annularBaseZero b).symm, hround⟩

private theorem outsideMarkToCutoffCircle_decomp (b : Bool) :
    outsideMarkToCutoffCircle b = (outsideMarkToRoundMark b).trans
      ((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous) :=
  Path.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- The positive-transverse access to the strand meridians gives the same based path
class in the native crossing half as the access to the exterior circuit
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkAnnularWhisker_eq (b : Bool)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b))
    (v : Arrow (roundStar b).center (cutoffCrossingCircleBase b)) :
    outsideMarkAnnularWhisker b l = outsideMarkWhisker b v := by
  obtain ⟨p, hp, hmem⟩ := outsideMarkAnnularRoundPath_homotopic b
  let X := roundCover b true
  let x : X := ⟨_, p.source ▸ hmem 0⟩
  let pp : Path x (outsideCutoffAnnularBase b) :=
    (restrictPath p _ hmem).cast (Subtype.ext rfl) (Subtype.ext rfl)
  let q := outsideCircuitCutoffTrace b
  let qq : Path x (cutoffCrossingCircleBase b) :=
    (restrictPath q _ (outsideCircuitCutoffTrace_mem b)).cast
      (Subtype.ext rfl) (Subtype.ext rfl)
  let : ContractibleSpace (roundCover b true) := roundCover_contractible b true
  let c : X := (roundStar b).center
  let l' : Arrow c (outsideCutoffAnnularBase b) := l
  let v' : Arrow c (cutoffCrossingCircleBase b) := v
  have heq : l' ▷ (Path.Homotopic.Quotient.mk pp).symm =
      v' ▷ (Path.Homotopic.Quotient.mk qq).symm :=
    Subsingleton.elim _ _
  let f := into (roundCover b true)
  let g := roundIntoSide b
  have he := congrArg (fun a : Arrow c x ↦ (a.map f).map g) heq
  change ((l' ▷ (Path.Homotopic.Quotient.mk pp).symm).map f).map g =
    ((v' ▷ (Path.Homotopic.Quotient.mk qq).symm).map f).map g at he
  simp only [OAI.AlgebraicTopology.VanKampen.map_trans,
    OAI.AlgebraicTopology.VanKampen.map_rev, ← Path.Homotopic.Quotient.mk_map] at he
  have hpp : (pp.map (into (roundCover b true)).continuous) = p := Path.ext rfl
  have hqq : (qq.map (into (roundCover b true)).continuous) = q := Path.ext rfl
  dsimp only [f, g] at he
  rw [hpp, hqq] at he
  change (l'.map f).map g ▷ (Path.Homotopic.Quotient.mk (p.map g.continuous)).symm =
    (v'.map f).map g ▷ (Path.Homotopic.Quotient.mk (q.map g.continuous)).symm at he
  rw [← Path.Homotopic.Quotient.eq.mpr (hp.map g)] at he
  rw [outsideMarkAnnularWhisker, outsideMarkWhisker, outsideMarkToAnnularBase_decomp,
    outsideMarkToCutoffCircle_decomp]
  simp only [Path.Homotopic.Quotient.mk_trans, rev_trans, ← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (· ▷ (Path.Homotopic.Quotient.mk (outsideMarkToRoundMark b)).symm) he

private theorem nativeSideAtOutside_annularLoop (b : Bool)
    (l : Arrow (roundStar b).center (outsideCutoffAnnularBase b))
    (v : Arrow (roundStar b).center (cutoffCrossingCircleBase b))
    (p : Path outsideMark outsideMark) :
    nativeSideAtOutside b v (mapBasedLoops ((overlapIntoSide b).comp outsideIntoOverlap)
      (outsideMarkAnnularWhisker b l) (toLoop (Path.Homotopic.Quotient.mk p))) =
      crossingChartStar.fromU (crossingChartStar.left () false (toLoop
        (Path.Homotopic.Quotient.mk p))) := by
  rw [outsideMarkAnnularWhisker_eq b l v, nativeSideAtOutside_fromOverlap,
    crossingChartStar_fromU_outside]

private theorem CrossingChartBases.capEquiv_outsideLoop (B : CrossingChartBases)
    (p : Path outsideMark outsideMark) :
    B.capEquiv (PresentedGroup.mk B.relators
      (B.upperWord (crossingChartStar.left () false (toLoop (Path.Homotopic.Quotient.mk p))))) =
      crossingChartCapEquiv (crossingChartStar.fromU (crossingChartStar.left () false
        (toLoop (Path.Homotopic.Quotient.mk p)))) := by
  rw [CrossingChartBases.capEquiv, MulEquiv.trans_apply, ← B.presentationEquiv_upper,
    MulEquiv.symm_apply_apply]

/-- With the same exterior basing as the crossing-disk circuit, the two upper cutoff
meridians have the indicated native vertex words in the cap presentation
(X, lines 947–955 and 1034–1039). -/
theorem CrossingChartBases.capEquiv_upperOutsideMeridians (B : CrossingChartBases)
    (A : OutsideCutoffInnerAccess true) (D : OutsideCutoffOuterAccess true)
    (l : Arrow (roundStar true).center (outsideCutoffAnnularBase true))
    (v : Arrow (roundStar true).center (cutoffCrossingCircleBase true)) :
    let r := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
    let read := fun p : Path outsideMark outsideMark ↦
      B.capEquiv (PresentedGroup.mk B.relators
        (B.upperWord (crossingChartStar.left () false (toLoop (Path.Homotopic.Quotient.mk p)))))
    read (outsideMarkedInnerMeridian true A) =
      crossingChartCapEquiv (nativeSideAtOutside true v
        (r⁻¹ * r⁻¹ * (nativeSideLetter true 1)⁻¹ * r * r)) ∧
      read (outsideMarkedOuterMeridian true D) =
        crossingChartCapEquiv (nativeSideAtOutside true v (nativeSideLetter true 1)) := by
  dsimp only
  constructor
  · rw [B.capEquiv_outsideLoop, ← nativeSideAtOutside_annularLoop true l v,
      outsideMarkedInnerMeridian_upper_word A l]
  · rw [B.capEquiv_outsideLoop, ← nativeSideAtOutside_annularLoop true l v,
      outsideMarkedOuterMeridian_upper_word D l]

/-- With the same exterior basing as the crossing-disk circuit, the two lower cutoff
meridians have the indicated native vertex words in the cap presentation
(X, lines 947–955 and 1034–1039). -/
theorem CrossingChartBases.capEquiv_lowerOutsideMeridians (B : CrossingChartBases)
    (A : OutsideCutoffInnerAccess false) (D : OutsideCutoffOuterAccess false)
    (l : Arrow (roundStar false).center (outsideCutoffAnnularBase false))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    let read := fun p : Path outsideMark outsideMark ↦
      B.capEquiv (PresentedGroup.mk B.relators
        (B.lowerWord (crossingChartStar.right () false (toLoop (Path.Homotopic.Quotient.mk p)))))
    read (outsideMarkedInnerMeridian false A) =
      crossingChartCapEquiv (nativeSideAtOutside false v (nativeSideLetter false 1)) ∧
      read (outsideMarkedOuterMeridian false D) =
        crossingChartCapEquiv (nativeSideAtOutside false v (nativeSideLetter false 0)⁻¹) := by
  dsimp only
  have lower (p : Path outsideMark outsideMark) :
      B.capEquiv (PresentedGroup.mk B.relators (B.lowerWord (crossingChartStar.right () false
        (toLoop (Path.Homotopic.Quotient.mk p))))) =
        crossingChartCapEquiv (nativeSideAtOutside false v
          (mapBasedLoops ((overlapIntoSide false).comp outsideIntoOverlap)
            (outsideMarkAnnularWhisker false l) (toLoop (Path.Homotopic.Quotient.mk p)))) := by
    rw [CrossingChartBases.capEquiv, MulEquiv.trans_apply, ← B.presentationEquiv_lower,
      MulEquiv.symm_apply_apply, crossingChartStar_fromV_outside,
      nativeSideAtOutside_annularLoop false l v]
  constructor
  · rw [lower, outsideMarkedInnerMeridian_lower_word A l]
  · rw [lower, outsideMarkedOuterMeridian_lower_word D l]


private abbrev OutsideComponent := Side ((closedBall (-1 : ℂ) 1)ᶜ)

private def outsideZeroInclusion : C(OutsideZeroSlice, OutsideComponent) :=
  ⟨fun z ↦ zeroOutsideSidePoint z.val z.property,
    (((continuous_subtypeVal.comp continuous_subtypeVal).prodMk
      (continuous_const (y := (0 : ℝ)))).subtype_mk _).subtype_mk _⟩

private theorem outsideZeroInclusion_mark : outsideZeroInclusion outsideZeroMark = outsideMark := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext outsideProjection_val rfl

private def basedExteriorLoop {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (m : Path y y) : Path x x := (p.trans m).trans p.symm

private def outsideCutoffAccessZero (b : Bool) {i : Fin 4}
    (B : StrandMeridianBall (cutoffHeight b) i)
    (q : Path (outsideCutoffRay b) (B.meridian 1)) :
    Path (annularBaseZero b) (bandSliceToZero (cutoffHeight b) (B.meridian 1)) :=
  (q.map (bandSliceToZero (cutoffHeight b)).continuous).cast
    (congrArg (bandSliceToZero (cutoffHeight b)) (outsideCutoffRay_eq b).symm) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem outsideMarkedCutoffMeridian_class (b : Bool) {i : Fin 4} (hi : 2 ≤ i.val)
    (B : StrandMeridianBall (cutoffHeight b) i)
    (q : Path (outsideCutoffRay b) (B.meridian 1))
    (hq : ∀ t, 0 ≤ (q t).val.im ∧ 1 < ‖(q t).val + 1‖)
    (hγ : ∀ t, 1 < ‖(basedExteriorLoop q B.meridianLoop t).val + 1‖) :
    ∃ p : Path outsideZeroMark (outsideBandMeridian hi B 1),
      (∀ t, 0 ≤ (p t).val.val.im) ∧
      Path.Homotopic.Quotient.mk (outsideMarkedCutoffLoop b
        (basedExteriorLoop q B.meridianLoop) hγ) =
      Path.Homotopic.Quotient.mk (((outsideMeridianZeroLoop hi B p).map
        outsideZeroInclusion.continuous).cast outsideZeroInclusion_mark.symm
          outsideZeroInclusion_mark.symm) := by
  let a := outsideMarkAnnularZeroPath b
  let d := outsideCutoffAccessZero b B q
  have hd (t : I) : 0 ≤ (d t).val.im ∧ 1 < ‖(d t).val + 1‖ := by
    change 0 ≤ (bandStraighten (cutoffHeight b, (q t).val)).2.im ∧
      1 < ‖(bandStraighten (cutoffHeight b, (q t).val)).2 + 1‖
    exact ⟨bandStraighten_outside_im_nonneg _ _ (hq t).2 (hq t).1,
      bandStraighten_outside _ (hq t).2⟩
  let y : OutsideZeroSlice := ⟨annularBaseZero b, (annularBaseZero_upper_outside b).2⟩
  let a' : Path outsideZeroMark y :=
    (restrictPath a {z : ZeroSlice | 1 < ‖z.val + 1‖}
      (outsideMarkAnnularZeroPath_outside b)).cast (Subtype.ext rfl) (Subtype.ext rfl)
  let d' : Path y (outsideBandMeridian hi B 1) :=
    (restrictPath d {z : ZeroSlice | 1 < ‖z.val + 1‖}
      (fun t ↦ (hd t).2)).cast (Subtype.ext rfl) (Subtype.ext rfl)
  let p := a'.trans d'
  let m := Circle.expLoop.map (outsideBandMeridian hi B).continuous
  let e := a'.trans (((d'.trans m).trans d'.symm).trans a'.symm)
  let f := outsideZeroInclusion
  have hp (t : I) : 0 ≤ (p t).val.val.im := by
    change 0 ≤ ((a'.trans d') t).val.val.im
    rw [Path.trans_apply]
    split_ifs
    · exact (outsideMarkAnnularZeroPath_im_pos b _).le
    · exact (hd _).1
  have he : outsideMarkedCutoffLoop b (basedExteriorLoop q B.meridianLoop) hγ =
      (e.map f.continuous).cast outsideZeroInclusion_mark.symm
        outsideZeroInclusion_mark.symm := by
    apply Path.ext
    funext t
    apply Subtype.ext
    apply Subtype.ext
    change ((outsideMarkedZeroLoop b (basedExteriorLoop q B.meridianLoop) t).val, (0 : ℝ)) =
      (((e t).val.val), 0)
    simp only [outsideMarkedZeroLoop, outsideCutoffLoopZero, basedExteriorLoop,
      Path.map_trans, ← Path.map_symm, Path.cast_coe, e, a', d', m, d, outsideCutoffAccessZero,
      Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  have he' : e.Homotopic (outsideMeridianZeroLoop hi B p) := by
    apply Path.Homotopic.Quotient.eq.mp
    change Path.Homotopic.Quotient.mk e =
      Path.Homotopic.Quotient.mk (p.trans (m.trans p.symm))
    simp only [e, p, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      rev_trans, Path.Homotopic.Quotient.trans_assoc]
  refine ⟨p, hp, ?_⟩
  rw [he]
  exact Path.Homotopic.Quotient.eq.mpr ((he'.map f).pathCast outsideZeroInclusion_mark.symm
    outsideZeroInclusion_mark.symm)

private theorem outsideMarkedCutoffMeridians_homotopic (b c : Bool) {i : Fin 4}
    (hi : 2 ≤ i.val) (B : StrandMeridianBall (cutoffHeight b) i)
    (D : StrandMeridianBall (cutoffHeight c) i)
    (q : Path (outsideCutoffRay b) (B.meridian 1))
    (r : Path (outsideCutoffRay c) (D.meridian 1))
    (hq : ∀ t, 0 ≤ (q t).val.im ∧ 1 < ‖(q t).val + 1‖)
    (hr : ∀ t, 0 ≤ (r t).val.im ∧ 1 < ‖(r t).val + 1‖)
    (hγ : ∀ t, 1 < ‖(basedExteriorLoop q B.meridianLoop t).val + 1‖)
    (hδ : ∀ t, 1 < ‖(basedExteriorLoop r D.meridianLoop t).val + 1‖) :
    (outsideMarkedCutoffLoop b (basedExteriorLoop q B.meridianLoop) hγ).Homotopic
      (outsideMarkedCutoffLoop c (basedExteriorLoop r D.meridianLoop) hδ) := by
  obtain ⟨a, ha, h₁⟩ := outsideMarkedCutoffMeridian_class b hi B q hq hγ
  obtain ⟨d, hd, h₂⟩ := outsideMarkedCutoffMeridian_class c hi D r hr hδ
  apply Path.Homotopic.Quotient.eq.mp
  rw [h₁, h₂]
  exact Path.Homotopic.Quotient.eq.mpr
    (((outsideMeridianZeroLoop_homotopic hi B D a d ha hd).map outsideZeroInclusion).pathCast
      outsideZeroInclusion_mark.symm outsideZeroInclusion_mark.symm)

/-- Given the two outer-strand accesses, their positive meridians agree at the original
outside overlap marking (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedOuterMeridian_homotopic (b c : Bool)
    (B : OutsideCutoffOuterAccess b) (D : OutsideCutoffOuterAccess c) :
    (outsideMarkedOuterMeridian b B).Homotopic (outsideMarkedOuterMeridian c D) :=
  outsideMarkedCutoffMeridians_homotopic b c (by decide) B.meridianBall D.meridianBall
    B.whisker D.whisker (fun t ↦ ⟨B.upper t, B.outside t⟩)
    (fun t ↦ ⟨D.upper t, D.outside t⟩)
    (outsideCutoffOuterMeridian_outside b B) (outsideCutoffOuterMeridian_outside c D)

private theorem outsideInnerAccess_bounds (b : Bool) (A : OutsideCutoffInnerAccess b)
    (t : I) :
    let w := ((outsideAnnularSpoke (cutoffHeight b)).trans A.whisker) t
    0 ≤ w.val.im ∧ 1 < ‖w.val + 1‖ := by
  dsimp only
  rw [Path.trans_apply]
  split_ifs
  · refine ⟨?_, outsideAnnularSpoke_outside _ _⟩
    change 0 ≤ (↑(Real.sqrt (sliceAnnulusRadiusSq (cutoffHeight b) _)) * Complex.I).im
    simp
  · exact ⟨A.upper _, A.outside _⟩

/-- Given the two inner positive strand accesses, their meridians agree at the original
outside overlap marking (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedInnerMeridian_homotopic (b c : Bool)
    (A : OutsideCutoffInnerAccess b) (D : OutsideCutoffInnerAccess c) :
    (outsideMarkedInnerMeridian b A).Homotopic (outsideMarkedInnerMeridian c D) :=
  outsideMarkedCutoffMeridians_homotopic b c (by decide) A.meridianBall D.meridianBall
    ((outsideAnnularSpoke (cutoffHeight b)).trans A.whisker)
    ((outsideAnnularSpoke (cutoffHeight c)).trans D.whisker)
    (outsideInnerAccess_bounds b A) (outsideInnerAccess_bounds c D)
    (outsideCutoffInnerMeridian_outside b A) (outsideCutoffInnerMeridian_outside c D)

private theorem outsideVertexImages_eq
    (lU : Arrow (roundStar true).center (outsideCutoffAnnularBase true))
    (lL : Arrow (roundStar false).center (outsideCutoffAnnularBase false))
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false))
    {p q : Path outsideMark outsideMark} (h : p.Homotopic q) :
    nativeSideAtOutside true u (mapBasedLoops ((overlapIntoSide true).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker true lU) (toLoop (Path.Homotopic.Quotient.mk p))) =
      nativeSideAtOutside false v (mapBasedLoops ((overlapIntoSide false).comp outsideIntoOverlap)
        (outsideMarkAnnularWhisker false lL) (toLoop (Path.Homotopic.Quotient.mk q))) := by
  rw [nativeSideAtOutside_annularLoop true lU u, nativeSideAtOutside_annularLoop false lL v,
    crossingChartStar_fromU_outside, crossingChartStar_fromU_outside]
  exact pathClass_eq (h.map (into {x : ChartLinkComplement |
    x ∈ crossingOverlap ∧ x.val.1 ∈ (closedBall (-1 : ℂ) 1)ᶜ}))

private theorem outsideNativeRelations
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    let w := nativeSideLetter true 0 * (nativeSideLetter true 1)⁻¹
    nativeSideAtOutside true u (nativeSideLetter true 1) =
      nativeSideAtOutside false v (nativeSideLetter false 0)⁻¹ ∧
    nativeSideAtOutside true u (w⁻¹ * w⁻¹ * (nativeSideLetter true 1)⁻¹ * w * w) =
      nativeSideAtOutside false v (nativeSideLetter false 1) := by
  obtain ⟨A⟩ := exists_outsideInnerMeridianAccess (cutoffHeight true)
  obtain ⟨B⟩ := exists_outsideOuterMeridianAccess (cutoffHeight true)
  obtain ⟨C⟩ := exists_outsideInnerMeridianAccess (cutoffHeight false)
  obtain ⟨D⟩ := exists_outsideOuterMeridianAccess (cutoffHeight false)
  let : ContractibleSpace (roundCover true true) := roundCover_contractible true true
  let : ContractibleSpace (roundCover false true) := roundCover_contractible false true
  let lU := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
    (X := roundCover true true) (roundStar true).center (outsideCutoffAnnularBase true))
  let lL := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
    (X := roundCover false true) (roundStar false).center (outsideCutoffAnnularBase false))
  have hout := outsideVertexImages_eq lU lL u v
    (outsideMarkedOuterMeridian_homotopic true false B D)
  rw [outsideMarkedOuterMeridian_upper_word B lU,
    outsideMarkedOuterMeridian_lower_word D lL] at hout
  have hin := outsideVertexImages_eq lU lL u v (outsideMarkedInnerMeridian_homotopic true false A C)
  rw [outsideMarkedInnerMeridian_upper_word A lU, outsideMarkedInnerMeridian_lower_word C lL] at hin
  exact ⟨hout, hin⟩

private theorem eliminateExteriorLetters {P Q G : Type*} [Group P] [Group Q] [Group G]
    (U : P →* G) (L : Q →* G) (u v : P) (a b : Q)
    (ho : U v = L a⁻¹)
    (hi : U ((u * v⁻¹)⁻¹ * (u * v⁻¹)⁻¹ * v⁻¹ * (u * v⁻¹) * (u * v⁻¹)) = L b) :
    let d := (U u * (U v)⁻¹) ^ 2
    L a = (U v)⁻¹ ∧ L b = d⁻¹ * (U v)⁻¹ * d := by
  rw [map_inv] at ho
  dsimp only
  refine ⟨inv_eq_iff_eq_inv.mp ho.symm, ?_⟩
  rw [← hi]
  simp only [map_mul, map_inv, pow_two, mul_inv_rev, inv_inv, mul_assoc]

private theorem lowerExteriorLettersAt {G : Type*} [Group G]
    (F : PathGroup ChartLinkComplement (crossingMark false) →* G)
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := F.comp (nativeSideAtOutside true u)
    let L := F.comp (nativeSideAtOutside false v)
    let d := (U (nativeSideLetter true 0) * (U (nativeSideLetter true 1))⁻¹) ^ 2
    L (nativeSideLetter false 0) = (U (nativeSideLetter true 1))⁻¹ ∧
      L (nativeSideLetter false 1) = d⁻¹ * (U (nativeSideLetter true 1))⁻¹ * d := by
  obtain ⟨hout, hin⟩ := outsideNativeRelations u v
  exact eliminateExteriorLetters (F.comp (nativeSideAtOutside true u))
    (F.comp (nativeSideAtOutside false v)) (nativeSideLetter true 0) (nativeSideLetter true 1)
    (nativeSideLetter false 0) (nativeSideLetter false 1) (congrArg F hout) (congrArg F hin)

/-- The two exterior strand relations eliminate the lower vertex letters in the actual
cap marking. The outer strand is the relation used with the inside outer strand for
lower cap 14 (X, lines 947–955 and 1034–1039). -/
theorem crossingChartCapEquiv_lowerExteriorLetters
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    type_of% (lowerExteriorLettersAt crossingChartCapEquiv.toMonoidHom u v) :=
  lowerExteriorLettersAt crossingChartCapEquiv.toMonoidHom u v

/-- The original outside overlap relation identifies the first lower letter with the
inverse second upper letter in the chart complement (X, lines 947–955 and 1034–1039). -/
theorem outsideOuterMeridian_lowerNativeLetter
    (u : Arrow (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Arrow (roundStar false).center (cutoffCrossingCircleBase false)) :
    nativeSideAtOutside false v (nativeSideLetter false 0) =
      (nativeSideAtOutside true u (nativeSideLetter true 1))⁻¹ :=
  (lowerExteriorLettersAt (MonoidHom.id _) u v).1

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
