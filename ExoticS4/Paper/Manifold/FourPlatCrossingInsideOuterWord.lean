import ExoticS4.Paper.Manifold.FourPlatCrossingInsideMarkNativeWords
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideOverlapBasis
import ExoticS4.Paper.Manifold.FourPlatCrossingExteriorWhiskers

/-!
# The inside strand meridians in the marked crossing cover

The normal semicircles and the cutoff basing agree in the native halves.
This identifies the two vertex words for each positive meridian of the
negative strand with the same based loop in the marked crossing cover.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def sideToRound (b : Bool) : C(coverSide b, roundHalf b) :=
  (heightHalfRound b).toContinuousMap.comp (heightHalfEquiv b).invFun

private theorem sideToRound_roundIntoSide (b : Bool) :
    (sideToRound b).comp (roundIntoSide b) = ContinuousMap.id (roundHalf b) := by
  apply ContinuousMap.ext
  intro z
  let x := (heightHalfRound b).symm z
  let y := (heightHalfEquiv b).toFun x
  have e : (heightHalfEquiv b).invFun y = x := Subtype.ext
    (congrArg (fun z : coverSide b ↦ z.val) (sideMotion_fixed b 1 y x.property))
  change heightHalfRound b ((heightHalfEquiv b).invFun y) = z
  rw [e, Homeomorph.apply_symm_apply]

private theorem sideToRound_section (b : Bool) (z : roundHalf b) :
    sideToRound b (roundIntoSide b z) = z :=
  ContinuousMap.congr_fun (sideToRound_roundIntoSide b) z

private theorem sideToRound_zero (b : Bool) (x : crossingOverlap)
    (hx : x.val.val.2 = 0) :
    sideToRound b (overlapIntoSide b x) = zeroToRoundHalf b (overlapProjectionZero x) := by
  have hcut : directed b x.val.val.2 ≤ cutoff := by
    rw [hx]
    cases b <;> norm_num [directed, cutoff]
  have e : (heightHalfEquiv b).invFun (overlapIntoSide b x) = cutoffOverlap b x := by
    apply Subtype.ext
    apply Subtype.ext
    rw [cutoffOverlap_coordinates]
    exact sideMotion_one_coordinates b (overlapIntoSide b x) hcut (overlapHeight x)
      (cutoffHeight b) rfl rfl
  change heightHalfRound b ((heightHalfEquiv b).invFun (overlapIntoSide b x)) = _
  rw [e]
  exact ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) x

private theorem insideZeroToRoundMark (b : Bool) :
    zeroToRoundHalf b (overlapProjectionZero insideMarkInOverlap) =
      (insideCutoffRoundMark b).val :=
  (ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) insideMarkInOverlap).symm

private abbrev insideIntoSide (b : Bool) : C(Side (ball (-1 : ℂ) 1), coverSide b) :=
  (overlapIntoSide b).comp insideComponentIntoOverlap

private theorem insideSideToRoundMark (b : Bool) :
    sideToRound b (insideIntoSide b insideMark) = (insideCutoffRoundMark b).val :=
  (sideToRound_zero b insideMarkInOverlap rfl).trans (insideZeroToRoundMark b)

private theorem transport_vertical_pos (h k : Height) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧
      (bandStraighten.symm (k, (bandStraighten (h, r • Complex.I - 1)).2)).2 =
        s • Complex.I - 1 := by
  rcases lt_trichotomy r 1 with hl | he | hh
  · obtain ⟨s, hs, e⟩ := bandStraighten_transport_vertical h k ⟨hr, hl⟩
    exact ⟨s, hs.1, e⟩
  · subst r
    have hc : ‖(1 : ℝ) • Complex.I - 1 + 1‖ = 1 := by simp
    rw [bandStraighten_crossing_circle h _ hc, ← bandStraighten_crossing_circle k _ hc]
    exact ⟨1, one_pos, congrArg Prod.snd (bandStraighten.symm_apply_apply (k, _))⟩
  · obtain ⟨s, hs, e⟩ := bandStraighten_outside_vertical h r hh
    rw [e]
    obtain ⟨u, hu, e'⟩ := bandStraighten_symm_outside_vertical k s hs
    exact ⟨u, zero_lt_one.trans hu, e'⟩

private theorem heightHalfRound_vertical_mem (b : Bool) (x : heightHalf b) {r : ℝ}
    (hr : 0 < r) (hz : x.val.val.1 = r • Complex.I - 1) (hh : x.val.val.2 ≤ 1 / 12) :
    heightHalfRound b x ∈ roundCover b true := by
  have hfix : planarize x.val.val = x.val.val := planarize_slice_fixed _ _ (Or.inr (by
    have hre : x.val.val.1.re = -1 := by simp [hz, Complex.real_smul]
    rw [Complex.normSq_apply, hre]
    nlinarith [sq_nonneg x.val.val.1.im]))
  change 0 < (planarize x.val.val).1.im + roundGap _
  rw [hfix, hz]
  have him : (r • Complex.I - 1).im = r := by simp [Complex.real_smul]
  rw [him]
  exact add_pos_of_pos_of_nonneg hr (abs_nonneg _)

private theorem sideToRound_vertical_mem (b : Bool) (x : coverSide b) {r : ℝ}
    (hr : 0 < r) (hz : x.val.val.1 = r • Complex.I - 1)
    (hh : |x.val.val.2| ≤ 1 / 12) (hb : 0 ≤ directed b x.val.val.2) :
    sideToRound b x ∈ roundCover b true := by
  let y := (heightHalfEquiv b).invFun x
  by_cases hc : cutoff ≤ directed b x.val.val.2
  · have hy : y.val.val = x.val.val := congrArg (fun z : coverSide b ↦ z.val.val)
      (sideMotion_fixed b 1 x hc)
    exact heightHalfRound_vertical_mem b y hr ((congrArg Prod.fst hy).trans hz)
      ((congrArg Prod.snd hy).trans_le (le_abs_self _ |>.trans hh))
  · have h : x.val.val.2 ∈ Height := by
      have hu := lt_of_not_ge hc
      cases b <;> simp [Height, directed] at hu hb ⊢ <;>
        constructor <;> linarith [show cutoff = 1 / 24 by rfl]
    let k := cutoffHeight b
    let h₀ : Height := ⟨x.val.val.2, h⟩
    have hy : y.val.val =
      ((bandStraighten.symm (k, (bandStraighten (h₀, x.val.val.1)).2)).2, k.val) :=
      sideMotion_one_coordinates b x (le_of_not_ge hc) h₀ k rfl rfl
    obtain ⟨s, hs, he⟩ := transport_vertical_pos h₀ k hr
    rw [← hz] at he
    exact heightHalfRound_vertical_mem b y hs ((congrArg Prod.fst hy).trans he)
      ((congrArg Prod.snd hy).trans_le k.property.2.le)

private def normalAccess : (b : Bool) →
    Path (overlapIntoSide b (outsideIntoOverlap outsideMark)) (insideIntoSide b insideMark)
  | false => restrictPath crossingLowerArc crossingLower crossingLowerArc_mem
  | true => restrictPath crossingUpperArc.symm crossingUpper
      (fun t ↦ crossingUpperArc_mem (unitInterval.symm t))

private def normalPhase (b : Bool) (t : I) : Circle :=
  if b then twistBoxLeftHalfCircle (unitInterval.symm t) else twistBoxRightHalfCircle t

private theorem normalAccess_coordinates (b : Bool) (t : I) :
    (normalAccess b t).val.val =
      ((1 - (normalPhase b t : ℂ).re / 12) • Complex.I - 1, (normalPhase b t : ℂ).im / 12) := by
  cases b <;> rfl

private theorem normalAccess_round_mem (b : Bool) (t : I) :
    sideToRound b (normalAccess b t) ∈ roundCover b true := by
  let z := (normalPhase b t : ℂ)
  have he := normalAccess_coordinates b t
  have hr := (Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe (normalPhase b t))
  have hi := (Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe (normalPhase b t))
  refine sideToRound_vertical_mem b (normalAccess b t) (r := 1 - z.re / 12)
    (by linarith [(abs_le.mp hr).2]) (congrArg Prod.fst he) ?_ ?_
  · rw [congrArg Prod.snd he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    exact (div_le_div_iff_of_pos_right (by norm_num)).mpr hi
  · cases b
    · change 0 ≤ -((Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im / 12)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le t.property.1)
          (mul_le_of_le_one_right Real.pi_pos.le t.property.2))) (by norm_num))
    · change 0 ≤ (crossingUpperArc (unitInterval.symm t)).val.2
      change 0 ≤ (Circle.exp (Real.pi * ((unitInterval.symm t : I) : ℝ)) : ℂ).im / 12
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (unitInterval.symm t).property.1)
        (mul_le_of_le_one_right Real.pi_pos.le (unitInterval.symm t).property.2)) (by norm_num)

private theorem outsideMarkToRoundMark_round_mem (b : Bool) (t : I) :
    sideToRound b (outsideMarkToRoundMark b t) ∈ roundCover b true := by
  have hv (h : Height) : ∃ r : ℝ, 0 < r ∧ shiftHorizontal outsideCrossingMark h =
      r • Complex.I - 1 := by
    have hx : outsideCrossingMark.val.val.1 = (13 / 12 : ℝ) • Complex.I - 1 :=
      congrArg (fun z : ChartLinkComplement ↦ z.val.1) outsideCrossingMark_val
    unfold shiftHorizontal
    rw [hx]
    exact transport_vertical_pos (overlapHeight outsideCrossingMark) h (by norm_num)
  obtain ⟨r, hr, hz⟩ : ∃ r : ℝ, 0 < r ∧
      (outsideMarkToRoundMark b t).val.val.1 = r • Complex.I - 1 := hv _
  have hh : (outsideMarkToRoundMark b t).val.val.2 = (t : ℝ) * directed b cutoff := by
    change (1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * directed b cutoff = _
    ring
  apply sideToRound_vertical_mem b _ hr hz
  · rw [hh, abs_mul, abs_of_nonneg t.property.1]
    have hcut : |directed b cutoff| = cutoff := by cases b <;> norm_num [directed, cutoff]
    rw [hcut]
    linarith [mul_le_of_le_one_left (show 0 ≤ cutoff by norm_num [cutoff]) t.property.2,
      show cutoff = 1 / 24 by rfl]
  · rw [hh]
    cases b <;> simp [directed, cutoff, t.property.1]

private theorem outsideMarkToCutoffCircle_round_mem (b : Bool) (t : I) :
    sideToRound b (outsideMarkToCutoffCircle b t) ∈ roundCover b true := by
  have he : outsideMarkToCutoffCircle b = (outsideMarkToRoundMark b).trans
      ((outsideCircuitCutoffTrace b).map (roundIntoSide b).continuous) := Path.ext rfl
  rw [he, Path.trans_apply]
  split_ifs
  · exact outsideMarkToRoundMark_round_mem b _
  · change sideToRound b (roundIntoSide b (outsideCircuitCutoffTrace b _)) ∈ roundCover b true
    rw [sideToRound_section]
    exact outsideCircuitCutoffTrace_mem b _

private def nativeInsideAccess (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path (nativeSideMark b) (insideIntoSide b insideMark) :=
  ((v.map (into (roundCover b true)).continuous).map (roundIntoSide b).continuous).trans
    ((outsideMarkToCutoffCircle b).symm.trans (normalAccess b))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeInsideAccess_class (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path.Homotopic.Quotient.mk (nativeInsideAccess b v) =
      outsideMarkWhisker b (Path.Homotopic.Quotient.mk v) ▷
        Path.Homotopic.Quotient.mk (normalAccess b) := by
  unfold nativeInsideAccess outsideMarkWhisker
  simp only [← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeInsideAccess_round_mem (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) (t : I) :
    sideToRound b (nativeInsideAccess b v t) ∈ roundCover b true := by
  unfold nativeInsideAccess
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · change sideToRound b (roundIntoSide b (v _).val) ∈ roundCover b true
    rw [sideToRound_section]
    exact Subtype.property _
  · exact outsideMarkToCutoffCircle_round_mem b _
  · exact normalAccess_round_mem b _

private theorem sideToRound_nativeMark (b : Bool) :
    sideToRound b (nativeSideMark b) = roundHalfMark b 2 :=
  sideToRound_section b (roundHalfMark b 2)

private def nativeInsideRoundAccess (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    Path (roundStar b).center (insideCutoffRoundMark b) :=
  (restrictPath ((nativeInsideAccess b v).map (sideToRound b).continuous) (roundCover b true)
    (nativeInsideAccess_round_mem b v)).cast
      (Subtype.ext (sideToRound_nativeMark b).symm) (Subtype.ext (insideSideToRoundMark b).symm)

private theorem sideToRound_map_injective (b : Bool) (x : coverSide b) :
    Function.Injective (fun p : Arrow x x ↦ p.map (sideToRound b)) := by
  let e := (heightHalfEquiv b).symm.trans (heightHalfRound b).toHomotopyEquiv
  intro p q h
  have H := (e.fundamentalGroup_map_bijective x).1
    (congrArg FundamentalGroup.fromPath h)
  exact congrArg FundamentalGroup.toPath H

private theorem cutoffTrace_retract (b : Bool) (x : crossingOverlap)
    (hx : x.val.val.2 = 0) (t : I) :
    (heightHalfEquiv b).invFun (cutoffMarkTrace b x t) = cutoffOverlap b x := by
  let k := cutoffHeight b
  let h : Height := ⟨(1 - t.val) * (overlapHeight x).val + t.val * k.val,
    (convex_Ioo (-1 / 12 : ℝ) (1 / 12)) (overlapHeight x).property k.property
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩
  let y := cutoffMarkTrace b x t
  have hy : y.val.val = (shiftHorizontal x h, h.val) := rfl
  have hh : h.val = t.val * k.val := by
    change (1 - t.val) * x.val.val.2 + t.val * k.val = _
    rw [hx, mul_zero, zero_add]
  have hcut : directed b y.val.val.2 ≤ cutoff := by
    rw [hy, hh]
    cases b <;> simp [k, cutoffHeight, directed, cutoff] <;> linarith [t.property.2]
  have hshift : (bandStraighten (h, shiftHorizontal x h)).2 =
      (bandStraighten (overlapHeight x, x.val.val.1)).2 := by
    have H := congrArg (fun q : Height × ℂ ↦ q.2) (bandStraighten.apply_symm_apply
      (h, (bandStraighten (overlapHeight x, x.val.val.1)).2))
    exact H
  apply Subtype.ext
  apply Subtype.ext
  rw [cutoffOverlap_coordinates]
  change (sideMotion b (1, y)).val.val = _
  rw [sideMotion_one_coordinates b y hcut h k (congrArg Prod.snd hy).symm rfl]
  rw [congrArg Prod.fst hy, hshift]

private theorem insideCutoffTrace_round (b : Bool) (t : I) :
    sideToRound b (cutoffMarkTrace b insideMarkInOverlap t) = (insideCutoffRoundMark b).val := by
  change heightHalfRound b ((heightHalfEquiv b).invFun
    (cutoffMarkTrace b insideMarkInOverlap t)) = _
  rw [cutoffTrace_retract b insideMarkInOverlap rfl t]
  exact (ContinuousMap.congr_fun (cutoffOverlap_eq_zero b) insideMarkInOverlap).trans
    (insideZeroToRoundMark b)

private theorem sideToRound_arrow_injective (b : Bool) (x y : coverSide b) :
    Function.Injective (fun p : Arrow x y ↦ p.map (sideToRound b)) := by
  intro p q hpq
  change p.map (sideToRound b) = q.map (sideToRound b) at hpq
  have h : p ▷ q.symm = q ▷ q.symm := by
    apply sideToRound_map_injective b x
    change (p ▷ q.symm).map (sideToRound b) = (q ▷ q.symm).map (sideToRound b)
    rw [map_trans, map_trans, hpq]
  have hs := congrArg (fun a : Arrow x x ↦ a ▷ q) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] using hs

set_option backward.isDefEq.respectTransparency false in
private theorem insideWhisker_eq (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b)) :
    let l := Path.Homotopic.Quotient.mk (nativeInsideRoundAccess b v)
    insideNativeMarkWhisker b l = Path.Homotopic.Quotient.mk (nativeInsideAccess b v) := by
  let R := nativeInsideRoundAccess b v
  let S := ((R.map (into (roundCover b true)).continuous).map
    (roundIntoSide b).continuous).cast rfl
      (congrArg (heightHalfEquiv b).toFun
        ((heightHalfRound b).symm_apply_apply (cutoffOverlap b insideMarkInOverlap))).symm
  let P := S.trans (cutoffMarkTrace b insideMarkInOverlap).symm
  have hP : Path.Homotopic.Quotient.mk P =
      insideNativeMarkWhisker b (Path.Homotopic.Quotient.mk R) := by
    rw [insideNativeMarkWhisker]
    simp only [P, S, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map]
  change _ = Path.Homotopic.Quotient.mk (nativeInsideAccess b v)
  rw [← hP]
  apply sideToRound_arrow_injective b
  change (Path.Homotopic.Quotient.mk P).map (sideToRound b) =
    (Path.Homotopic.Quotient.mk (nativeInsideAccess b v)).map (sideToRound b)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  have hm (t : I) : sideToRound b (P t) ∈ roundCover b true := by
    simp only [P, Path.trans_apply, Path.symm_apply, S, Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    split_ifs
    · rw [sideToRound_section]
      exact Subtype.property _
    · rw [insideCutoffTrace_round]
      exact (insideCutoffRoundMark b).property
  let P' := restrictPath (P.map (sideToRound b).continuous) (roundCover b true) hm
  let Q' := restrictPath ((nativeInsideAccess b v).map (sideToRound b).continuous)
    (roundCover b true) (nativeInsideAccess_round_mem b v)
  let : ContractibleSpace (roundCover b true) := roundCover_contractible b true
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic P' Q').map (into (roundCover b true)))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeSideAtOutside_normal (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b))
    (g : crossingChartStar.OverlapGroup () true) :
    nativeSideAtOutside b (Path.Homotopic.Quotient.mk v)
      (mapBasedLoops (insideIntoSide b)
        (outsideMarkWhisker b (Path.Homotopic.Quotient.mk v) ▷
          Path.Homotopic.Quotient.mk (normalAccess b)) g) =
      mapBasedLoops ((into (coverSide b)).comp (insideIntoSide b))
        ((Path.Homotopic.Quotient.mk (normalAccess b)).map (into (coverSide b))) g := by
  rw [← MonoidHom.comp_apply, nativeSideAtOutside, mapBasedLoops_comp, map_trans, map_rev,
    left_cancelled]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem crossingChartStar_fromU_inside (g : crossingChartStar.OverlapGroup () true) :
    crossingChartStar.fromU (crossingChartStar.left () true g) =
      mapBasedLoops ((into (coverSide true)).comp (insideIntoSide true))
        ((Path.Homotopic.Quotient.mk (normalAccess true)).map (into (coverSide true))) g := by
  rw [StarCover.fromU, StarCover.left, ← MonoidHom.comp_apply, mapBasedLoops_comp,
    Path.Homotopic.Quotient.refl_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem crossingChartStar_fromV_inside (g : crossingChartStar.OverlapGroup () true) :
    crossingChartStar.fromV () (crossingChartStar.right () true g) =
      mapBasedLoops ((into (coverSide false)).comp (insideIntoSide false))
        ((Path.Homotopic.Quotient.mk (normalAccess false)).map (into (coverSide false))) g := by
  rw [StarCover.fromV, StarCover.right, ← MonoidHom.comp_apply, mapBasedLoops_comp]
  have h : crossingChartStar.connectingPath () crossingChartStar.preferred =
      Path.Homotopic.Quotient.refl crossingChartStar.basepoint := by
    change (Path.Homotopic.Quotient.mk (Path.refl crossingChartStar.center)).map
      (into crossingUpper) ▷
      ((Path.Homotopic.Quotient.mk (Path.refl (crossingChartStar.sideBasepoint ()))).map
        (into crossingLower)).symm = _
    simp only [Path.Homotopic.Quotient.mk_refl, map_refl, rev_refl,
      Path.Homotopic.Quotient.refl_trans]
    rfl
  rw [h, Path.Homotopic.Quotient.refl_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem insideNativeOverlapMap_atOutside (b : Bool)
    (v : Path (roundStar b).center (cutoffCrossingCircleBase b))
    (g : crossingChartStar.OverlapGroup () true) :
    nativeSideAtOutside b (Path.Homotopic.Quotient.mk v)
      (insideNativeOverlapMap b (Path.Homotopic.Quotient.mk (nativeInsideRoundAccess b v)) g) =
      mapBasedLoops ((into (coverSide b)).comp (insideIntoSide b))
        ((Path.Homotopic.Quotient.mk (normalAccess b)).map (into (coverSide b))) g := by
  rw [insideNativeOverlapMap, insideWhisker_eq, nativeInsideAccess_class]
  exact nativeSideAtOutside_normal b v g

set_option backward.isDefEq.respectTransparency false in
/-- For the positive meridian of the negative inner strand, the two native words from
the cutoff projections are identified in the link complement along the normal semicircles
(X, lines 947–955 and 1034–1039). -/
theorem insideInnerMeridian_chart_relation
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
    let q : PathGroup ChartLinkComplement (crossingMark false) :=
      crossingChartStar.stableLetter () true
    let d := (U (nativeSideLetter true 0) * (U (nativeSideLetter true 1))⁻¹) ^ 2
    q⁻¹ * (d⁻¹ * U (nativeSideLetter true 0) * d) * q = (L (nativeSideLetter false 1))⁻¹ := by
  obtain ⟨W, _, hW, _, _⟩ := exists_insideOverlapMeridianBasis 1 zero_lt_one
  let g : crossingChartStar.OverlapGroup () true :=
    MulOpposite.op ((W 1).overlapMeridianClass (by decide) (hW 1).2.1)
  obtain ⟨hlo, hup⟩ := insideMarkNativeMeridianWords (W 0) (W 1) (hW 0).2.1 (hW 1).2.1
  have hu := (hup (Path.Homotopic.Quotient.mk (nativeInsideRoundAccess true u))).2
  have hv := (hlo (Path.Homotopic.Quotient.mk (nativeInsideRoundAccess false v))).2
  change insideNativeOverlapMap false _ g = _ at hv
  change insideNativeOverlapMap true _ g = _ at hu
  let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
  let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
  let q : PathGroup ChartLinkComplement (crossingMark false) :=
    crossingChartStar.stableLetter () true
  let d := (U (nativeSideLetter true 0) * (U (nativeSideLetter true 1))⁻¹) ^ 2
  have hU : crossingChartStar.fromU (crossingChartStar.left () true g) =
      d⁻¹ * U (nativeSideLetter true 0) * d := by
    rw [crossingChartStar_fromU_inside, ← insideNativeOverlapMap_atOutside true u, hu]
    simp only [U, d, map_mul, map_inv, map_pow, map_zpow, zpow_neg]
    rfl
  have hL : crossingChartStar.fromV () (crossingChartStar.right () true g) =
      (L (nativeSideLetter false 1))⁻¹ := by
    rw [crossingChartStar_fromV_inside, ← insideNativeOverlapMap_atOutside false v, hv, map_inv]
  have h := crossingChartStar.compat () true g
  rw [hU, hL, MulAut.conj_apply] at h
  change d⁻¹ * U (nativeSideLetter true 0) * d = q * (L (nativeSideLetter false 1))⁻¹ * q⁻¹ at h
  change q⁻¹ * (d⁻¹ * U (nativeSideLetter true 0) * d) * q = (L (nativeSideLetter false 1))⁻¹
  rw [h]
  group

set_option backward.isDefEq.respectTransparency false in
/-- The negative outer strand meridian in the marked crossing presentation is represented
by the inverse first upper letter and the first lower letter, with the normal semicircles
as the paths to the inside overlap (X, lines 947–955 and 1034–1039). -/
theorem insideOuterMeridian_nativeWords
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false))
    (W : InsideMeridianWhisker crossingZeroHeight 0)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    let g : crossingChartStar.OverlapGroup () true :=
      MulOpposite.op (W.overlapMeridianClass (by decide) hW)
    crossingChartStar.fromU (crossingChartStar.left () true g) =
      (nativeSideAtOutside true (Path.Homotopic.Quotient.mk u) (nativeSideLetter true 0))⁻¹ ∧
    crossingChartStar.fromV () (crossingChartStar.right () true g) =
      nativeSideAtOutside false (Path.Homotopic.Quotient.mk v) (nativeSideLetter false 0) := by
  obtain ⟨V, _, hV, _, _⟩ := exists_insideOverlapMeridianBasis 1 zero_lt_one
  obtain ⟨hlo, hup⟩ := insideMarkNativeMeridianWords W (V 1) hW (hV 1).2.1
  dsimp only
  constructor
  · rw [crossingChartStar_fromU_inside, ← insideNativeOverlapMap_atOutside true u,
      (hup _).1, map_inv]
  · rw [crossingChartStar_fromV_inside, ← insideNativeOverlapMap_atOutside false v, (hlo _).1]

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked cover identifies the two outer inside words by conjugation
with its nonpreferred stable letter (X, lines 947–955 and 1034–1039). -/
theorem insideOuterMeridian_chart_relation
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
    let q : PathGroup ChartLinkComplement (crossingMark false) :=
      crossingChartStar.stableLetter () true
    (U (nativeSideLetter true 0))⁻¹ = q * L (nativeSideLetter false 0) * q⁻¹ := by
  obtain ⟨V, _, hV, _, _⟩ := exists_insideOverlapMeridianBasis 1 zero_lt_one
  let W : InsideMeridianWhisker crossingZeroHeight 0 := V 0
  have hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1 := (hV 0).2.1
  let g : crossingChartStar.OverlapGroup () true :=
    MulOpposite.op (W.overlapMeridianClass (by decide) hW)
  obtain ⟨hu, hv⟩ := insideOuterMeridian_nativeWords u v W hW
  exact hu.symm.trans ((crossingChartStar.compat () true g).trans
    (congrArg (MulAut.conj (crossingChartStar.stableLetter () true)) hv))

private theorem conjugateInverseWord {G : Type*} [Group G]
    (q u l : G) (h : u⁻¹ = q * l * q⁻¹) : q⁻¹ * u⁻¹ * q = l := by
  rw [h]
  group

set_option backward.isDefEq.respectTransparency false in
/-- The two physical outer meridians identify the inverse upper native letters
by conjugation with the inverse of the nonpreferred stable letter
(X, lines 1034–1039). -/
theorem outerMeridians_chart_relation
    (u : Path (roundStar true).center (cutoffCrossingCircleBase true))
    (v : Path (roundStar false).center (cutoffCrossingCircleBase false)) :
    let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
    let q : PathGroup ChartLinkComplement (crossingMark false) :=
      crossingChartStar.stableLetter () true
    q⁻¹ * (U (nativeSideLetter true 0))⁻¹ * q = (U (nativeSideLetter true 1))⁻¹ := by
  let U := nativeSideAtOutside true (Path.Homotopic.Quotient.mk u)
  let L := nativeSideAtOutside false (Path.Homotopic.Quotient.mk v)
  let q : PathGroup ChartLinkComplement (crossingMark false) :=
    crossingChartStar.stableLetter () true
  change q⁻¹ * (U (nativeSideLetter true 0))⁻¹ * q = (U (nativeSideLetter true 1))⁻¹
  have h := insideOuterMeridian_chart_relation u v
  have hL := outsideOuterMeridian_lowerNativeLetter (Path.Homotopic.Quotient.mk u)
    (Path.Homotopic.Quotient.mk v)
  exact (conjugateInverseWord q (U (nativeSideLetter true 0)) (L (nativeSideLetter false 0))
    h).trans hL

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
