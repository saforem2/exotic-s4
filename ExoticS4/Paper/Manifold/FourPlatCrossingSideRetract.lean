import ExoticS4.Paper.Manifold.FourPlatCrossingBandStraighten
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Deformation into the two strict height halves

Use the height-preserving band chart to move the actual points of each
crossing cover region off the central crossing. The horizontal motion
keeps the original circle fixed, and the interval motion fixes points
already beyond the chosen strict positive or negative height.
-/

open TauCeti Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The selected region of the actual crossing cover. -/
abbrev coverSide (upper : Bool) : Set ChartLinkComplement :=
  if upper then crossingUpper else crossingLower

/-- Read height positively towards the selected side. -/
def directed (upper : Bool) (x : ℝ) : ℝ := if upper then x else -x

private theorem directed_directed (b : Bool) (x : ℝ) : directed b (directed b x) = x := by
  cases b <;> simp [directed]

private theorem directed_abs (b : Bool) (x : ℝ) : |directed b x| = |x| := by
  cases b <;> simp [directed]

private theorem continuous_directed (b : Bool) : Continuous (directed b) := by
  cases b
  · exact continuous_neg
  · exact continuous_id

private theorem directed_zero (b : Bool) : directed b 0 = 0 := by
  cases b <;> simp [directed]

private theorem mem_coverSide (b : Bool) (x : ChartLinkComplement) :
    x ∈ coverSide b ↔ 0 < directed b x.val.2 ∨ x ∈ crossingOverlap := by
  cases b <;> simp [coverSide, directed, crossingUpper, crossingLower] <;> rfl

/-- The height beyond which no point is moved, measured positively towards the chosen side. -/
def cutoff : ℝ := 1 / 24

/-- The strict height half reached by the deformation. -/
def heightHalf (b : Bool) : Set ChartLinkComplement := {x | cutoff ≤ directed b x.val.2}

private theorem heightHalf_subset (b : Bool) : heightHalf b ⊆ coverSide b := by
  intro x hx
  have hh : cutoff ≤ directed b x.val.2 := hx
  exact (mem_coverSide b x).2 (Or.inl ((show 0 < cutoff by norm_num [cutoff]).trans_le hh))

private def across (q : (Height × Height) × ℂ) : ℂ :=
  (bandStraighten.symm (q.1.2,(bandStraighten (q.1.1,q.2)).2)).2

private theorem continuous_across : Continuous across := by
  exact continuous_snd.comp (bandStraighten.symm.continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp (bandStraighten.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))))

private theorem across_same (a : Height) (w : ℂ) : across ((a,a),w) = w := by
  change (bandStraighten.symm (bandStraighten (a,w))).2 = w
  rw [Homeomorph.symm_apply_apply]

private theorem across_strand (a b : Height) (w : ℂ) :
    across ((a,b),w) ∈ strandSlice b.val ↔ w ∈ strandSlice a.val := by
  rw [← bandStraighten_strandSlice b, ← bandStraighten_strandSlice a]
  have h := congrArg Prod.snd (bandStraighten.apply_symm_apply (b,(bandStraighten (a,w)).2))
  change (bandStraighten (b,across ((a,b),w))).2 = (bandStraighten (a,w)).2 at h
  rw [h]

private theorem across_circle (a b : Height) (w : ℂ) :
    ‖across ((a,b),w) + 1‖ = 1 ↔ ‖w + 1‖ = 1 := by
  rw [← bandStraighten_norm_one_iff b (across ((a,b),w)), ← bandStraighten_norm_one_iff a w]
  have h := congrArg Prod.snd (bandStraighten.apply_symm_apply (b,(bandStraighten (a,w)).2))
  change (bandStraighten (b,across ((a,b),w))).2 = (bandStraighten (a,w)).2 at h
  rw [h]

private abbrev nearSide (b : Bool) := {q : I × coverSide b | directed b q.2.val.val.2 ≤ cutoff}

private theorem oldBand (b : Bool) (q : nearSide b) : q.val.2.val.val.2 ∈ Height := by
  obtain ⟨⟨t,x⟩, hcut⟩ := q
  rcases (mem_coverSide b x.val).1 x.property with h | h
  · have hc : directed b x.val.val.2 ≤ cutoff := hcut
    have ha : |directed b x.val.val.2| < 1 / 12 := by
      rw [abs_of_pos h]
      linarith [show cutoff = 1 / 24 by rfl]
    rw [directed_abs] at ha
    exact ⟨by linarith [(abs_lt.mp ha).1],(abs_lt.mp ha).2⟩
  · have hh : |x.val.val.2| < 1 / 12 := h.1
    exact ⟨by linarith [(abs_lt.mp hh).1],(abs_lt.mp hh).2⟩

private def newDirected (b : Bool) (q : nearSide b) : ℝ :=
  directed b q.val.2.val.val.2 +
    q.val.1.val * (cutoff - directed b q.val.2.val.val.2)

private theorem newDirected_bounds (b : Bool) (q : nearSide b) :
    directed b q.val.2.val.val.2 ≤ newDirected b q ∧ newDirected b q ≤ cutoff := by
  have h : 0 ≤ cutoff - directed b q.val.2.val.val.2 := sub_nonneg.mpr q.property
  have h₀ := mul_nonneg q.val.1.property.1 h
  have h₁ := mul_le_of_le_one_left h q.val.1.property.2
  unfold newDirected
  constructor <;> linarith

private theorem newBand (b : Bool) (q : nearSide b) : directed b (newDirected b q) ∈ Height := by
  have hh : |q.val.2.val.val.2| < 1 / 12 := abs_lt.mpr
    ⟨by linarith [(oldBand b q).1],(oldBand b q).2⟩
  rw [← directed_abs b] at hh
  have h₁ := (abs_lt.mp hh).1.trans_le (newDirected_bounds b q).1
  have h₂ : newDirected b q < 1 / 12 := (newDirected_bounds b q).2.trans_lt (by norm_num [cutoff])
  have ha : |directed b (newDirected b q)| < 1 / 12 := by
    rw [directed_abs]
    exact abs_lt.mpr ⟨h₁,h₂⟩
  exact ⟨by linarith [(abs_lt.mp ha).1],(abs_lt.mp ha).2⟩

private def localMotion (b : Bool) (q : nearSide b) : ℂ × ℝ :=
  (across ((⟨q.val.2.val.val.2,oldBand b q⟩,⟨directed b (newDirected b q),newBand b q⟩),
      q.val.2.val.val.1), directed b (newDirected b q))

private theorem continuous_localMotion (b : Bool) : Continuous (localMotion b) := by
  let hx : Continuous (fun q : nearSide b ↦ q.val.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))
  have ho : Continuous (fun q : nearSide b ↦ q.val.2.val.val.2) := continuous_snd.comp hx
  have hdir := (continuous_directed b).comp ho
  have ht : Continuous (fun q : nearSide b ↦ q.val.1.val) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hn : Continuous (fun q : nearSide b ↦ directed b (newDirected b q)) :=
    (continuous_directed b).comp (hdir.add (ht.mul (continuous_const.sub hdir)))
  exact (continuous_across.comp (((ho.subtype_mk _).prodMk (hn.subtype_mk _)).prodMk
    (continuous_fst.comp hx))).prodMk hn

private theorem localMotion_fixed (b : Bool) (q : nearSide b)
    (hq : directed b q.val.2.val.val.2 = cutoff ∨ q.val.1 = 0) :
    localMotion b q = q.val.2.val.val := by
  have he : newDirected b q = directed b q.val.2.val.val.2 := by
    rcases hq with hcut | ht
    · simp [newDirected,hcut]
    · simp [newDirected,ht]
  have hh : directed b (newDirected b q) = q.val.2.val.val.2 := by
    rw [he,directed_directed]
  have hc : (⟨directed b (newDirected b q),newBand b q⟩ : Height) =
      ⟨q.val.2.val.val.2,oldBand b q⟩ := Subtype.ext hh
  rw [localMotion,hc,across_same,hh]

private def rawMotion (b : Bool) (q : I × coverSide b) : ℂ × ℝ :=
  if h : directed b q.2.val.val.2 ≤ cutoff then localMotion b ⟨q,h⟩ else q.2.val.val

private theorem continuous_rawMotion (b : Bool) : Continuous (rawMotion b) := by
  let d : I × coverSide b → ℝ := fun q ↦ directed b q.2.val.val.2
  let r : I × coverSide b → ℂ × ℝ := fun q ↦ q.2.val.val
  have hr : Continuous r := continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hd : Continuous d := (continuous_directed b).comp (continuous_snd.comp hr)
  let L : Set (I × coverSide b) := {q | d q ≤ cutoff}
  let R : Set (I × coverSide b) := {q | cutoff ≤ d q}
  have hL : IsClosed L := isClosed_le hd continuous_const
  have hR : IsClosed R := isClosed_le continuous_const hd
  have hcover : L ∪ R = univ := eq_univ_of_forall fun q ↦ le_total (d q) cutoff
  rw [← continuousOn_univ, ← hcover]
  apply ContinuousOn.union_of_isClosed _ _ hL hR
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_localMotion b).congr ?_
    intro q
    change localMotion b q = rawMotion b q.val
    symm
    unfold rawMotion
    split
    · rfl
    next h => exact (h q.property).elim
  · refine hr.continuousOn.congr ?_
    intro q hq
    by_cases h : d q ≤ cutoff
    · rw [rawMotion,dite_eq_left h]
      exact localMotion_fixed b ⟨q,h⟩ (Or.inl (h.antisymm hq))
    · exact dite_eq_right h

private theorem oldOverlap_of_nonpos (b : Bool) (q : nearSide b) (h : newDirected b q ≤ 0) :
    q.val.2.val ∈ crossingOverlap := by
  have hn := (newDirected_bounds b q).1.trans h
  exact ((mem_coverSide b q.val.2.val).1 q.val.2.property).resolve_left (not_lt_of_ge hn)

private theorem localMotion_no_strand (b : Bool) (q : nearSide b) :
    (localMotion b q).1 ∉ strandSlice (localMotion b q).2 := by
  intro h
  have he := (across_strand ⟨q.val.2.val.val.2,oldBand b q⟩
    ⟨directed b (newDirected b q),newBand b q⟩ q.val.2.val.val.1).1 h
  obtain ⟨z,hz⟩ := he
  exact q.val.2.val.property (Or.inl ⟨z,hz⟩)

private theorem localMotion_not_circle (b : Bool) (q : nearSide b) (h : newDirected b q ≤ 0) :
    ‖(localMotion b q).1 + 1‖ ≠ 1 := by
  intro he
  exact (oldOverlap_of_nonpos b q h).2 ((across_circle ⟨q.val.2.val.val.2,oldBand b q⟩
    ⟨directed b (newDirected b q),newBand b q⟩ q.val.2.val.val.1).1 he)

private theorem localMotion_mem_chart (b : Bool) (q : nearSide b) :
    localMotion b q ∈ ChartLinkComplement := by
  rintro (⟨z,hz⟩ | ⟨z,hz⟩)
  · exact localMotion_no_strand b q ⟨z,hz⟩
  · have hh : (localMotion b q).2 = 0 := (congrArg Prod.snd hz).symm
    change directed b (newDirected b q) = 0 at hh
    have hu : newDirected b q = 0 := by
      have he := congrArg (directed b) hh
      rwa [directed_directed,directed_zero] at he
    have he : (localMotion b q).1 = (z : ℂ) - 1 := (congrArg Prod.fst hz).symm
    exact localMotion_not_circle b q hu.le
      (by rw [he,sub_add_cancel,Circle.norm_coe])

private theorem localMotion_mem_side (b : Bool) (q : nearSide b) :
    (⟨localMotion b q,localMotion_mem_chart b q⟩ : ChartLinkComplement) ∈ coverSide b := by
  apply (mem_coverSide b _).2
  by_cases hn : 0 < newDirected b q
  · left
    change 0 < directed b (directed b (newDirected b q))
    rwa [directed_directed]
  · right
    have ht := newBand b q
    change |directed b (newDirected b q)| < 1 / 12 ∧ ‖(localMotion b q).1 + 1‖ ≠ 1
    refine ⟨abs_lt.mpr ⟨?_,ht.2⟩,localMotion_not_circle b q (le_of_not_gt hn)⟩
    linarith [ht.1]

private theorem rawMotion_mem_chart (b : Bool) (q : I × coverSide b) :
    rawMotion b q ∈ ChartLinkComplement := by
  unfold rawMotion
  split
  · exact localMotion_mem_chart b _
  · exact q.2.val.property

private theorem rawMotion_mem_side (b : Bool) (q : I × coverSide b) :
    (⟨rawMotion b q,rawMotion_mem_chart b q⟩ : ChartLinkComplement) ∈ coverSide b := by
  by_cases h : directed b q.2.val.val.2 ≤ cutoff
  · exact (show (⟨rawMotion b q,rawMotion_mem_chart b q⟩ : ChartLinkComplement) =
      ⟨localMotion b ⟨q,h⟩,localMotion_mem_chart b ⟨q,h⟩⟩ by
      exact Subtype.ext (dite_eq_left h)) ▸ localMotion_mem_side b ⟨q,h⟩
  · exact (show (⟨rawMotion b q,rawMotion_mem_chart b q⟩ : ChartLinkComplement) = q.2.val by
      exact Subtype.ext (dite_eq_right h)) ▸ q.2.property

/-- The actual cover deformation, including the original open collar. -/
def sideMotion (b : Bool) : C(I × coverSide b, coverSide b) :=
  ⟨fun q ↦ ⟨⟨rawMotion b q,rawMotion_mem_chart b q⟩,rawMotion_mem_side b q⟩,
    ((continuous_rawMotion b).subtype_mk _).subtype_mk _⟩

theorem sideMotion_zero (b : Bool) (x : coverSide b) : sideMotion b (0,x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change rawMotion b (0,x) = x.val.val
  unfold rawMotion
  split
  · exact localMotion_fixed b _ (Or.inr rfl)
  · rfl

theorem sideMotion_fixed (b : Bool) (t : I) (x : coverSide b) (hx : x.val ∈ heightHalf b) :
    sideMotion b (t,x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change rawMotion b (t,x) = x.val.val
  unfold rawMotion
  split
  next h => exact localMotion_fixed b _ (Or.inl (h.antisymm hx))
  next _ => rfl

theorem sideMotion_one (b : Bool) (x : coverSide b) : (sideMotion b (1,x)).val ∈ heightHalf b := by
  change cutoff ≤ directed b (rawMotion b (1,x)).2
  unfold rawMotion
  split
  · change cutoff ≤ directed b (directed b (newDirected b _))
    rw [directed_directed]
    simp [newDirected]
  next h =>
    exact le_of_lt (lt_of_not_ge h)

/-- At or below the cutoff, the end of the deformation transports the horizontal
coordinate at fixed straightened position (X, lines 947–955 and 1034–1039). -/
theorem sideMotion_one_coordinates (b : Bool) (x : coverSide b)
    (hx : directed b x.val.val.2 ≤ cutoff)
    (h k : Height) (hh : h.val = x.val.val.2) (hk : k.val = directed b cutoff) :
    (sideMotion b (1, x)).val.val =
      ((bandStraighten.symm (k, (bandStraighten (h, x.val.val.1)).2)).2, k.val) := by
  change rawMotion b (1, x) = _
  rw [rawMotion, dite_eq_left hx]
  let q : nearSide b := ⟨(1, x), hx⟩
  have he : newDirected b q = cutoff := by simp [newDirected, q]
  have ho : (⟨x.val.val.2, oldBand b q⟩ : Height) = h := Subtype.ext hh.symm
  have hn : (⟨directed b (newDirected b q), newBand b q⟩ : Height) = k :=
    Subtype.ext ((congrArg (directed b) he).trans hk.symm)
  change (across ((⟨x.val.val.2, oldBand b q⟩,
    ⟨directed b (newDirected b q), newBand b q⟩), x.val.val.1), directed b (newDirected b q)) = _
  exact congrArg₂ (fun a c : Height ↦ (across ((a, c), x.val.val.1), c.val)) ho hn

/-- The actual strict upper or lower height half includes by a homotopy equivalence. -/
def heightHalfEquiv (b : Bool) : ContinuousMap.HomotopyEquiv (heightHalf b) (coverSide b) := by
  let i := ContinuousMap.inclusion (heightHalf_subset b)
  let r : C(coverSide b,heightHalf b) :=
    ⟨fun x ↦ ⟨(sideMotion b (1,x)).val,sideMotion_one b x⟩,
      (continuous_subtypeVal.comp ((sideMotion b).continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let H : (ContinuousMap.id (coverSide b)).Homotopy (i.comp r) :=
    { toContinuousMap := sideMotion b
      map_zero_left := sideMotion_zero b
      map_one_left := fun _ ↦ rfl }
  refine ContinuousMap.HomotopyEquiv.ofDeformationRetraction i r ?_ ⟨H.symm⟩
  intro x
  apply Subtype.ext
  change (sideMotion b (1,i x)).val = (i x).val
  exact congrArg (fun y : coverSide b ↦ y.val) (sideMotion_fixed b 1 (i x) x.property)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
