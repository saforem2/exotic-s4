import ExoticS4.Paper.Manifold.FourPlatCrossingInsideMarkCutoff

/-!
# Height transport of the two negative strand meridians

Use half the separation of the two negative punctures as a scale for the
physical meridian radius. Both the height and the fraction of this scale
can vary in intervals (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

open MeridianFamily

private theorem circle_inside (p : Params) (i : Fin 4) (hi : i.val < 2) (z : Circle) :
    circleCoord p i z ∈ ball (-1 : ℂ) 1 := by
  have hdist := dist_triangle (circleCoord p i z) (slicePuncture p.1 i) (-1)
  rw [circle_dist] at hdist
  change dist (circleCoord p i z) (-1) < (1:ℝ)
  apply lt_of_le_of_lt hdist
  have hr := radius_le p
  obtain ⟨ha,hb,hc,hd⟩ := strand_windows p.1
  fin_cases i <;> norm_num at hi
  all_goals
    change radius p + dist ((_:ℝ):ℂ) (((-1:ℝ)):ℂ) < (1:ℝ)
    rw [real_dist]
    simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_neg_eq_add]
    rw [abs_of_nonneg (by linarith)]
    linarith

private abbrev originalMark := overlapProjectionZero insideMarkInOverlap

private abbrev transportedMark (p : Params) := insideTransportedMark p.1

private theorem mark_pos (p : Params) : 0 < (transportedMark p).val.im := by
  obtain ⟨r, hr, he⟩ := insideTransportedMark_vertical p.1
  simpa [he, Complex.real_smul] using hr.1

private theorem mark_inside (p : Params) : (transportedMark p).val ∈ ball (-1 : ℂ) 1 := by
  obtain ⟨r, hr, he⟩ := insideTransportedMark_vertical p.1
  simpa [he, mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.1.le] using hr.2

private theorem continuous_mark : Continuous (fun p : Params => (transportedMark p).val) :=
  continuous_snd.comp (bandStraighten.symm.continuous.comp
    (continuous_fst.prodMk (continuous_const (y := originalMark.val))))

private def segment (a b : ℂ) (t : I) := (1 - t.val) • a + t.val • b

private theorem segment_pos {a b : ℂ} (ha : 0 < a.im) (hb : b.im = 0)
    {t : I} (ht : t ≠ 1) : 0 < (segment a b t).im := by
  have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he))
  simpa [segment, Complex.real_smul, Complex.mul_im, hb] using
    mul_pos (sub_pos.mpr ht') ha

private theorem avoids_of_pos {h : Height} {z : ℂ} (hz : 0 < z.im) : z ∉ strandSlice h.val :=
  fun hm => hz.ne' (strandSlice_im_zero h hm)

private def accessCoord (p : Params) (i : Fin 4) (t : I) :=
  segment (transportedMark p).val (circleCoord p i 1) t

private theorem endpoint_im (p : Params) (i : Fin 4) : (circleCoord p i 1).im = 0 := by
  simp [circleCoord, slicePuncture]

private theorem access_mem (p : Params) (i : Fin 4) (t : I) :
    accessCoord p i t ∉ strandSlice p.1.val := by
  by_cases ht : t = 1
  · simpa [ht, accessCoord, segment] using circleCoord_not_mem_strandSlice p i 1
  · exact avoids_of_pos (segment_pos (mark_pos p) (endpoint_im p i) ht)

private theorem access_inside (p : Params) (i : Fin 4) (hi : i.val < 2) (t : I) :
    accessCoord p i t ∈ ball (-1 : ℂ) 1 :=
  convex_ball _ _ (mark_inside p) (circle_inside p i hi 1)
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- Given either negative puncture and a physical radius in `(0, 1/40]`, the
meridian exists throughout the height band. Its access goes from the transported inside marking
to the positive real endpoint of the meridian and lies in the open upper half
of the disk before that endpoint (X, lines 947–955 and 1034–1039). -/
theorem exists_insideMeridianHeightFamily (i : Fin 4) (hi : i.val < 2)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 40) :
    ∃ (m : C(Height × Circle, ℂ)) (a : C(Height × I, ℂ)),
      (∀ h z, m (h,z) = slicePuncture h i + (r : ℂ) * (z : ℂ) ∧
        m (h,z) ∈ ball (-1 : ℂ) 1 ∧ m (h,z) ∉ strandSlice h.val) ∧
      (∀ h, a (h,0) = (insideTransportedMark h).val ∧ a (h,1) = m (h,1)) ∧
      ∀ h t, a (h,t) ∈ ball (-1 : ℂ) 1 ∧ a (h,t) ∉ strandSlice h.val ∧
        (t ≠ 1 → 0 < (a (h,t)).im) := by
  let p (h : Height) : Params := (h, ⟨2*r / (outer h - inner h),
    div_pos (by linarith) (sub_pos.mpr (inner_outer_bounds h).2.1),
    (div_le_one (sub_pos.mpr (inner_outer_bounds h).2.1)).mpr
      (by linarith [(strand_windows h).2.1, (strand_windows h).2.2.1])⟩)
  have he (h : Height) : radius (p h) = r := by
    change (2*r / (outer h - inner h)) * (outer h - inner h) / 2 = r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (inner_outer_bounds h).2.1.ne')]
    ring
  let m : C(Height × Circle, ℂ) := ⟨fun x => slicePuncture x.1 i + (r : ℂ) * (x.2 : ℂ),
    ((continuous_puncture i).comp continuous_fst).add
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))⟩
  have hm (h : Height) (z : Circle) : m (h,z) = circleCoord (p h) i z := by
    simp only [circleCoord, he]
    rfl
  have hb : Continuous (fun h => (insideTransportedMark h).val) :=
    continuous_snd.comp (bandStraighten.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := originalMark.val))))
  let a : C(Height × I, ℂ) := ⟨fun x => segment (insideTransportedMark x.1).val (m (x.1,1)) x.2, by
    let ht := continuous_subtypeVal.comp (continuous_snd (X := Height) (Y := I))
    exact ((continuous_const.sub ht).smul (hb.comp continuous_fst)).add
      (ht.smul (m.continuous.comp (continuous_fst.prodMk continuous_const)))⟩
  have ha (h : Height) (t : I) : a (h,t) = accessCoord (p h) i t :=
    congrArg (fun z => segment (insideTransportedMark h).val z t) (hm h 1)
  refine ⟨m, a, fun h z => ⟨rfl, hm h z ▸ circle_inside (p h) i hi z,
    hm h z ▸ circleCoord_not_mem_strandSlice (p h) i z⟩, ?_, ?_⟩
  · intro h
    simp [a, segment]
  · intro h t
    rw [ha]
    exact ⟨access_inside (p h) i hi t, access_mem (p h) i t,
      segment_pos (mark_pos (p h)) (endpoint_im (p h) i)⟩

private def inZero (p : Params) (z : ℂ) (hz : z ∉ strandSlice p.1.val) : ZeroSlice :=
  bandSliceToZero p.1 ⟨z, hz⟩

private theorem continuous_inZero {X : Type*} [TopologicalSpace X] {p : X → Params}
    {z : X → ℂ} (hp : Continuous p) (hz : Continuous z) (hm : ∀ x, z x ∉ strandSlice (p x).1.val) :
    Continuous (fun x => inZero (p x) (z x) (hm x)) :=
  (continuous_snd.comp (bandStraighten.continuous.comp
    ((continuous_fst.comp hp).prodMk hz))).subtype_mk _

private def circleFamily (i : Fin 4) : C(Circle, C(Params, ZeroSlice)) :=
  ContinuousMap.curry ⟨fun x =>
    inZero x.2 (circleCoord x.2 i x.1) (circleCoord_not_mem_strandSlice x.2 i x.1),
    continuous_inZero continuous_snd
      (((continuous_puncture i).comp (continuous_fst.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (continuous_radius.comp continuous_snd)).mul
          (continuous_subtypeVal.comp continuous_fst))) _⟩

private def accessFamily (i : Fin 4) :
    Path (ContinuousMap.const Params originalMark) (circleFamily i 1) where
  toContinuousMap := ContinuousMap.curry ⟨fun x : I × Params =>
    inZero x.2 (accessCoord x.2 i x.1) (access_mem _ _ _),
    continuous_inZero continuous_snd (by
      unfold accessCoord segment circleCoord
      have h₁ := continuous_mark.comp (continuous_snd (X := I) (Y := Params))
      have h₂ := (continuous_puncture i).comp
        (continuous_fst.comp (continuous_snd (X := I) (Y := Params)))
      have h₃ := continuous_radius.comp (continuous_snd (X := I) (Y := Params))
      fun_prop) _⟩
  source' := by
    ext p
    change (bandSliceToZero p.1 ⟨accessCoord p i 0, _⟩).val = originalMark.val
    have e : (⟨accessCoord p i 0, access_mem p i 0⟩ : Slice p.1) = transportedMark p :=
      Subtype.ext (by simp [accessCoord, segment])
    rw [e]
    exact congrArg Subtype.val ((bandSliceToZero p.1).apply_symm_apply _)
  target' := by
    ext p
    apply congrArg (fun z : Slice p.1 => (bandSliceToZero p.1 z).val)
    exact Subtype.ext (by simp [accessCoord, segment])

private def basedFamily (i : Fin 4) :
    Path (ContinuousMap.const Params originalMark) (ContinuousMap.const Params originalMark) :=
  (accessFamily i).trans ((Circle.expLoop.map (circleFamily i).continuous).trans
    (accessFamily i).symm)

private theorem segment_self (z : ℂ) (t : I) : segment z z t = z := by
  rw [segment, ← add_smul, sub_add_cancel, one_smul]

private theorem upper_access_homotopic {h : Height} {x y : Slice h}
    (a b : Path x y) (ha : ∀ t, t ≠ 1 → 0 < (a t).val.im)
    (hb : ∀ t, t ≠ 1 → 0 < (b t).val.im) : a.Homotopic b := by
  have hm (s t : I) : segment (a t).val (b t).val s ∉ strandSlice h.val := by
    by_cases ht : t = 1
    · rw [ht, a.target, b.target, segment_self]
      exact y.property
    apply avoids_of_pos
    change 0 < ((1 - s.val) • (a t).val + s.val • (b t).val).im
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero]
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (ha t ht) (hb t ht)
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
  refine ⟨{ toFun := fun u => ⟨_, hm u.1 u.2⟩
            continuous_toFun := Continuous.subtype_mk (by unfold segment; fun_prop) _
            map_zero_left := fun t => Subtype.ext (by simp [segment])
            map_one_left := fun t => Subtype.ext (by simp [segment])
            prop' := ?_ }⟩
  intro t u hu
  rcases hu with hu | hu <;> subst u <;> apply Subtype.ext <;> simp [segment_self]

private def straight {h : Height} (x y : Slice h) (hx : 0 < x.val.im) (hy : y.val.im = 0) :
    Path x y where
  toFun t := ⟨segment x.val y.val t, by
    by_cases ht : t = 1
    · simp [ht, segment]
    exact avoids_of_pos (segment_pos hx hy ht)⟩
  continuous_toFun := Continuous.subtype_mk (by unfold segment; fun_prop) _
  source' := Subtype.ext (by simp [segment])
  target' := Subtype.ext (by simp [segment])

private theorem meridian_im {h : Height} {i : Fin 4} (B : StrandMeridianBall h i) :
    (B.meridian 1).val.im = 0 := by
  change (slicePuncture h i + (B.radius / 2 : ℝ) * ((1 : Circle) : ℂ)).im = 0
  simp [slicePuncture]

private abbrev actualAccess {i : Fin 4} (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) i) :=
  (insideCutoffPath b).trans W.whisker

private theorem actualAccess_pos {i : Fin 4} (b : Bool)
    (W : InsideMeridianWhisker (cutoffHeight b) i) (t : I) (ht : t ≠ 1) :
    0 < (actualAccess b W t).val.im := by
  rw [actualAccess, Path.trans_apply]
  split_ifs
  · exact (insideCutoffPath_radial b _).2.2
  · apply W.im_pos
    intro he
    have hh := congrArg Subtype.val he
    apply ht
    apply Subtype.ext
    change 2 * t.val - 1 = 1 at hh
    change t.val = 1
    linarith

private theorem basedPath_congr {X : Type*} [TopologicalSpace X] {x y : X} {a b : Path x y}
    (h : a.Homotopic b) (c : Path y y) : (basedPath a c).Homotopic (basedPath b c) :=
  h.hcomp ((Path.Homotopic.refl c).hcomp h.symm₂)

private theorem transported_base (h : Height) :
    originalMark = bandSliceToZero h (insideTransportedMark h) :=
  ((bandSliceToZero h).apply_symm_apply _).symm

/-- Given a physical positive meridian and its access from the transported inside
marking, take the resulting based loop in the common zero plane
(X, lines 947–955 and 1034–1039). -/
def insidePhysicalMeridianZeroLoop {h : Height} {i : Fin 4} (B : StrandMeridianBall h i)
    (a : Path (insideTransportedMark h) (B.meridian 1)) :
    Path (overlapProjectionZero insideMarkInOverlap) (overlapProjectionZero insideMarkInOverlap) :=
  ((basedPath a B.meridianLoop).map (bandSliceToZero h).continuous).cast
    (transported_base h) (transported_base h)

/-- Given a physical meridian and an inside whisker at a cutoff, take the based loop
in the common zero plane using the radial cutoff path followed by the whisker
(X, lines 947–955 and 1034–1039). -/
def insideMeridianZeroLoop {i : Fin 4} (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) i) :
    Path (overlapProjectionZero insideMarkInOverlap) (overlapProjectionZero insideMarkInOverlap) :=
  insidePhysicalMeridianZeroLoop W.meridianBall (actualAccess b W)

private theorem coord_ball {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (z : Circle) :
    circleCoord (ballParams B) i z = (B.meridian z).val := by
  unfold circleCoord
  rw [radius_ballParams]
  rfl

private theorem basedPath_apply_eq {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] {x y : X} {o e : C(P, Y)} (f : X → Y) (p : P)
    (a : Path x y) (l : Path y y) (a' : Path o e) (l' : Path e e)
    (ha : ∀ t, f (a t) = a' t p) (hl : ∀ t, f (l t) = l' t p) (t : I) :
    f (basedPath a l t) = basedPath a' l' t p := by
  simp only [basedPath, Path.trans_apply]
  split_ifs <;> first | apply ha | apply hl

private theorem eval_ball {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (access : Path (insideTransportedMark h) (B.meridian 1))
    (haccess : ∀ t, t ≠ 1 → 0 < (access t).val.im) :
    (insidePhysicalMeridianZeroLoop B access).Homotopic
      ((basedFamily i).map (continuous_eval_const (ballParams B))) := by
  let p := ballParams B
  let a := straight (insideTransportedMark h) (B.meridian 1) (mark_pos p) (meridian_im B)
  let f := (bandSliceToZero h).toContinuousMap
  have H := upper_access_homotopic access a haccess
    (fun t ht => segment_pos (mark_pos p) (meridian_im B) ht)
  have ha (u : I) : f (a u) = accessFamily i u p := by
    refine congrArg (bandSliceToZero h) (Subtype.ext ?_)
    change segment (insideTransportedMark h).val (B.meridian 1).val u =
      segment (transportedMark p).val (circleCoord p i 1) u
    exact congrArg (fun z => segment (insideTransportedMark h).val z u) (coord_ball B 1).symm
  have hc (u : I) : f (B.meridianLoop u) = circleFamily i (Circle.expLoop u) p :=
    congrArg (bandSliceToZero h) (Subtype.ext (coord_ball B (Circle.expLoop u)).symm)
  have he : ((basedPath a B.meridianLoop).map f.continuous).cast
      (transported_base h) (transported_base h) =
      (basedFamily i).map (continuous_eval_const p) := by
    apply Path.ext
    funext t
    exact basedPath_apply_eq f p a B.meridianLoop (accessFamily i)
      (Circle.expLoop.map (circleFamily i).continuous) ha hc t
  rw [← he]
  exact ((basedPath_congr H B.meridianLoop).map f).pathCast
    (transported_base h) (transported_base h)

/-- Given two meridians of the same strand with upper-half-plane access from the
transported inside marking, their images in the full punctured zero plane are based
homotopic for any choices of heights and radii
(X, lines 947–955 and 1034–1039). -/
theorem insidePhysicalMeridianZeroLoop_homotopic {h k : Height} {i : Fin 4}
    (B : StrandMeridianBall h i) (D : StrandMeridianBall k i)
    (a : Path (insideTransportedMark h) (B.meridian 1))
    (d : Path (insideTransportedMark k) (D.meridian 1))
    (ha : ∀ t, t ≠ 1 → 0 < (a t).val.im) (hd : ∀ t, t ≠ 1 → 0 < (d t).val.im) :
    (insidePhysicalMeridianZeroLoop B a).Homotopic (insidePhysicalMeridianZeroLoop D d) :=
  (eval_ball B a ha).trans ((eval_homotopic (basedFamily i) (ballParams B)
    (ballParams D)).trans (eval_ball D d hd).symm)

/-- A positive meridian with upper-half-plane access from the transported marking
has the class of the corresponding cutoff meridian in the common punctured plane
(X, lines 947–955 and 1034–1039). -/
theorem insidePhysicalMeridianZeroLoop_homotopic_cutoff {h : Height} {i : Fin 4}
    (B : StrandMeridianBall h i)
    (a : Path (insideTransportedMark h) (B.meridian 1))
    (ha : ∀ t, t ≠ 1 → 0 < (a t).val.im)
    (b : Bool) (W : InsideMeridianWhisker (cutoffHeight b) i) :
    (insidePhysicalMeridianZeroLoop B a).Homotopic (insideMeridianZeroLoop b W) :=
  insidePhysicalMeridianZeroLoop_homotopic _ _ _ _ ha (actualAccess_pos b W)

/-- Given positive local meridians of the same strand and inside whiskers at either
cutoff, the images based at the transported inside marking are homotopic in the
full punctured zero plane (X, lines 947–955 and 1034–1039). -/
theorem insideMeridianZeroLoop_homotopic {i : Fin 4} (b c : Bool)
    (W : InsideMeridianWhisker (cutoffHeight b) i) (V : InsideMeridianWhisker (cutoffHeight c) i) :
    (insideMeridianZeroLoop b W).Homotopic (insideMeridianZeroLoop c V) :=
  insidePhysicalMeridianZeroLoop_homotopic _ _ _ _ (actualAccess_pos b W) (actualAccess_pos c V)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
