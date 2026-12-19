import ExoticS4.Paper.Manifold.FourPlatCrossingOverlapPunctures
import TauCeti.Analysis.Normed.Module.Ball.Radial.OrderIso

/-!
# Straightening the physical four-plat crossing band

All four plotted points lie on one radial ray from the crossing-circle
centre. Each has a separate radial interval that stays on the same side
of the crossing circle. A compactly supported increasing slide in each
interval moves the point while fixing the crossing circle pointwise.
-/

open TauCeti Set Topology Metric Filter
open scoped Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def slide (l r a b x : ℝ) : ℝ :=
  x + (b - a) * max 0 (min ((x - l) / (a - l)) ((r - x) / (r - a)))

private theorem slide_of_le {l r a b x : ℝ} (hla : l < a) (hx : x ≤ l) :
    slide l r a b x = x := by
  have hh : (x - l) / (a - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [slide, max_eq_left ((min_le_left _ _).trans hh)]

private theorem slide_of_ge {l r a b x : ℝ} (har : a < r) (hx : r ≤ x) :
    slide l r a b x = x := by
  have hh : (r - x) / (r - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  simp [slide, max_eq_left ((min_le_right _ _).trans hh)]

private theorem slide_left {l r a b x : ℝ} (hla : l < a) (har : a < r) (hx : l ≤ x) (hxa : x ≤ a) :
    slide l r a b x = l + (b - l) * ((x - l) / (a - l)) := by
  have hL : (x - l) / (a - l) ≤ 1 := (div_le_one (sub_pos.mpr hla)).2 (by linarith)
  have hR : 1 ≤ (r - x) / (r - a) := (one_le_div (sub_pos.mpr har)).2 (by linarith)
  rw [slide, min_eq_left (hL.trans hR), max_eq_right (div_nonneg (by linarith) (by linarith))]
  field_simp [hla.ne']
  ring

private theorem slide_right {l r a b x : ℝ} (hla : l < a) (har : a < r) (hax : a ≤ x) (hx : x ≤ r) :
    slide l r a b x = r - (r - b) * ((r - x) / (r - a)) := by
  have hL : 1 ≤ (x - l) / (a - l) := (one_le_div (sub_pos.mpr hla)).2 (by linarith)
  have hR : (r - x) / (r - a) ≤ 1 := (div_le_one (sub_pos.mpr har)).2 (by linarith)
  rw [slide, min_eq_right (hR.trans hL), max_eq_right (div_nonneg (by linarith) (by linarith))]
  field_simp [har.ne']
  ring

private theorem slide_at {l r a b : ℝ} (hla : l < a) (har : a < r) :
    slide l r a b a = b := by
  rw [slide_left hla har hla.le le_rfl, div_self (sub_pos.mpr hla).ne', mul_one]
  ring

private theorem slide_reverse {l r a b : ℝ} (hla : l < a) (har : a < r)
    (hlb : l < b) (hbr : b < r) (x : ℝ) : slide l r b a (slide l r a b x) = x := by
  by_cases hx : x ≤ l
  · rw [slide_of_le hla hx, slide_of_le hlb hx]
  by_cases hy : r ≤ x
  · rw [slide_of_ge har hy, slide_of_ge hbr hy]
  by_cases ha : x ≤ a
  · rw [slide_left hla har (le_of_not_ge hx) ha]
    have hn : 0 ≤ (x - l) / (a - l) := div_nonneg (by linarith) (by linarith)
    have hq : (x - l) / (a - l) ≤ 1 := (div_le_one (sub_pos.mpr hla)).2 (by linarith)
    have hh := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ b - l)
    rw [slide_left hlb hbr (by linarith [mul_nonneg (by linarith : 0 ≤ b - l) hn]) (by linarith)]
    field_simp [hla.ne',hlb.ne']
    ring
  · rw [slide_right hla har (le_of_not_ge ha) (le_of_not_ge hy)]
    have hn : 0 ≤ (r - x) / (r - a) := div_nonneg (by linarith) (by linarith)
    have hq : (r - x) / (r - a) ≤ 1 := (div_le_one (sub_pos.mpr har)).2 (by linarith)
    have hh := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ r - b)
    rw [slide_right hlb hbr (by linarith) (by linarith [mul_nonneg (by linarith : 0 ≤ r - b) hn])]
    field_simp [har.ne',hbr.ne']
    ring

private theorem slide_continuous {Z : Type} [TopologicalSpace Z] {l r : ℝ} {a b x : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) (hl : ∀ z, l < a z)
    (hr : ∀ z, a z < r) : Continuous (fun z ↦ slide l r (a z) (b z) (x z)) := by
  have h₁ (z : Z) : a z - l ≠ 0 := (sub_pos.mpr (hl z)).ne'
  have h₂ (z : Z) : r - a z ≠ 0 := (sub_pos.mpr (hr z)).ne'
  unfold slide
  fun_prop (disch := first | exact h₁ _ | exact h₂ _)

private def slideOrder {l r a b : ℝ} (hla : l < a) (har : a < r)
    (hlb : l < b) (hbr : b < r) : ℝ ≃o ℝ := by
  let f := slide l r a b
  let g := slide l r b a
  have hL : Function.LeftInverse g f := slide_reverse hla har hlb hbr
  have hR : Function.RightInverse g f := slide_reverse hlb hbr hla har
  have hf : Continuous f := slide_continuous continuous_const continuous_const continuous_id
    (fun _ ↦ hla) (fun _ ↦ har)
  have hm : StrictMono f := by
    rcases hf.strictMono_of_inj hL.injective with hm | hm
    · exact hm
    · exfalso
      have hh := hm (hla.trans har)
      change slide l r a b r < slide l r a b l at hh
      rw [slide_of_ge har le_rfl, slide_of_le hla le_rfl] at hh
      linarith
  exact hm.orderIsoOfSurjective f hR.surjective

private theorem slideOrder_apply {l r a b : ℝ} (hla : l < a) (har : a < r)
    (hlb : l < b) (hbr : b < r) (x : ℝ) : slideOrder hla har hlb hbr x = slide l r a b x := rfl

private theorem slideOrder_symm_apply {l r a b : ℝ} (hla : l < a) (har : a < r)
    (hlb : l < b) (hbr : b < r) (x : ℝ) : (slideOrder hla har hlb hbr).symm x = slide l r b a x := by
  apply (slideOrder hla har hlb hbr).injective
  rw [OrderIso.apply_symm_apply, slideOrder_apply, slide_reverse hlb hbr hla har]

private def zeroHeight : Height := ⟨0,by norm_num⟩

private abbrev radiusA (h : Height) := 1 - outer h
private abbrev radiusB (h : Height) := 1 - inner h
private abbrev radiusC (h : Height) := 1 + inner h
private abbrev radiusD (h : Height) := 1 + outer h

private theorem radiusA_window (h : Height) : 1 / 10 < radiusA h ∧ radiusA h < 1 / 4 := by
  dsimp only [radiusA]
  constructor <;> linarith [(strand_windows h).2.2.1,(strand_windows h).2.2.2]

private theorem radiusB_window (h : Height) : 1 / 4 < radiusB h ∧ radiusB h < 1 := by
  dsimp only [radiusB]
  constructor <;> linarith [(strand_windows h).1,(strand_windows h).2.1]

private theorem radiusC_window (h : Height) : 1 < radiusC h ∧ radiusC h < 7 / 4 := by
  dsimp only [radiusC]
  constructor <;> linarith [(strand_windows h).1,(strand_windows h).2.1]

private theorem radiusD_window (h : Height) : 7 / 4 < radiusD h ∧ radiusD h < 2 := by
  dsimp only [radiusD]
  constructor <;> linarith [(strand_windows h).2.2.1,(strand_windows h).2.2.2]

private def radiusOrder (h : Height) : ℝ ≃o ℝ :=
  (slideOrder (radiusA_window h).1 (radiusA_window h).2
    (radiusA_window zeroHeight).1 (radiusA_window zeroHeight).2).trans
  ((slideOrder (radiusB_window h).1 (radiusB_window h).2
    (radiusB_window zeroHeight).1 (radiusB_window zeroHeight).2).trans
  ((slideOrder (radiusC_window h).1 (radiusC_window h).2
    (radiusC_window zeroHeight).1 (radiusC_window zeroHeight).2).trans
   (slideOrder (radiusD_window h).1 (radiusD_window h).2
    (radiusD_window zeroHeight).1 (radiusD_window zeroHeight).2)))

private theorem radiusOrder_apply (h : Height) (x : ℝ) :
    radiusOrder h x =
      slide (7 / 4) 2 (radiusD h) (radiusD zeroHeight)
        (slide 1 (7 / 4) (radiusC h) (radiusC zeroHeight)
          (slide (1 / 4) 1 (radiusB h) (radiusB zeroHeight)
            (slide (1 / 10) (1 / 4) (radiusA h) (radiusA zeroHeight) x))) := rfl

private theorem radiusOrder_symm_apply (h : Height) (x : ℝ) :
    (radiusOrder h).symm x =
      slide (1 / 10) (1 / 4) (radiusA zeroHeight) (radiusA h)
        (slide (1 / 4) 1 (radiusB zeroHeight) (radiusB h)
          (slide 1 (7 / 4) (radiusC zeroHeight) (radiusC h)
            (slide (7 / 4) 2 (radiusD zeroHeight) (radiusD h) x))) := by
  simp only [radiusOrder, OrderIso.symm_trans, OrderIso.trans_apply, slideOrder_symm_apply]

private theorem radiusOrder_fixed_small (h : Height) {x : ℝ} (hx : x ≤ 1 / 10) :
    radiusOrder h x = x := by
  rw [radiusOrder_apply, slide_of_le (radiusA_window h).1 hx,
    slide_of_le (radiusB_window h).1 (by linarith),
    slide_of_le (radiusC_window h).1 (by linarith),
    slide_of_le (radiusD_window h).1 (by linarith)]

private theorem radiusOrder_fixed_one (h : Height) : radiusOrder h 1 = 1 := by
  rw [radiusOrder_apply, slide_of_ge (radiusA_window h).2 (by norm_num),
    slide_of_ge (radiusB_window h).2 le_rfl, slide_of_le (radiusC_window h).1 le_rfl,
    slide_of_le (radiusD_window h).1 (by norm_num)]

private theorem radiusOrder_trackA (h : Height) : radiusOrder h (radiusA h) = radiusA zeroHeight := by
  rw [radiusOrder_apply, slide_at (radiusA_window h).1 (radiusA_window h).2,
    slide_of_le (radiusB_window h).1 (radiusA_window zeroHeight).2.le,
    slide_of_le (radiusC_window h).1 (by linarith [(radiusA_window zeroHeight).2]),
    slide_of_le (radiusD_window h).1 (by linarith [(radiusA_window zeroHeight).2])]

private theorem radiusOrder_trackB (h : Height) : radiusOrder h (radiusB h) = radiusB zeroHeight := by
  rw [radiusOrder_apply, slide_of_ge (radiusA_window h).2 (radiusB_window h).1.le,
    slide_at (radiusB_window h).1 (radiusB_window h).2,
    slide_of_le (radiusC_window h).1 (radiusB_window zeroHeight).2.le,
    slide_of_le (radiusD_window h).1 (by linarith [(radiusB_window zeroHeight).2])]

private theorem radiusOrder_trackC (h : Height) : radiusOrder h (radiusC h) = radiusC zeroHeight := by
  rw [radiusOrder_apply, slide_of_ge (radiusA_window h).2 (by linarith [(radiusC_window h).1]),
    slide_of_ge (radiusB_window h).2 (radiusC_window h).1.le,
    slide_at (radiusC_window h).1 (radiusC_window h).2,
    slide_of_le (radiusD_window h).1 (radiusC_window zeroHeight).2.le]

private theorem radiusOrder_trackD (h : Height) : radiusOrder h (radiusD h) = radiusD zeroHeight := by
  rw [radiusOrder_apply, slide_of_ge (radiusA_window h).2 (by linarith [(radiusD_window h).1]),
    slide_of_ge (radiusB_window h).2 (by linarith [(radiusD_window h).1]),
    slide_of_ge (radiusC_window h).2 (radiusD_window h).1.le,
    slide_at (radiusD_window h).1 (radiusD_window h).2]

private theorem radiusOrder_zero (h : Height) : radiusOrder h 0 = 0 :=
  radiusOrder_fixed_small h (by norm_num)

private theorem continuous_radiusA : Continuous radiusA := continuous_const.sub continuous_outer
private theorem continuous_radiusB : Continuous radiusB := continuous_const.sub continuous_inner
private theorem continuous_radiusC : Continuous radiusC := continuous_const.add continuous_inner
private theorem continuous_radiusD : Continuous radiusD := continuous_const.add continuous_outer

private theorem continuous_radiusOrder : Continuous (fun q : Height × ℝ ↦ radiusOrder q.1 q.2) := by
  simp only [radiusOrder_apply]
  have ha := slide_continuous (b := fun _ ↦ radiusA zeroHeight)
    (continuous_radiusA.comp continuous_fst) continuous_const continuous_snd
    (fun q : Height × ℝ ↦ (radiusA_window q.1).1) (fun q ↦ (radiusA_window q.1).2)
  have hb := slide_continuous (b := fun _ ↦ radiusB zeroHeight)
    (continuous_radiusB.comp continuous_fst) continuous_const ha
    (fun q ↦ (radiusB_window q.1).1) (fun q ↦ (radiusB_window q.1).2)
  have hc := slide_continuous (b := fun _ ↦ radiusC zeroHeight)
    (continuous_radiusC.comp continuous_fst) continuous_const hb
    (fun q ↦ (radiusC_window q.1).1) (fun q ↦ (radiusC_window q.1).2)
  exact slide_continuous (continuous_radiusD.comp continuous_fst) continuous_const hc
    (fun q ↦ (radiusD_window q.1).1) (fun q ↦ (radiusD_window q.1).2)

private theorem continuous_radiusOrder_symm : Continuous (fun q : Height × ℝ ↦ (radiusOrder q.1).symm q.2) := by
  simp only [radiusOrder_symm_apply]
  have hd := slide_continuous (a := fun _ ↦ radiusD zeroHeight) continuous_const
    (continuous_radiusD.comp continuous_fst)
    (continuous_snd : Continuous (Prod.snd : Height × ℝ → ℝ))
    (fun _ ↦ (radiusD_window zeroHeight).1) (fun _ ↦ (radiusD_window zeroHeight).2)
  have hc := slide_continuous (a := fun _ ↦ radiusC zeroHeight) continuous_const
    (continuous_radiusC.comp continuous_fst) hd
    (fun _ ↦ (radiusC_window zeroHeight).1) (fun _ ↦ (radiusC_window zeroHeight).2)
  have hb := slide_continuous (a := fun _ ↦ radiusB zeroHeight) continuous_const
    (continuous_radiusB.comp continuous_fst) hc
    (fun _ ↦ (radiusB_window zeroHeight).1) (fun _ ↦ (radiusB_window zeroHeight).2)
  exact slide_continuous continuous_const (continuous_radiusA.comp continuous_fst) hb
    (fun _ ↦ (radiusA_window zeroHeight).1) (fun _ ↦ (radiusA_window zeroHeight).2)

private def planeFiber (h : Height) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (1 : ℂ)).trans
    (((radiusOrder h).radialHomeomorph (radiusOrder_zero h)).trans (Homeomorph.subRight (1 : ℂ)))

private theorem planeFiber_apply (h : Height) (w : ℂ) :
    planeFiber h w = (radiusOrder h ‖w + 1‖ / ‖w + 1‖) • (w + 1) - 1 := rfl

private theorem planeFiber_symm_apply (h : Height) (w : ℂ) :
    (planeFiber h).symm w = ((radiusOrder h).symm ‖w + 1‖ / ‖w + 1‖) • (w + 1) - 1 := by
  change (((radiusOrder h).radialHomeomorph (radiusOrder_zero h)).symm (w + 1)) - 1 = _
  rw [OrderIso.radialHomeomorph_symm, OrderIso.radialHomeomorph_apply]

private theorem continuous_planeFamily {f : Height × ℝ → ℝ} (hf : Continuous f)
    (hsmall : ∀ h x, x ≤ 1 / 10 → f (h,x) = x) :
    Continuous (fun q : Height × ℂ ↦
      (f (q.1, ‖q.2 + 1‖) / ‖q.2 + 1‖) • (q.2 + 1) - 1) := by
  let g (q : Height × ℂ) := (f (q.1, ‖q.2 + 1‖) / ‖q.2 + 1‖) • (q.2 + 1) - 1
  have hn : Continuous (fun q : Height × ℂ ↦ ‖q.2 + 1‖) := (continuous_snd.add continuous_const).norm
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  by_cases hq : q.2 + 1 = 0
  · have hnear : ∀ᶠ z : Height × ℂ in 𝓝 q, ‖z.2 + 1‖ < 1 / 10 :=
      (isOpen_lt hn continuous_const).mem_nhds (show ‖q.2 + 1‖ < 1 / 10 by rw [hq]; norm_num)
    have he : Prod.snd =ᶠ[𝓝 q] g := by
      filter_upwards [hnear] with z hz
      change z.2 = (f (z.1, ‖z.2 + 1‖) / ‖z.2 + 1‖) • (z.2 + 1) - 1
      rw [hsmall _ _ hz.le]
      by_cases hz0 : z.2 + 1 = 0
      · simp only [hz0, smul_zero, zero_sub]
        exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hz0)
      · rw [div_self (norm_ne_zero_iff.mpr hz0),one_smul,add_sub_cancel_right]
    change ContinuousAt g q
    exact continuous_snd.continuousAt.congr he
  · have hdiv : ContinuousAt (fun z : Height × ℂ ↦ f (z.1, ‖z.2 + 1‖) / ‖z.2 + 1‖) q :=
      (hf.comp (continuous_fst.prodMk hn)).continuousAt.div hn.continuousAt (norm_ne_zero_iff.mpr hq)
    exact (hdiv.smul (continuous_snd.add continuous_const).continuousAt).sub continuousAt_const

/-- Straighten all four physical strand tracks across the crossing band. The original height
and the crossing circle are preserved. -/
def bandStraighten : Height × ℂ ≃ₜ Height × ℂ where
  toFun q := (q.1, planeFiber q.1 q.2)
  invFun q := (q.1, (planeFiber q.1).symm q.2)
  left_inv q := Prod.ext rfl ((planeFiber q.1).symm_apply_apply q.2)
  right_inv q := Prod.ext rfl ((planeFiber q.1).apply_symm_apply q.2)
  continuous_toFun := by
    refine continuous_fst.prodMk ?_
    have h := continuous_planeFamily continuous_radiusOrder (fun h x hx ↦ radiusOrder_fixed_small h hx)
    exact h.congr (fun q ↦ (planeFiber_apply q.1 q.2).symm)
  continuous_invFun := by
    refine continuous_fst.prodMk ?_
    have h := continuous_planeFamily continuous_radiusOrder_symm (fun h x hx ↦
      (radiusOrder h).symm_apply_eq.mpr (radiusOrder_fixed_small h hx).symm)
    exact h.congr (fun q ↦ (planeFiber_symm_apply q.1 q.2).symm)

theorem bandStraighten_height (q : Height × ℂ) : (bandStraighten q).1 = q.1 := rfl

/-- The physical crossing circle is fixed in every horizontal slice. -/
theorem bandStraighten_crossing_circle (h : Height) (w : ℂ) (hw : ‖w + 1‖ = 1) :
    (bandStraighten (h,w)).2 = w := by
  change planeFiber h w = w
  rw [planeFiber_apply,hw,radiusOrder_fixed_one,div_self one_ne_zero,one_smul,add_sub_cancel_right]

/-- Given a point on the open upward radius of the crossing disk, transport between
any two heights preserves that radius (X, lines 947–955 and 1034–1039). -/
theorem bandStraighten_transport_vertical (h k : Height) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      (bandStraighten.symm (k, (bandStraighten (h, r • Complex.I - 1)).2)).2 =
        s • Complex.I - 1 := by
  let f := (radiusOrder h).trans (radiusOrder k).symm
  have hf₀ : f 0 = 0 := by
    change (radiusOrder k).symm (radiusOrder h 0) = 0
    rw [radiusOrder_zero, OrderIso.symm_apply_eq, radiusOrder_zero]
  have hf₁ : f 1 = 1 := by
    change (radiusOrder k).symm (radiusOrder h 1) = 1
    rw [radiusOrder_fixed_one, OrderIso.symm_apply_eq, radiusOrder_fixed_one]
  refine ⟨f r, ⟨by simpa only [hf₀] using f.strictMono hr.1,
    by simpa only [hf₁] using f.strictMono hr.2⟩, ?_⟩
  have hpos : 0 < radiusOrder h r := by
    simpa only [radiusOrder_zero] using (radiusOrder h).strictMono hr.1
  change (planeFiber k).symm (planeFiber h (r • Complex.I - 1)) = f r • Complex.I - 1
  rw [planeFiber_apply, sub_add_cancel, norm_smul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hr.1.le, smul_smul, div_mul_cancel₀ _ hr.1.ne',
    planeFiber_symm_apply, sub_add_cancel, norm_smul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg hpos.le, smul_smul, div_mul_cancel₀ _ hpos.ne']
  rfl

/-- The straightening preserves the circle predicate in both directions. -/
theorem bandStraighten_norm_one_iff (h : Height) (w : ℂ) :
    ‖(bandStraighten (h,w)).2 + 1‖ = 1 ↔ ‖w + 1‖ = 1 := by
  constructor
  · intro hn
    have he := bandStraighten_crossing_circle h (bandStraighten (h,w)).2 hn
    have hw : w = (bandStraighten (h,w)).2 := (planeFiber h).injective he.symm
    rw [hw]
    exact hn
  · intro hn
    rw [bandStraighten_crossing_circle h w hn]
    exact hn

/-- Given a positive height on the imaginary axis, the point lies outside the closed
unit disk centered at `-1` (X, lines 947–955). -/
theorem one_lt_norm_imaginary_add_one (r : ℝ) (hr : 0 < r) :
    1 < ‖(r : ℂ) * Complex.I + 1‖ := by
  apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  nlinarith [sq_pos_of_pos hr]

/-- Given a point in the open upper half-plane outside the closed crossing disk,
band straightening keeps it there
(X, lines 947–955). -/
theorem bandStraighten_upper_outside (h : Height) {w : ℂ} (hw : 0 < w.im)
    (hn : 1 < ‖w + 1‖) :
    0 < (bandStraighten (h, w)).2.im ∧ 1 < ‖(bandStraighten (h, w)).2 + 1‖ := by
  have hr : 0 < ‖w + 1‖ := zero_lt_one.trans hn
  have ho : 1 < radiusOrder h ‖w + 1‖ := by
    simpa only [radiusOrder_fixed_one] using (radiusOrder h).strictMono hn
  have hscale := div_pos (zero_lt_one.trans ho) hr
  change 0 < (planeFiber h w).im ∧ 1 < ‖planeFiber h w + 1‖
  rw [planeFiber_apply, sub_add_cancel]
  constructor
  · simpa using mul_pos hscale hw
  · rwa [norm_smul, Real.norm_of_nonneg hscale.le, div_mul_cancel₀ _ hr.ne']

private theorem planeFiber_real (h : Height) {w : ℝ} (hw : -1 < w) :
    planeFiber h (w : ℂ) = ((radiusOrder h (w + 1) - 1 : ℝ) : ℂ) := by
  have hn : ‖(w : ℂ) + 1‖ = w + 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  rw [planeFiber_apply,hn,← Complex.ofReal_one,← Complex.ofReal_add,Complex.real_smul,← Complex.ofReal_mul,
    div_mul_cancel₀ _ (by linarith : w + 1 ≠ 0),← Complex.ofReal_sub]

/-- Every plotted strand point moves to the corresponding point on the fixed zero-height slice. -/
theorem bandStraighten_strandSlice (h : Height) (w : ℂ) :
    (bandStraighten (h,w)).2 ∈ strandSlice 0 ↔ w ∈ strandSlice h.val := by
  obtain ⟨hi,hio,ho⟩ := inner_outer_bounds h
  have ha : planeFiber h ((-(outer h) : ℝ) : ℂ) = ((-(outer zeroHeight) : ℝ) : ℂ) := by
    rw [planeFiber_real h (by linarith), ← show radiusA h = -outer h + 1 by ring,
      radiusOrder_trackA]
    push_cast
    ring
  have hb : planeFiber h ((-(inner h) : ℝ) : ℂ) = ((-(inner zeroHeight) : ℝ) : ℂ) := by
    rw [planeFiber_real h (by linarith), ← show radiusB h = -inner h + 1 by ring,
      radiusOrder_trackB]
    push_cast
    ring
  have hc : planeFiber h (inner h : ℂ) = (inner zeroHeight : ℂ) := by
    rw [planeFiber_real h (by linarith), ← show radiusC h = inner h + 1 by ring,
      radiusOrder_trackC]
    push_cast
    ring
  have hd : planeFiber h (outer h : ℂ) = (outer zeroHeight : ℂ) := by
    rw [planeFiber_real h (by linarith), ← show radiusD h = outer h + 1 by ring,
      radiusOrder_trackD]
    push_cast
    ring
  change planeFiber h w ∈ strandSlice zeroHeight.val ↔ _
  rw [strandSlice_eq zeroHeight,strandSlice_eq h]
  simp only [mem_insert_iff, mem_singleton_iff,← ha,← hb,← hc,← hd, (planeFiber h).injective.eq_iff]

/-- Band straightening preserves the exterior of the crossing disk (X, lines 947–955). -/
theorem bandStraighten_outside (h : Height) {w : ℂ} (hw : 1 < ‖w + 1‖) :
    1 < ‖(bandStraighten (h, w)).2 + 1‖ := by
  have hr : 0 < ‖w + 1‖ := zero_lt_one.trans hw
  have ho : 1 < radiusOrder h ‖w + 1‖ := by
    simpa only [radiusOrder_fixed_one] using (radiusOrder h).strictMono hw
  change 1 < ‖planeFiber h w + 1‖
  rw [planeFiber_apply, sub_add_cancel, norm_smul,
    Real.norm_of_nonneg (div_nonneg (zero_lt_one.trans ho).le hr.le), div_mul_cancel₀ _ hr.ne']
  exact ho

/-- The band straightening preserves the closed upper half of the exterior (X, lines 947–955). -/
theorem bandStraighten_outside_im_nonneg (h : Height) (w : ℂ) (hw : 1 < ‖w + 1‖)
    (hi : 0 ≤ w.im) : 0 ≤ (bandStraighten (h,w)).2.im := by
  have hr : 1 < radiusOrder h ‖w + 1‖ := by
    simpa only [radiusOrder_fixed_one] using (radiusOrder h).strictMono hw
  change 0 ≤ (planeFiber h w).im
  simpa [planeFiber_apply, Complex.real_smul, Complex.mul_im] using
    mul_nonneg (div_nonneg (by linarith : 0 ≤ radiusOrder h ‖w + 1‖) (norm_nonneg _)) hi

/-- A point on the upward radius outside the crossing disk remains on that radius
when the crossing band is straightened (X, lines 947–955). -/
theorem bandStraighten_outside_vertical (h : Height) (r : ℝ) (hr : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ (bandStraighten (h, r • Complex.I - 1)).2 = s • Complex.I - 1 := by
  refine ⟨radiusOrder h r, ?_, ?_⟩
  · simpa only [radiusOrder_fixed_one] using (radiusOrder h).strictMono hr
  · change planeFiber h (r • Complex.I - 1) = _
    rw [planeFiber_apply, sub_add_cancel, norm_smul, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (zero_lt_one.trans hr).le, smul_smul,
      div_mul_cancel₀ _ (zero_lt_one.trans hr).ne']

/-- The inverse band straightening transports an exterior marking on the upward radius to
the same open radius (X, lines 947–955 and 1034–1039). -/
theorem bandStraighten_symm_outside_vertical (h : Height) (r : ℝ) (hr : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ (bandStraighten.symm (h, r • Complex.I - 1)).2 = s • Complex.I - 1 := by
  have hs : 1 < (radiusOrder h).symm r := by
    apply (radiusOrder h).lt_symm_apply.mpr
    rwa [radiusOrder_fixed_one]
  refine ⟨_, hs, ?_⟩
  change (planeFiber h).symm (r • Complex.I - 1) = _
  rw [planeFiber_symm_apply, sub_add_cancel, norm_smul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by linarith : 0 ≤ r), smul_smul, div_mul_cancel₀ _ (by linarith)]

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
