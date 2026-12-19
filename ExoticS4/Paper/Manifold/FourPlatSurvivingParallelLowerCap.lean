import ExoticS4.Paper.Manifold.FourPlatCrossingArcs
import ExoticS4.Paper.Manifold.FourPlatSurvivingParallel
import ExoticS4.Lib.HomotopySphere.VanKampen.Subdivision

/-!
# The surviving parallel across the lower cap 14

The positive shifted parallel on either lower cap crosses from inside to
outside, through the lower half of the crossing cover. The relative homotopy
compares this segment to the reversed lower normal semicircle and retains the
two paths at height zero (X, lines 947–955 and 1034–1039).
-/

open Set Complex Topology
open scoped unitInterval
open OAI.AlgebraicTopology.VanKampen (restrictPath)

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private circlePoint from ExoticS4.Paper.Manifold.FourPlatTwistBox

/-- An upper bound on the positive abscissa of the height-zero cut of a lower cap
(X, lines 947–955). -/
def lowerCapRadiusBound (inner : Bool) : ℝ := if inner then 3 / 4 else 1

/-- A displacement bound ensuring the shifted cap passes strictly below the crossing disk
between its two height-zero endpoints (X, lines 947–955). -/
def lowerCapDisplacementBound (inner : Bool) : ℝ := if inner then 1 / 8 else 1 / 4

private theorem lowerCapRadiusBound_le (inner : Bool) : lowerCapRadiusBound inner ≤ 1 := by
  cases inner <;> norm_num [lowerCapRadiusBound]

private theorem lowerCapDisplacementBound_le (inner : Bool) :
    lowerCapDisplacementBound inner ≤ 1 / 4 := by
  cases inner <;> norm_num [lowerCapDisplacementBound]

private def capOrdinate (inner : Bool) (x : ℝ) : ℝ :=
  if inner then √(1 - x ^ 2) else -√(1 - x ^ 2)

/-- The physical height of a shifted lower cap at real abscissa `x`
(X, lines 947–955). -/
def lowerCapParallelHeight (inner : Bool) (ε x : ℝ) : ℝ :=
  2 * (x ^ 2 + ε ^ 2) - 1 + capOrdinate inner x / 2

private theorem lowerCapParallelHeight_continuous (inner : Bool) (ε : ℝ) :
    Continuous (lowerCapParallelHeight inner ε) := by
  cases inner
  · change Continuous (fun x : ℝ ↦ 2 * (x ^ 2 + ε ^ 2) - 1 + -√(1 - x ^ 2) / 2)
    fun_prop
  · change Continuous (fun x : ℝ ↦ 2 * (x ^ 2 + ε ^ 2) - 1 + √(1 - x ^ 2) / 2)
    fun_prop

private theorem lowerCapParallelHeight_half_neg {inner : Bool} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner) :
    lowerCapParallelHeight inner ε (1 / 2) < 0 := by
  have hq := (sq_le_sq₀ hε.le (show 0 ≤ lowerCapDisplacementBound inner by cases inner <;>
    norm_num [lowerCapDisplacementBound])).mpr hε'
  have hs : √(1 - (1 / 2 : ℝ) ^ 2) < 7 / 8 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  cases inner
  · change ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 at hq
    change 2 * ((1 / 2 : ℝ) ^ 2 + ε ^ 2) - 1 + -√(1 - (1 / 2 : ℝ) ^ 2) / 2 < 0
    linarith only [hq, Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2)]
  · change ε ^ 2 ≤ (1 / 8 : ℝ) ^ 2 at hq
    change 2 * ((1 / 2 : ℝ) ^ 2 + ε ^ 2) - 1 + √(1 - (1 / 2 : ℝ) ^ 2) / 2 < 0
    linarith only [hq, hs]

private theorem lowerCapParallelHeight_bound_pos (inner : Bool) (ε : ℝ) :
    0 < lowerCapParallelHeight inner ε (lowerCapRadiusBound inner) := by
  cases inner
  · change 0 < 2 * ((1 : ℝ) ^ 2 + ε ^ 2) - 1 + -√(1 - (1 : ℝ) ^ 2) / 2
    norm_num
    nlinarith only [sq_nonneg ε]
  · change 0 < 2 * ((3 / 4 : ℝ) ^ 2 + ε ^ 2) - 1 + √(1 - (3 / 4 : ℝ) ^ 2) / 2
    linarith only [sq_nonneg ε, Real.sqrt_nonneg (1 - (3 / 4 : ℝ) ^ 2)]

/-- Each shifted lower cap crosses height zero at two opposite abscissas
(X, lines 947–955). -/
theorem exists_lowerCapParallelHeight_zero {inner : Bool} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner) :
    ∃ a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner), lowerCapParallelHeight inner ε a = 0 := by
  have hb : (1 / 2 : ℝ) ≤ lowerCapRadiusBound inner := by
    cases inner <;> norm_num [lowerCapRadiusBound]
  have h₀ : (0 : ℝ) ∈
      Icc (lowerCapParallelHeight inner ε (1 / 2))
        (lowerCapParallelHeight inner ε (lowerCapRadiusBound inner)) :=
    ⟨(lowerCapParallelHeight_half_neg hε hε').le, (lowerCapParallelHeight_bound_pos inner ε).le⟩
  obtain ⟨a, ha, hz⟩ := intermediate_value_Icc hb
    (lowerCapParallelHeight_continuous inner ε).continuousOn h₀
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 (fun e ↦ (lowerCapParallelHeight_half_neg hε hε').ne (e ▸ hz)),
    lt_of_le_of_ne ha.2 (fun e ↦ (lowerCapParallelHeight_bound_pos inner ε).ne' (e ▸ hz))⟩, hz⟩

private def capAbscissa (a : ℝ) (t : I) : ℝ := (2 * (t : ℝ) - 1) * a

private theorem capAbscissa_abs (a : ℝ) (ha : 0 ≤ a) (t : I) :
    |capAbscissa a t| ≤ a := by
  rw [capAbscissa, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_left ha (abs_le.mpr ⟨by linarith [t.property.1],
    by linarith [t.property.2]⟩)

private theorem capAbscissa_abs_lt (a : ℝ) (ha : 0 < a) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    |capAbscissa a t| < a := by
  rw [capAbscissa, abs_mul, abs_of_pos ha]
  have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun e ↦ h0 (Subtype.ext e.symm))
  have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ h1 (Subtype.ext e))
  exact mul_lt_of_lt_one_left ha (abs_lt.mpr ⟨by linarith, by linarith⟩)

private theorem capAbscissa_sq (a : ℝ) (ha : a ∈ Ioo (1 / 2 : ℝ) 1) (t : I) :
    capAbscissa a t ^ 2 ≤ a ^ 2 := by
  rw [← sq_abs (capAbscissa a t)]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith [ha.1])).mpr
    (capAbscissa_abs a (by linarith [ha.1]) t)

private theorem capAbscissa_sq_lt (a : ℝ) (ha : a ∈ Ioo (1 / 2 : ℝ) 1)
    (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : capAbscissa a t ^ 2 < a ^ 2 := by
  rw [← sq_abs (capAbscissa a t)]
  exact (sq_lt_sq₀ (abs_nonneg _) (by linarith [ha.1])).mpr
    (capAbscissa_abs_lt a (by linarith [ha.1]) t h0 h1)

/-- The lower cap between abscissas `-a` and `a`. The inner cap runs along the
upper semicircle of the original core parameter and the outer cap along the
lower semicircle (X, lines 947–955 and 1037–1039). -/
def lowerCapParameter (inner : Bool) (a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner)) :
    C(I, Circle) where
  toFun t := circlePoint (capAbscissa a t) (capOrdinate inner (capAbscissa a t)) (by
    have ha' := ha.2.le.trans (lowerCapRadiusBound_le inner)
    have hsq := (sq_le_sq₀ (show 0 ≤ a by linarith [ha.1]) zero_le_one).mpr ha'
    rw [one_pow] at hsq
    have hn := sub_nonneg.mpr ((capAbscissa_sq a ⟨ha.1,
      ha.2.trans_le (lowerCapRadiusBound_le inner)⟩ t).trans hsq)
    cases inner <;> simp [capOrdinate, Real.sq_sqrt hn])
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : I ↦ (capAbscissa a t, capOrdinate inner (capAbscissa a t))) by
        cases inner <;> simp only [capAbscissa, capOrdinate, Bool.false_eq_true, ite_false,
          ite_true] <;> fun_prop)).subtype_mk _

private theorem lowerCapOrdinate_inner_ge {a : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (t : I) :
    1 / 2 ≤ √(1 - capAbscissa a t ^ 2) := by
  have hs := capAbscissa_sq a ⟨ha.1, ha.2.trans (by norm_num)⟩ t
  have ha2 := (sq_le_sq₀ (by linarith [ha.1] : 0 ≤ a) (by norm_num)).mpr ha.2.le
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by linarith only [hs, ha2])]
  linarith only [hs, ha2]

private theorem lowerCapParallel_chart {inner : Bool} (ε a : ℝ)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner)) (t : I) :
    survivingParallelChart (ε, lowerCapParameter inner a ha t) =
      (⟨capAbscissa a t, ε⟩, lowerCapParallelHeight inner ε (capAbscissa a t)) := by
  apply Prod.ext
  · change (((capAbscissa a t : ℝ) : ℂ) + (ε : ℂ) * Complex.I) *
      (turn (capOrdinate inner (capAbscissa a t)) : ℂ) = _
    have hp : turn (capOrdinate inner (capAbscissa a t)) = 1 := by
      cases inner
      · exact turn_low (by
          simp only [capOrdinate, Bool.false_eq_true, ite_false]
          linarith [Real.sqrt_nonneg (1 - capAbscissa a t ^ 2)])
      · exact turn_high (lowerCapOrdinate_inner_ge ha t)
    rw [hp, Circle.coe_one, mul_one]
    apply Complex.ext <;> simp
  · change 2 * normSq (((capAbscissa a t : ℝ) : ℂ) + (ε : ℂ) * Complex.I) - 1 +
      capOrdinate inner (capAbscissa a t) / 2 = _
    simp [normSq_apply, lowerCapParallelHeight, Complex.mul_re, Complex.mul_im, sq]

private theorem lowerCapParallelHeight_increases (inner : Bool) {ε x y : ℝ} (hxy : x ^ 2 ≤ y ^ 2)
    (hy : y ^ 2 ≤ if inner then 3 / 4 else 1) :
    lowerCapParallelHeight inner ε x ≤ lowerCapParallelHeight inner ε y - (y ^ 2 - x ^ 2) := by
  have hr := Real.sqrt_le_sqrt (show 1 - y ^ 2 ≤ 1 - x ^ 2 by linarith only [hxy])
  cases inner
  · change 2 * (x ^ 2 + ε ^ 2) - 1 + -√(1 - x ^ 2) / 2 ≤
      2 * (y ^ 2 + ε ^ 2) - 1 + -√(1 - y ^ 2) / 2 - (y ^ 2 - x ^ 2)
    linarith only [hxy, hr]
  · change y ^ 2 ≤ 3 / 4 at hy
    let X := √(1 - x ^ 2)
    let Y := √(1 - y ^ 2)
    have hX : X ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith only [hxy, hy])
    have hY : Y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith only [hy])
    have hY' : 1 / 2 ≤ Y := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [hY]
      linarith only [hy])
    have hYX : Y ≤ X := hr
    have hp := mul_nonneg (sub_nonneg.mpr hYX) (show 0 ≤ X + Y - 1 by linarith)
    change 2 * (x ^ 2 + ε ^ 2) - 1 + X / 2 ≤
      2 * (y ^ 2 + ε ^ 2) - 1 + Y / 2 - (y ^ 2 - x ^ 2)
    nlinarith only [hX, hY, hp, hxy]

private theorem lowerCapRadius_sq_bound {inner : Bool} {a : ℝ}
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner)) :
    a ^ 2 ≤ if inner then 3 / 4 else 1 := by
  have ha₀ : 0 ≤ a := by linarith [ha.1]
  cases inner
  · change a ^ 2 ≤ 1
    simpa only [one_pow] using (sq_le_sq₀ ha₀ zero_le_one).mpr ha.2.le
  · change a ^ 2 ≤ 3 / 4
    have ha₂ : a ≤ 3 / 4 := ha.2.le
    exact ((sq_le_sq₀ ha₀ (by norm_num)).mpr ha₂).trans (by norm_num)

private theorem lowerCapHeight_le {inner : Bool} {ε a : ℝ}
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) (t : I) :
    lowerCapParallelHeight inner ε (capAbscissa a t) ≤ 0 := by
  have hx := capAbscissa_sq a ⟨ha.1, ha.2.trans_le (lowerCapRadiusBound_le inner)⟩ t
  linarith only [lowerCapParallelHeight_increases inner (ε := ε) (x := capAbscissa a t) (y := a)
    (by linarith only [hx]) (lowerCapRadius_sq_bound ha), hz, hx]

private theorem lowerCapHeight_neg {inner : Bool} {ε a : ℝ}
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    lowerCapParallelHeight inner ε (capAbscissa a t) < 0 := by
  have hx := capAbscissa_sq_lt a ⟨ha.1, ha.2.trans_le (lowerCapRadiusBound_le inner)⟩ t h0 h1
  linarith only [lowerCapParallelHeight_increases inner (ε := ε) (x := capAbscissa a t) (y := a)
    (by linarith only [hx]) (lowerCapRadius_sq_bound ha), hz, hx]

private def lowerPositiveRegion : Set (ℂ × ℝ) :=
  {q | 0 < q.1.im ∧ q.2 ≤ 0 ∧ (q.2 = 0 → ‖q.1 + 1‖ ≠ 1)}

private theorem lowerPositiveRegion_subset : lowerPositiveRegion ⊆ ChartLinkComplement := by
  rintro q ⟨him, hh, hr⟩ (⟨z, hz⟩ | ⟨z, hz⟩)
  · have hh' : (strand z).2 ≤ 3 / 4 := (congrArg Prod.snd hz).trans_le (by linarith)
    have he := congrArg Complex.im ((congrArg Prod.fst hz).symm.trans (lowerStrand_real hh'))
    exact him.ne' (he.trans (Complex.ofReal_im _))
  · have h0 : q.2 = 0 := (congrArg Prod.snd hz).symm
    apply hr h0
    rw [← hz]
    simp [crossing]

private theorem insideEnd_radius {a ε : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : ‖((⟨-a, ε⟩ : ℂ) + 1)‖ < 1 := by
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [add_re, add_im, one_re, one_im, add_zero]
  have h₁ := (sq_le_sq₀ (show 0 ≤ -a + 1 by linarith [ha.2]) (by norm_num)).mpr
    (show -a + 1 ≤ 1 / 2 by linarith [ha.1])
  have h₂ := (sq_le_sq₀ hε.le (by norm_num)).mpr hε'
  nlinarith only [h₁, h₂]

private theorem outsideEnd_radius {a ε : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) 1) :
    1 < ‖((⟨a, ε⟩ : ℂ) + 1)‖ := by
  exact (show 1 < a + 1 by linarith [ha.1]).trans_le (Complex.re_le_norm _)

private theorem lowerCapParallel_in_region {inner : Bool} {ε a : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) (t : I) :
    survivingParallelChart (ε, lowerCapParameter inner a ha t) ∈ lowerPositiveRegion := by
  have ha' : a ∈ Ioo (1 / 2 : ℝ) 1 := ⟨ha.1, ha.2.trans_le (lowerCapRadiusBound_le inner)⟩
  have hε'' := hε'.trans (lowerCapDisplacementBound_le inner)
  rw [lowerCapParallel_chart]
  refine ⟨hε, lowerCapHeight_le ha hz t, fun he ↦ ?_⟩
  by_cases h0 : t = 0
  · subst t
    have hx : capAbscissa a 0 = -a := by simp [capAbscissa]
    exact hx.symm ▸ (insideEnd_radius ha' hε hε'').ne
  by_cases h1 : t = 1
  · subst t
    have hx : capAbscissa a 1 = a := by norm_num [capAbscissa]
    exact hx.symm ▸ (outsideEnd_radius (ε := ε) ha').ne'
  exact ((lowerCapHeight_neg ha hz t h0 h1).ne he).elim

private def capTrack (inner : Bool) (ε a : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    C(I, ChartLinkComplement) :=
  ⟨fun t ↦ ⟨survivingParallelChart (ε, lowerCapParameter inner a ha t),
    lowerPositiveRegion_subset (lowerCapParallel_in_region hε hε' ha hz t)⟩,
    (survivingParallelChart.continuous.comp
      (continuous_const.prodMk (lowerCapParameter inner a ha).continuous)).subtype_mk _⟩

private theorem capTrack_zero (inner : Bool) (ε a : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    (capTrack inner ε a hε hε' ha hz 0).val = (⟨-a, ε⟩, 0) := by
  change survivingParallelChart (ε, lowerCapParameter inner a ha 0) = _
  rw [lowerCapParallel_chart]
  have hx : capAbscissa a 0 = -a := by simp [capAbscissa]
  have he : lowerCapParallelHeight inner ε (-a) = lowerCapParallelHeight inner ε a := by
    simp [lowerCapParallelHeight, capOrdinate]
  rw [hx, he, hz]

private theorem capTrack_one (inner : Bool) (ε a : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    (capTrack inner ε a hε hε' ha hz 1).val = (⟨a, ε⟩, 0) := by
  change survivingParallelChart (ε, lowerCapParameter inner a ha 1) = _
  rw [lowerCapParallel_chart]
  norm_num [capAbscissa, hz]

private theorem segment_im (z w : ℂ) (t : I) :
    (Path.segment z w t).im = (1 - (t : ℝ)) * z.im + (t : ℝ) * w.im := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  simp [Complex.real_smul, Complex.mul_im]

private theorem segment_re (z w : ℂ) (t : I) :
    (Path.segment z w t).re = (1 - (t : ℝ)) * z.re + (t : ℝ) * w.re := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  simp [Complex.real_smul, Complex.mul_re]

private theorem segment_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (t : I) :
    0 < (Path.segment z w t).im := by
  rw [segment_im]
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hz
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hz.le)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) hw)

private abbrev insideMarkCoord : ℂ := (11 / 12 : ℝ) • Complex.I - 1
private abbrev outsideMarkCoord : ℂ := (13 / 12 : ℝ) • Complex.I - 1

private def insideBank (a ε : ℝ) : Path insideMarkCoord (⟨-a, ε⟩ : ℂ) := Path.segment _ _

private theorem insideBank_region {a ε : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (t : I) :
    0 < (insideBank a ε t).im ∧ ‖insideBank a ε t + 1‖ < 1 := by
  refine ⟨segment_im_pos (by norm_num [insideMarkCoord, Complex.real_smul]) hε t, ?_⟩
  have hm : insideMarkCoord ∈ Metric.ball (-1 : ℂ) 1 := by
    norm_num [insideMarkCoord, Metric.mem_ball, dist_eq_norm, norm_smul]
  have hp : (⟨-a, ε⟩ : ℂ) ∈ Metric.ball (-1 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using insideEnd_radius ha hε hε'
  have ht := (convex_ball (-1 : ℂ) (1 : ℝ)).segment_subset hm hp
    (Path.range_segment insideMarkCoord (⟨-a, ε⟩ : ℂ) ▸ mem_range_self t)
  simpa [Metric.mem_ball, dist_eq_norm, insideBank] using ht

private def outsideBank (a ε : ℝ) : Path (⟨a, ε⟩ : ℂ) outsideMarkCoord :=
  (Path.segment _ (⟨a, 13 / 12⟩ : ℂ)).trans (Path.segment _ _)

private theorem outsideBank_region {a ε : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) 1)
    (hε : 0 < ε) (t : I) : 0 < (outsideBank a ε t).im ∧ 1 < ‖outsideBank a ε t + 1‖ := by
  unfold outsideBank
  rw [Path.trans_apply]
  split_ifs
  · refine ⟨segment_im_pos hε (by norm_num) _, ?_⟩
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    rw [Complex.add_re, segment_re]
    simp only [Complex.one_re]
    linarith [ha.1]
  · refine ⟨segment_im_pos (by norm_num) (by norm_num [outsideMarkCoord, Complex.real_smul]) _, ?_⟩
    apply lt_of_lt_of_le _ (Complex.im_le_norm _)
    rw [Complex.add_im, segment_im]
    simp [outsideMarkCoord, Complex.real_smul]
    ring_nf
    norm_num

private def bankInComplement {z w : ℂ} (p : Path z w)
    (h : ∀ t, 0 < (p t).im ∧ ‖p t + 1‖ ≠ 1) : C(I, ChartLinkComplement) :=
  ⟨fun t ↦ ⟨(p t, 0), lowerPositiveRegion_subset ⟨(h t).1, le_rfl, fun _ ↦ (h t).2⟩⟩,
    (p.continuous.prodMk continuous_const).subtype_mk _⟩

private theorem bankInComplement_region {z w : ℂ} (p : Path z w)
    (h : ∀ t, 0 < (p t).im ∧ ‖p t + 1‖ ≠ 1) (t : I) :
    (bankInComplement p h t).val ∈ lowerPositiveRegion :=
  ⟨(h t).1, le_rfl, fun _ ↦ (h t).2⟩

private theorem radius_ne_of_height_zero (q : ChartLinkComplement) (hh : q.val.2 = 0) :
    ‖q.val.1 + 1‖ ≠ 1 := by
  intro hr
  let u : Circle := ⟨q.val.1 + 1, mem_sphere_zero_iff_norm.mpr hr⟩
  exact q.property (Or.inr ⟨u, Prod.ext (add_sub_cancel_right q.val.1 1) hh.symm⟩)

private theorem crossingLowerArc_region (t : I) :
    (crossingLowerArc t).val ∈ lowerPositiveRegion := by
  let u := twistBoxRightHalfCircle t
  have him : 0 < (crossingLowerArc t).val.1.im := by
    change 0 < ((1 - (u : ℂ).re / 12) • Complex.I - 1).im
    simp [Complex.real_smul]
    linarith [(Complex.re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)]
  have hh : (crossingLowerArc t).val.2 ≤ 0 := by
    change (Circle.exp (Real.pi + Real.pi * (t : ℝ)) : ℂ).im / 12 ≤ 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2))) (by norm_num)
  exact ⟨him, hh, radius_ne_of_height_zero _⟩

private theorem lowerPositive_paths_homotopic {x y : ChartLinkComplement} (P Q : Path x y)
    (hP : ∀ t, (P t).val ∈ lowerPositiveRegion) (hQ : ∀ t, (Q t).val ∈ lowerPositiveRegion)
    (hneg : ∀ t : I, t ≠ 0 → t ≠ 1 → (P t).val.2 < 0) : P.Homotopic Q := by
  let F (p : I × I) : ℂ × ℝ := (1 - (p.1 : ℝ)) • (P p.2).val + (p.1 : ℝ) • (Q p.2).val
  have hF : Continuous F := by unfold F; fun_prop
  have h₀ (t : I) : F (0, t) = (P t).val := by simp [F]
  have h₁ (t : I) : F (1, t) = (Q t).val := by simp [F]
  have hx (s : I) : F (s, 0) = x.val := by
    simp only [F, Path.source, ← add_smul, sub_add_cancel, one_smul]
  have hy (s : I) : F (s, 1) = y.val := by
    simp only [F, Path.target, ← add_smul, sub_add_cancel, one_smul]
  have hm (s t : I) : F (s, t) ∈ lowerPositiveRegion := by
    by_cases hs₀ : s = 0
    · rw [hs₀, h₀]; exact hP t
    by_cases hs₁ : s = 1
    · rw [hs₁, h₁]; exact hQ t
    by_cases ht₀ : t = 0
    · simpa only [ht₀, hx, Path.source] using hP 0
    by_cases ht₁ : t = 1
    · simpa only [ht₁, hy, Path.target] using hP 1
    have hs : 0 < 1 - (s : ℝ) := sub_pos.mpr
      (lt_of_le_of_ne s.property.2 (fun e ↦ hs₁ (Subtype.ext e)))
    have him : 0 < (F (s, t)).1.im := by
      change 0 < (((1 - (s : ℝ)) • (P t).val.1) + (s : ℝ) • (Q t).val.1).im
      simp only [Complex.add_im, Complex.smul_im]
      exact add_pos_of_pos_of_nonneg (mul_pos hs (hP t).1) (mul_nonneg s.property.1 (hQ t).1.le)
    have hh : (F (s, t)).2 < 0 :=
      add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs (hneg t ht₀ ht₁))
        (mul_nonpos_of_nonneg_of_nonpos s.property.1 (hQ t).2.1)
    exact ⟨him, hh.le, fun h ↦ (hh.ne h).elim⟩
  refine ⟨{
    toFun := fun p ↦ ⟨F p, lowerPositiveRegion_subset (hm p.1 p.2)⟩
    continuous_toFun := hF.subtype_mk _
    map_zero_left := fun t ↦ Subtype.ext (h₀ t)
    map_one_left := fun t ↦ Subtype.ext (h₁ t)
    prop' := ?_ }⟩
  intro s t ht
  apply Subtype.ext
  change F (s, t) = (P t).val
  rcases ht with h | h
  · simpa only [h, Path.source] using hx s
  · change t = 1 at h
    simpa only [h, Path.target] using hy s

private theorem lowerParallelCap_plot {inner : Bool} {ε a : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0) :
    let C := capTrack inner ε a hε hε' ha hz
    ∃ (p : Path (crossingMark true) (C 0)) (q : Path (C 1) (crossingMark false)),
      (∀ t, (p t).val.2 = 0 ∧ 0 < (p t).val.1.im ∧ ‖(p t).val.1 + 1‖ < 1) ∧
      (∀ t, (q t).val.2 = 0 ∧ 0 < (q t).val.1.im ∧ 1 < ‖(q t).val.1 + 1‖) ∧
      ((p.trans (Path.id.map C.continuous)).trans q).Homotopic crossingLowerArc.symm := by
  have ha' : a ∈ Ioo (1 / 2 : ℝ) 1 := ⟨ha.1, ha.2.trans_le (lowerCapRadiusBound_le inner)⟩
  have hε'' := hε'.trans (lowerCapDisplacementBound_le inner)
  let C := capTrack inner ε a hε hε' ha hz
  let hp₀ (t : I) := (insideBank_region ha' hε hε'' t).imp_right LT.lt.ne
  let hq₀ (t : I) := (outsideBank_region ha' hε t).imp_right LT.lt.ne'
  let B := bankInComplement (insideBank a ε) hp₀
  let D := bankInComplement (outsideBank a ε) hq₀
  have hb₀ : crossingMark true = B 0 := by
    apply Subtype.ext
    exact congrArg (fun z : ℂ ↦ (z, (0 : ℝ))) (insideBank a ε).source.symm
  have hb₁ : C 0 = B 1 := by
    apply Subtype.ext
    exact (capTrack_zero inner ε a hε hε' ha hz).trans
      (congrArg (fun z : ℂ ↦ (z, (0 : ℝ))) (insideBank a ε).target.symm)
  have hd₀ : C 1 = D 0 := by
    apply Subtype.ext
    exact (capTrack_one inner ε a hε hε' ha hz).trans
      (congrArg (fun z : ℂ ↦ (z, (0 : ℝ))) (outsideBank a ε).source.symm)
  have hd₁ : crossingMark false = D 1 := by
    apply Subtype.ext
    exact congrArg (fun z : ℂ ↦ (z, (0 : ℝ))) (outsideBank a ε).target.symm
  let p := (Path.id.map B.continuous).cast hb₀ hb₁
  let q := (Path.id.map D.continuous).cast hd₀ hd₁
  have hp t : (p t).val ∈ lowerPositiveRegion := bankInComplement_region _ hp₀ t
  have hq t : (q t).val ∈ lowerPositiveRegion := bankInComplement_region _ hq₀ t
  refine ⟨p, q, ?_, ?_, ?_⟩
  · exact fun t ↦ ⟨rfl, insideBank_region ha' hε hε'' t⟩
  · exact fun t ↦ ⟨rfl, outsideBank_region ha' hε t⟩
  · let P := Path.id.map C.continuous
    let Q := p.symm.trans (crossingLowerArc.symm.trans q.symm)
    have hQ (t : I) : (Q t).val ∈ lowerPositiveRegion := by
      simp only [Q, Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact hp _
      · exact crossingLowerArc_region _
      · exact hq _
    have hPQ : P.Homotopic Q := lowerPositive_paths_homotopic P Q
      (lowerCapParallel_in_region hε hε' ha hz) hQ
      (fun t ht₀ ht₁ ↦ by
        change (survivingParallelChart (ε, lowerCapParameter inner a ha t)).2 < 0
        rw [lowerCapParallel_chart]
        exact lowerCapHeight_neg ha hz t ht₀ ht₁)
    apply (((Path.Homotopic.refl p).hcomp hPQ).hcomp (Path.Homotopic.refl q)).trans
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Q, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]

/-- The shifted parallel on each lower cap agrees with the reversed lower normal
semicircle, based by paths at height zero inside and outside the crossing circle.
The middle path is a segment of the spherical preferred-parallel representative
(X, lines 947–955 and 1034–1039). -/
theorem exists_lowerParallelCap_transport (inner : Bool) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ lowerCapDisplacementBound inner)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    ∃ (a : ℝ) (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
      (x y : ChartLinkComplement)
      (p : Path (crossingMark true) x) (q : Path y (crossingMark false))
      (hx : chartIntoSphereComplement x = survivingParallel ε hm (lowerCapParameter inner a ha 0))
      (hy : chartIntoSphereComplement y = survivingParallel ε hm (lowerCapParameter inner a ha 1)),
      (∀ t, (p t).val.2 = 0 ∧ 0 < (p t).val.1.im ∧ ‖(p t).val.1 + 1‖ < 1) ∧
      (∀ t, (q t).val.2 = 0 ∧ 0 < (q t).val.1.im ∧ 1 < ‖(q t).val.1 + 1‖) ∧
      let F := (survivingParallel ε hm).comp (lowerCapParameter inner a ha)
      let C := ((p.map chartIntoSphereComplement.continuous).trans
        ((Path.id.map F.continuous).cast hx hy)).trans (q.map chartIntoSphereComplement.continuous)
      C.Homotopic (crossingLowerArc.symm.map chartIntoSphereComplement.continuous) ∧
      PathGroup.conjPath twistToCrossingParallel
        (pathClass ((C.trans (crossingUpperArc.symm.map chartIntoSphereComplement.continuous)).cast
          crossingInsideMark_sphere.symm crossingInsideMark_sphere.symm)) =
        capCrossingMeridian⁻¹ := by
  obtain ⟨a, ha, hz⟩ := exists_lowerCapParallelHeight_zero hε hε'
  obtain ⟨p, q, hp, hq, h⟩ := lowerParallelCap_plot hε hε' ha hz
  let C := capTrack inner ε a hε hε' ha hz
  have hx : chartIntoSphereComplement (C 0) =
      survivingParallel ε hm (lowerCapParameter inner a ha 0) := rfl
  have hy : chartIntoSphereComplement (C 1) =
      survivingParallel ε hm (lowerCapParameter inner a ha 1) := rfl
  refine ⟨a, ha, _, _, p, q, hx, hy, hp, hq, ?_⟩
  have he : ((Path.id.map C.continuous).map chartIntoSphereComplement.continuous) =
      (Path.id.map ((survivingParallel ε hm).comp (lowerCapParameter inner a ha)).continuous).cast
        hx hy := Path.ext rfl
  have hs := h.map chartIntoSphereComplement
  rw [Path.map_trans, Path.map_trans, he] at hs
  refine ⟨hs, ?_⟩
  have H := (hs.hcomp
    (Path.Homotopic.refl (crossingUpperArc.symm.map chartIntoSphereComplement.continuous))).pathCast
    crossingInsideMark_sphere.symm crossingInsideMark_sphere.symm
  rw [pathClass_eq H]
  rw [← Path.map_trans, ← Path.trans_symm, ← Path.map_symm, Path.cast_symm,
    crossingArcs_meridian, pathClass_symm, map_inv, capCrossingMeridian]

/-- The lower outer cap between abscissas `-a` and `a` (X, lines 947–955
and 1037–1038). -/
abbrev lowerOuterCapParameter := lowerCapParameter false

/-- The shifted parallel on the lower 14 cap agrees with the reversed lower normal
semicircle, based by paths at height zero inside and outside the crossing circle.
The middle path is a segment of the spherical preferred-parallel representative
(X, lines 947–955 and 1034–1039). -/
theorem exists_lowerOuterParallelCap_transport (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    ∃ (a : ℝ) (ha : a ∈ Ioo (1 / 2 : ℝ) 1) (x y : ChartLinkComplement)
      (p : Path (crossingMark true) x) (q : Path y (crossingMark false))
      (hx : chartIntoSphereComplement x = survivingParallel ε hm (lowerOuterCapParameter a ha 0))
      (hy : chartIntoSphereComplement y = survivingParallel ε hm (lowerOuterCapParameter a ha 1)),
      (∀ t, (p t).val.2 = 0 ∧ 0 < (p t).val.1.im ∧ ‖(p t).val.1 + 1‖ < 1) ∧
      (∀ t, (q t).val.2 = 0 ∧ 0 < (q t).val.1.im ∧ 1 < ‖(q t).val.1 + 1‖) ∧
      let C := ((p.map chartIntoSphereComplement.continuous).trans
        ((Path.id.map ((survivingParallel ε hm).comp (lowerOuterCapParameter a ha)).continuous).cast
          hx hy)).trans (q.map chartIntoSphereComplement.continuous)
      C.Homotopic (crossingLowerArc.symm.map chartIntoSphereComplement.continuous) ∧
      PathGroup.conjPath twistToCrossingParallel
        (pathClass ((C.trans (crossingUpperArc.symm.map chartIntoSphereComplement.continuous)).cast
          crossingInsideMark_sphere.symm crossingInsideMark_sphere.symm)) =
        capCrossingMeridian⁻¹ :=
  exists_lowerParallelCap_transport false ε hε hε' hm

end ExoticS4.KnotBar.Satellite.FourPlat
