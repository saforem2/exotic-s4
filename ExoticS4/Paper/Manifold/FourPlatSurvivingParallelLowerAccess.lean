import ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap
import ExoticS4.Paper.Manifold.FourPlatSurvivingParallelTwistBox
import ExoticS4.Paper.Manifold.FourPlatCrossingCapAccess

/-!
# Accesses from the twist box to the lower four-plat caps

The endpoint tracks are compared before closing the two lower cap paths.
At heights from zero to the lower face, the physical punctures are real.
The comparison uses both the plotted and the straightened coordinates,
with physical height held fixed at the endpoints (X, lines 947–955, 1034–1039).
-/

open Set Complex Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

open private readS from ExoticS4.Paper.Manifold.FourPlatComponents
open private radius_ne_of_height_zero segment_im_pos
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap

private def heightPlot : C(ℂ × ℝ, ℂ × ℝ) :=
  straightenCoordinates.toContinuousMap.comp
    ⟨fun p ↦ (p.1, 2 * (p.2 - 2 * normSq p.1 + 1)), by
      simp only [normSq_eq_norm_sq]
      fun_prop⟩

private theorem heightPlot_height (p : ℂ × ℝ) : (heightPlot p).2 = p.2 := by
  change 2 * normSq p.1 - 1 + 2 * (p.2 - 2 * normSq p.1 + 1) / 2 = p.2
  ring

private def heightCoord : C(ℂ × ℝ, ℂ × ℝ) :=
  ⟨fun p ↦ ((straightenCoordinates.symm p).1, p.2),
    (continuous_fst.comp straightenCoordinates.symm.continuous).prodMk continuous_snd⟩

private theorem heightPlot_heightCoord (p : ℂ × ℝ) : heightPlot (heightCoord p) = p := by
  let w := (straightenCoordinates.symm p).1
  let r := (straightenCoordinates.symm p).2
  have h : 2 * normSq w - 1 + r / 2 = p.2 :=
    congrArg Prod.snd (straightenCoordinates.apply_symm_apply p)
  have hr : 2 * (p.2 - 2 * normSq w + 1) = r := by linarith only [h]
  change straightenCoordinates (w, 2 * (p.2 - 2 * normSq w + 1)) = p
  rw [hr]
  exact straightenCoordinates.apply_symm_apply p

private theorem heightCoord_straighten (p : ℂ × ℝ) :
    heightCoord (straightenCoordinates p) = (p.1, (straightenCoordinates p).2) := by
  apply Prod.ext
  · change (straightenCoordinates.symm (straightenCoordinates p)).1 = p.1
    rw [straightenCoordinates.symm_apply_apply]
  · rfl

private theorem heightPlot_mem {q : ℂ × ℝ} (him : 0 < q.1.im) (hh : 0 < q.2) :
    heightPlot q ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · rw [← straightenCoordinates_circle z] at hz
    have h := congrArg (fun p : ℂ × ℝ ↦ p.1.im) (straightenCoordinates.injective hz)
    exact him.ne' h.symm
  · have he : (0 : ℝ) = (heightPlot q).2 := congrArg Prod.snd hz
    rw [heightPlot_height] at he
    exact hh.ne' he.symm

private def aboveCrossing : Set (ℂ × ℝ) :=
  {q | 0 < q.1.im ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 / 4 ∧ (q.2 = 0 → ‖q.1 + 1‖ ≠ 1)}

private theorem aboveCrossing_subset : aboveCrossing ⊆ ChartLinkComplement := by
  rintro q ⟨him, hh, hb, hr⟩ (⟨z, hz⟩ | ⟨z, hz⟩)
  · have hh' : (strand z).2 ≤ 3 / 4 := (congrArg Prod.snd hz).trans_le hb
    have he := congrArg Complex.im ((congrArg Prod.fst hz).symm.trans (lowerStrand_real hh'))
    exact him.ne' (he.trans (Complex.ofReal_im _))
  · have h0 : q.2 = 0 := (congrArg Prod.snd hz).symm
    apply hr h0
    rw [← hz]
    simp [crossing]

private theorem paths_homotopic_in_coordinates {x y : ChartLinkComplement}
    (D : C(ℂ × ℝ, ℂ × ℝ)) (P Q : Path x y) (p q : C(I, ℂ × ℝ))
    (hP : ∀ t, D (p t) = (P t).val) (hQ : ∀ t, D (q t) = (Q t).val)
    (hx : p 0 = q 0) (hy : p 1 = q 1)
    (hm : ∀ (s t : I), (s : ℝ) < 1 → t ≠ 0 → t ≠ 1 →
      D ((1 - (s : ℝ)) • p t + (s : ℝ) • q t) ∈ ChartLinkComplement) :
    P.Homotopic Q := by
  let H (a : I × I) : ℂ × ℝ := D ((1 - (a.1 : ℝ)) • p a.2 + (a.1 : ℝ) • q a.2)
  have hH : Continuous H := by unfold H; fun_prop
  have h0 (t : I) : H (0, t) = (P t).val := by simpa [H] using hP t
  have h1 (t : I) : H (1, t) = (Q t).val := by simpa [H] using hQ t
  have hX (s : I) : H (s, 0) = x.val := by
    simp [H, ← hx, ← add_smul, hP]
  have hY (s : I) : H (s, 1) = y.val := by
    simp [H, ← hy, ← add_smul, hP]
  have hC (s t : I) : H (s, t) ∈ ChartLinkComplement := by
    by_cases hs : s = 1
    · rw [hs, h1]
      exact (Q t).property
    by_cases ht : t = 0
    · rw [ht, hX]
      exact x.property
    by_cases hu : t = 1
    · rw [hu, hY]
      exact y.property
    exact hm s t (lt_of_le_of_ne s.property.2 (fun he ↦ hs (Subtype.ext he))) ht hu
  refine ⟨{
    toFun a := ⟨H a, hC a.1 a.2⟩
    continuous_toFun := hH.subtype_mk _
    map_zero_left t := Subtype.ext (h0 t)
    map_one_left t := Subtype.ext (h1 t)
    prop' := ?_ }⟩
  intro s t ht
  apply Subtype.ext
  rcases ht with ht | ht
  · change H (s, t) = (P t).val
    simpa only [ht, Path.source] using hX s
  · change t = 1 at ht
    change H (s, t) = (P t).val
    simpa only [ht, Path.target] using hY s

private theorem interpolate_im_pos {p q : ℂ × ℝ} (hp : 0 < p.1.im) (hq : 0 < q.1.im)
    (s : I) (hs : (s : ℝ) < 1) :
    0 < ((1 - (s : ℝ)) • p + (s : ℝ) • q).1.im := by
  change 0 < (((1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1) : ℂ).im
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs) hp)
    (mul_nonneg s.property.1 hq.le)

private theorem aboveCrossing_paths_homotopic {x y : ChartLinkComplement} (P Q : Path x y)
    (hP : ∀ t, (P t).val ∈ aboveCrossing) (hQ : ∀ t, (Q t).val ∈ aboveCrossing)
    (hstrict : ∀ t : I, t ≠ 0 → t ≠ 1 → 0 < (P t).val.2) : P.Homotopic Q := by
  let p := (ContinuousMap.subtypeVal ChartLinkComplement).comp P.toContinuousMap
  let q := (ContinuousMap.subtypeVal ChartLinkComplement).comp Q.toContinuousMap
  refine paths_homotopic_in_coordinates (.id _) P Q p q (fun _ ↦ rfl) (fun _ ↦ rfl)
    (congrArg Subtype.val (P.source.trans Q.source.symm))
    (congrArg Subtype.val (P.target.trans Q.target.symm)) ?_
  intro s t hs ht₀ ht₁
  apply aboveCrossing_subset
  refine ⟨interpolate_im_pos (hP t).1 (hQ t).1 s hs, ?_⟩
  have hh : 0 < (1 - (s : ℝ)) * (P t).val.2 + (s : ℝ) * (Q t).val.2 :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs) (hstrict t ht₀ ht₁))
      (mul_nonneg s.property.1 (hQ t).2.1)
  refine ⟨hh.le, ?_, fun h ↦ (hh.ne' h).elim⟩
  calc
    _ ≤ (1 - (s : ℝ)) * (3 / 4) + (s : ℝ) * (3 / 4) :=
      add_le_add (mul_le_mul_of_nonneg_left (hP t).2.2.1 (sub_nonneg.mpr s.property.2))
        (mul_le_mul_of_nonneg_left (hQ t).2.2.1 s.property.1)
    _ = 3 / 4 := by ring

private theorem heightCoord_paths_homotopic {x y : ChartLinkComplement} (P Q : Path x y)
    (hP : ∀ t, 0 < (heightCoord (P t).val).1.im)
    (hQ : ∀ t, 0 < (heightCoord (Q t).val).1.im)
    (hstrict : ∀ t : I, t ≠ 0 → t ≠ 1 → 0 < (P t).val.2)
    (hle : ∀ t, 0 ≤ (Q t).val.2) : P.Homotopic Q := by
  let f := heightCoord.comp (ContinuousMap.subtypeVal ChartLinkComplement)
  let p := f.comp P.toContinuousMap
  let q := f.comp Q.toContinuousMap
  refine paths_homotopic_in_coordinates heightPlot P Q p q
    (fun t ↦ heightPlot_heightCoord (P t).val) (fun t ↦ heightPlot_heightCoord (Q t).val)
    (congrArg f (P.source.trans Q.source.symm)) (congrArg f (P.target.trans Q.target.symm)) ?_
  intro s t hs ht₀ ht₁
  exact heightPlot_mem (interpolate_im_pos (hP t) (hQ t) s hs)
    (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs) (hstrict t ht₀ ht₁))
      (mul_nonneg s.property.1 (hle t)))

private def interpolate (t : I) (a b : ℝ) : ℝ := (1 - (t : ℝ)) * a + (t : ℝ) * b

private theorem interpolate_nonneg (t : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ interpolate t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) ha) (mul_nonneg t.property.1 hb)

private theorem interpolate_pos (t : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < interpolate t a b := by
  rcases eq_or_lt_of_le t.property.1 with he | hp
  · simpa [interpolate, ← he] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
      (mul_pos hp hb)

private theorem interpolate_le (t : I) {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    interpolate t a b ≤ c := calc
  _ ≤ (1 - (t : ℝ)) * c + (t : ℝ) * c :=
    add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left hb t.property.1)
  _ = c := by ring

private theorem le_interpolate (t : I) {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ interpolate t a b := calc
  c = (1 - (t : ℝ)) * c + (t : ℝ) * c := by ring
  _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hb t.property.1)

private def normInterpolatedChord (x y : ℂ) (t : I) : ℂ :=
  (√(interpolate t (normSq x) (normSq y)) / ‖Path.segment x y t‖) • Path.segment x y t

private theorem normInterpolatedChord_normSq {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (t : I) :
    normSq (normInterpolatedChord x y t) = interpolate t (normSq x) (normSq y) := by
  have hn := (segment_im_pos hx hy t).trans_le (Complex.im_le_norm _)
  have hh := interpolate_nonneg t (normSq_nonneg x) (normSq_nonneg y)
  rw [normSq_eq_norm_sq, normInterpolatedChord, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le),
    div_mul_cancel₀ _ hn.ne', Real.sq_sqrt hh]

private theorem normInterpolatedChord_im {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (t : I) :
    0 < (normInterpolatedChord x y t).im := by
  have hh := segment_im_pos hx hy t
  have h₁ : x ≠ 0 := fun h ↦ hx.ne' (h ▸ Complex.zero_im)
  have h₂ : y ≠ 0 := fun h ↦ hy.ne' (h ▸ Complex.zero_im)
  rw [normInterpolatedChord, Complex.smul_im, smul_eq_mul]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (interpolate_pos t (normSq_pos.mpr h₁)
    (normSq_pos.mpr h₂))) (hh.trans_le (Complex.im_le_norm _))) hh

private theorem normInterpolatedChord_zero {x y : ℂ} (hx : 0 < x.im) :
    normInterpolatedChord x y 0 = x := by
  have hn := hx.trans_le (Complex.im_le_norm x)
  rw [normInterpolatedChord, Path.source]
  have he : interpolate 0 (normSq x) (normSq y) = normSq x := by simp [interpolate]
  rw [he, normSq_eq_norm_sq, Real.sqrt_sq hn.le, div_self hn.ne', one_smul]

private theorem normInterpolatedChord_one {x y : ℂ} (hy : 0 < y.im) :
    normInterpolatedChord x y 1 = y := by
  have hn := hy.trans_le (Complex.im_le_norm y)
  rw [normInterpolatedChord, Path.target]
  have he : interpolate 1 (normSq x) (normSq y) = normSq y := by simp [interpolate]
  rw [he, normSq_eq_norm_sq, Real.sqrt_sq hn.le, div_self hn.ne', one_smul]

private theorem normInterpolatedChord_continuous {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    Continuous (normInterpolatedChord x y) := by
  have hF : Continuous (Path.segment x y) := (Path.segment x y).continuous
  have hne (t : I) : ‖Path.segment x y t‖ ≠ 0 :=
    ((segment_im_pos hx hy t).trans_le (Complex.im_le_norm _)).ne'
  unfold normInterpolatedChord interpolate
  fun_prop (disch := exact hne _)

private def unrotatedInterval (inner : Bool) : Set ℝ :=
  if inner then Ici (1 / 2) else Iic (1 / 4)

private theorem interpolate_in_unrotatedInterval (inner : Bool) (t : I) {a b : ℝ}
    (ha : a ∈ unrotatedInterval inner) (hb : b ∈ unrotatedInterval inner) :
    interpolate t a b ∈ unrotatedInterval inner := by
  cases inner
  · exact interpolate_le t ha hb
  · exact le_interpolate t ha hb

private theorem unrotatedInterval_turn (inner : Bool) {s : ℝ}
    (hs : s ∈ unrotatedInterval inner) : turn s = 1 := by
  cases inner
  · exact turn_low hs
  · exact turn_high hs

private theorem heightCoord_of_unrotated (inner : Bool) {p : ℂ × ℝ}
    (hp : readS p ∈ unrotatedInterval inner) : heightCoord p = p := by
  apply Prod.ext
  · change p.1 * (↑((turn (readS p))⁻¹) : ℂ) = p.1
    rw [unrotatedInterval_turn inner hp, inv_one, Circle.coe_one, mul_one]
  · rfl

private def referencePlot (x y : ℂ × ℝ) (hx : 0 < x.1.im) (hy : 0 < y.1.im) : C(I, ℂ × ℝ) where
  toFun t := (normInterpolatedChord x.1 y.1 t, interpolate t x.2 y.2)
  continuous_toFun := (normInterpolatedChord_continuous hx hy).prodMk (by
    unfold interpolate
    fun_prop)

private theorem referencePlot_readS (x y : ℂ × ℝ) (hx : 0 < x.1.im) (hy : 0 < y.1.im)
    (t : I) : readS (referencePlot x y hx hy t) = interpolate t (readS x) (readS y) := by
  change 2 * (interpolate t x.2 y.2 - 2 * normSq (normInterpolatedChord x.1 y.1 t) + 1) = _
  rw [normInterpolatedChord_normSq hx hy t]
  unfold readS interpolate
  ring

private theorem referencePlot_source (x y : ℂ × ℝ) (hx : 0 < x.1.im) (hy : 0 < y.1.im) :
    referencePlot x y hx hy 0 = x := by
  change (normInterpolatedChord x.1 y.1 0, interpolate 0 x.2 y.2) = x
  rw [normInterpolatedChord_zero hx]
  simp [interpolate]

private theorem referencePlot_target (x y : ℂ × ℝ) (hx : 0 < x.1.im) (hy : 0 < y.1.im) :
    referencePlot x y hx hy 1 = y := by
  change (normInterpolatedChord x.1 y.1 1, interpolate 1 x.2 y.2) = y
  rw [normInterpolatedChord_one hy]
  simp [interpolate]

private theorem referencePlot_im (x y : ℂ × ℝ) (hx : 0 < x.1.im) (hy : 0 < y.1.im) (t : I) :
    0 < (referencePlot x y hx hy t).1.im := normInterpolatedChord_im hx hy t

private theorem positive_lowerAccess {x y : ChartLinkComplement} (inner : Bool)
    (P : Path x y) (hx : x.val ∈ aboveCrossing) (hy : y.val ∈ aboveCrossing)
    (hx' : readS x.val ∈ unrotatedInterval inner) (hy' : readS y.val ∈ unrotatedInterval inner)
    (hxpos : 0 < x.val.2) (hyzero : y.val.2 = 0)
    (hP : ∀ t, 0 < (heightCoord (P t).val).1.im)
    (hstrict : ∀ t : I, t ≠ 0 → t ≠ 1 → 0 < (P t).val.2) :
    ∃ Q : Path x y, P.Homotopic Q ∧
      (∀ t, (Q t).val ∈ aboveCrossing) ∧
      (∀ t : I, t ≠ 1 → 0 < (Q t).val.2) := by
  let R := referencePlot x.val y.val hx.1 hy.1
  have hs (t : I) : readS (R t) ∈ unrotatedInterval inner := by
    rw [referencePlot_readS]
    exact interpolate_in_unrotatedInterval inner t hx' hy'
  have hpos (t : I) (ht : t ≠ 1) : 0 < (R t).2 := by
    have ht' : (t : ℝ) < 1 :=
      lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
    change 0 < interpolate t x.val.2 y.val.2
    rw [hyzero]
    simpa only [interpolate, mul_zero, add_zero] using mul_pos (sub_pos.mpr ht') hxpos
  have hm (t : I) : R t ∈ aboveCrossing := by
    refine ⟨referencePlot_im _ _ hx.1 hy.1 t, interpolate_nonneg t hx.2.1 hy.2.1,
      interpolate_le t hx.2.2.1 hy.2.2.1, ?_⟩
    intro he
    by_cases ht : t = 1
    · change ‖(referencePlot x.val y.val hx.1 hy.1 t).1 + 1‖ ≠ 1
      rw [ht, referencePlot_target]
      exact hy.2.2.2 hyzero
    · exact ((hpos t ht).ne' he).elim
  let q : C(I, ChartLinkComplement) :=
    ⟨fun t ↦ ⟨R t, aboveCrossing_subset (hm t)⟩, R.continuous.subtype_mk _⟩
  let Q := (Path.id.map q.continuous).cast
    (Subtype.ext (referencePlot_source _ _ hx.1 hy.1).symm)
    (Subtype.ext (referencePlot_target _ _ hx.1 hy.1).symm)
  refine ⟨Q, heightCoord_paths_homotopic P Q hP ?_ hstrict (fun t ↦ (hm t).2.1), hm, hpos⟩
  intro t
  change 0 < (heightCoord (R t)).1.im
  rw [heightCoord_of_unrotated inner (hs t)]
  exact (hm t).1

open private circlePoint innerParameter_bottom from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private parameter radius radius_sq radius_pos strandSide side_sq shiftedBoxChart
  shiftedBoxChart_height shiftedBoxChart_mem shiftedCoordinate shiftedCoordinate_im_pos
  incomingAccess incomingAccess_im_pos incomingAtBottom_eq
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelTwistBox
open private capOrdinate capAbscissa capTrack lowerCapParallelHeight_increases
  lowerCapRadius_sq_bound
  from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap

private def bottomRadius (i : Fin 4) : ℝ := radius i (twistBoxHeight 1)

private theorem bottomParameter_eq (i : Fin 4) :
    parameter i (twistBoxHeight 1) = if twistBoxIsInner i then 1 / 2 else -1 / 4 := by
  unfold parameter
  split
  · exact innerParameter_bottom
  · norm_num [outerParameter, twistBoxHeight]

private theorem bottomRadius_sq (i : Fin 4) :
    bottomRadius i ^ 2 = if twistBoxIsInner i then 3 / 4 else 15 / 16 := by
  rw [bottomRadius, radius_sq, bottomParameter_eq]
  split <;> norm_num

private theorem bottomRadius_pos (i : Fin 4) : 0 < bottomRadius i := radius_pos i _

private theorem bottomRadius_lt_one (i : Fin 4) : bottomRadius i < 1 := by
  apply (sq_lt_sq₀ (bottomRadius_pos i).le zero_le_one).mp
  rw [bottomRadius_sq]
  split <;> norm_num

private theorem capOrdinate_bottom (i : Fin 4) :
    capOrdinate (twistBoxIsInner i) (strandSide i * bottomRadius i) =
      parameter i (twistBoxHeight 1) := by
  unfold capOrdinate
  rw [mul_pow, side_sq, one_mul, bottomRadius_sq, bottomParameter_eq]
  split
  · norm_num
  · norm_num

private theorem lowerCapParallelHeight_bottom (i : Fin 4) (ε : ℝ) :
    lowerCapParallelHeight (twistBoxIsInner i) ε (bottomRadius i) = 3 / 4 + 2 * ε ^ 2 := by
  unfold lowerCapParallelHeight capOrdinate
  rw [bottomRadius_sq]
  split <;> norm_num <;> ring

private theorem lowerCapParallelHeight_even (inner : Bool) (ε x : ℝ) :
    lowerCapParallelHeight inner ε (-x) = lowerCapParallelHeight inner ε x := by
  simp [lowerCapParallelHeight, capOrdinate]

private theorem cutRadius_lt_bottomRadius (i : Fin 4) {ε a : ℝ}
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0) :
    a < bottomRadius i := by
  by_contra! h
  have ha₀ : 0 ≤ a := by linarith [ha.1]
  have hh := (sq_le_sq₀ (bottomRadius_pos i).le ha₀).mpr h
  have hc := lowerCapParallelHeight_increases (twistBoxIsInner i) (ε := ε) hh
    (lowerCapRadius_sq_bound ha)
  rw [lowerCapParallelHeight_bottom, hz] at hc
  linarith only [hc, hh, sq_nonneg ε]

private def stemAbscissa (i : Fin 4) (a : ℝ) (t : I) : ℝ :=
  strandSide i * interpolate t (bottomRadius i) a

private theorem stemAbscissa_sq_le (i : Fin 4) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ bottomRadius i)
    (t : I) : stemAbscissa i a t ^ 2 ≤ bottomRadius i ^ 2 := by
  rw [stemAbscissa, mul_pow, side_sq, one_mul]
  exact (sq_le_sq₀ (interpolate_nonneg t (bottomRadius_pos i).le ha) (bottomRadius_pos i).le).mpr
    (interpolate_le t le_rfl hb)

private theorem bottomRadius_sq_bound (i : Fin 4) :
    bottomRadius i ^ 2 ≤ if twistBoxIsInner i then 3 / 4 else 1 := by
  rw [bottomRadius_sq]
  split <;> norm_num

private def stemParameter (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i) :
    C(I, Circle) where
  toFun t := circlePoint (stemAbscissa i a t)
    (capOrdinate (twistBoxIsInner i) (stemAbscissa i a t)) (by
      have hn : 0 ≤ 1 - stemAbscissa i a t ^ 2 := by
        have hr := (sq_le_sq₀ (bottomRadius_pos i).le zero_le_one).mpr (bottomRadius_lt_one i).le
        linarith only [hr, stemAbscissa_sq_le i ha hb t]
      unfold capOrdinate
      split <;> simp [Real.sq_sqrt hn])
  continuous_toFun := by
    unfold circlePoint
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun t : I ↦
        (stemAbscissa i a t, capOrdinate (twistBoxIsInner i) (stemAbscissa i a t))) by
        unfold capOrdinate
        split <;> unfold stemAbscissa interpolate <;> fun_prop)).subtype_mk _

private theorem stemParameter_source (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i) :
    stemParameter i a ha hb 0 = twistBoxStrandParameter i 1 := by
  apply Subtype.ext
  change (⟨stemAbscissa i a 0, capOrdinate (twistBoxIsInner i) (stemAbscissa i a 0)⟩ : ℂ) =
    ⟨strandSide i * bottomRadius i, parameter i (twistBoxHeight 1)⟩
  have he : stemAbscissa i a 0 = strandSide i * bottomRadius i := by
    simp [stemAbscissa, interpolate]
  rw [he, capOrdinate_bottom]

private def lowerCapEndpoint (i : Fin 4) : I := if i.val < 2 then 0 else 1

private theorem stemParameter_target (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i)
    (ha' : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i))) :
    stemParameter i a ha hb 1 =
      lowerCapParameter (twistBoxIsInner i) a ha' (lowerCapEndpoint i) := by
  apply Subtype.ext
  change (⟨stemAbscissa i a 1, capOrdinate (twistBoxIsInner i) (stemAbscissa i a 1)⟩ : ℂ) =
    ⟨capAbscissa a (lowerCapEndpoint i), capOrdinate (twistBoxIsInner i)
      (capAbscissa a (lowerCapEndpoint i))⟩
  have he : stemAbscissa i a 1 = capAbscissa a (lowerCapEndpoint i) := by
    unfold stemAbscissa interpolate lowerCapEndpoint strandSide
    split <;> norm_num [capAbscissa]
  rw [he]

private theorem stemHeight_pos (i : Fin 4) {ε a : ℝ}
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0) (t : I) (ht : t ≠ 1) :
    0 < lowerCapParallelHeight (twistBoxIsInner i) ε (stemAbscissa i a t) := by
  have ha₀ : 0 ≤ a := by linarith [ha.1]
  have hb := cutRadius_lt_bottomRadius i ha hz
  have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
  have h := mul_pos (sub_pos.mpr ht') (sub_pos.mpr hb)
  have ha' : a < interpolate t (bottomRadius i) a := by
    unfold interpolate
    nlinarith only [h]
  have hsq : a ^ 2 < stemAbscissa i a t ^ 2 := by
    rw [stemAbscissa, mul_pow, side_sq, one_mul]
    exact (sq_lt_sq₀ ha₀ (ha₀.trans ha'.le)).mpr ha'
  have hbound := (stemAbscissa_sq_le i ha₀ hb.le t).trans (bottomRadius_sq_bound i)
  have hc := lowerCapParallelHeight_increases (twistBoxIsInner i) (ε := ε) hsq.le hbound
  linarith only [hz, hc, hsq]

private theorem capOrdinate_mem_unrotated (i : Fin 4) {x : ℝ}
    (h : x ^ 2 ≤ bottomRadius i ^ 2) :
    capOrdinate (twistBoxIsInner i) x ∈ unrotatedInterval (twistBoxIsInner i) := by
  by_cases hi : twistBoxIsInner i = true
  · have h' : x ^ 2 ≤ 3 / 4 := by simpa [bottomRadius_sq, hi] using h
    simp only [capOrdinate, unrotatedInterval, hi, ite_true, mem_Ici]
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith only [h'])]
    linarith only [h']
  · have hf : twistBoxIsInner i = false := Bool.eq_false_iff.mpr hi
    simp only [capOrdinate, unrotatedInterval, hf, Bool.false_eq_true, ite_false, mem_Iic]
    linarith [Real.sqrt_nonneg (1 - x ^ 2)]

private theorem stemPlot_eq (i : Fin 4) (ε a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i) (t : I) :
    survivingParallelChart (ε, stemParameter i a ha hb t) =
      (⟨stemAbscissa i a t, ε⟩,
        lowerCapParallelHeight (twistBoxIsInner i) ε (stemAbscissa i a t)) := by
  let x := stemAbscissa i a t
  have hp := unrotatedInterval_turn (twistBoxIsInner i)
    (capOrdinate_mem_unrotated i (stemAbscissa_sq_le i ha hb t))
  change straightenCoordinates ((x : ℂ) + (ε : ℂ) * Complex.I, capOrdinate (twistBoxIsInner i) x) =
    (⟨x, ε⟩, lowerCapParallelHeight (twistBoxIsInner i) ε x)
  apply Prod.ext
  · change (((x : ℂ) + (ε : ℂ) * Complex.I) * (turn (capOrdinate (twistBoxIsInner i) x) : ℂ)) = _
    rw [hp, Circle.coe_one, mul_one]
    apply Complex.ext <;> simp
  · change 2 * normSq ((x : ℂ) + (ε : ℂ) * Complex.I) - 1 +
      capOrdinate (twistBoxIsInner i) x / 2 = _
    simp [normSq_apply, lowerCapParallelHeight, Complex.mul_re, Complex.mul_im, sq]

open private twistChart_embedding continuous_boxRadial from ExoticS4.Paper.Manifold.FourPlatTwistBox
open private parallelPoint from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelTwistBox
open private bottomComparisonPath compareCoord parallelCoord
  from ExoticS4.Paper.Manifold.FourPlatPeripheral
open private bottomComparison_positive from ExoticS4.Paper.Manifold.FourPlatCrossingCapAccess

private theorem chart_complement_of_sphere (p : ℂ × ℝ) (h : chart p ∈ LinkComplement) :
    p ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · exact h (mem_iUnion_of_mem 0 ⟨z, congrArg chart hz⟩)
  · exact h (mem_iUnion_of_mem 1 ⟨z, congrArg chart hz⟩)

private def straightBottomPlot : C(↥((range boxModelPuncture)ᶜ), ChartLinkComplement) :=
  ⟨fun z ↦ ⟨(twistBoxRadial (twistBoxHeight 1) z, 3 / 4),
    chart_complement_of_sphere _ (twistBoxStraightBottom_apply z ▸
      (twistBoxStraightBottom z).property)⟩,
    ((continuous_boxRadial.comp (continuous_const.prodMk continuous_subtypeVal)).prodMk
      continuous_const).subtype_mk _⟩

private theorem straightBottomPlot_sphere (z : ↥((range boxModelPuncture)ᶜ)) :
    chartIntoSphereComplement (straightBottomPlot z) = twistBoxStraightBottom z :=
  Subtype.ext (twistBoxStraightBottom_apply z).symm

private abbrev bottomMark := straightBottomPlot twistBoxAnnularBase

private theorem bottomAccess_aboveCrossing (i : Fin 4) (t : I) :
    (straightBottomPlot (incomingAccess i t)).val ∈ aboveCrossing := by
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · let w := (incomingAccess i t : ℂ)
    change 0 < (twistBoxRadial (twistBoxHeight 1) w).im
    obtain ⟨r, hr, he⟩ := twistBoxRadial_pos_smul (twistBoxHeight 1) w
    rw [he, Complex.smul_im, smul_eq_mul]
    exact mul_pos hr (incomingAccess_im_pos i t)
  · change (0 : ℝ) ≤ 3 / 4
    norm_num
  · change (3 / 4 : ℝ) = 0 → _
    norm_num

private theorem bottomMark_aboveCrossing : bottomMark.val ∈ aboveCrossing := by
  simpa only [Path.source] using bottomAccess_aboveCrossing 0 0

private def bottomShiftTrack (i : Fin 4) (ε : ℝ) (hε : 0 < ε) : C(I, ChartLinkComplement) :=
  ⟨fun t ↦ ⟨shiftedBoxChart i ε hε (t, 1), shiftedBoxChart_mem i ε hε (t, 1)⟩,
    ((shiftedBoxChart i ε hε).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

private def stemTrack (i : Fin 4) (ε a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    C(I, ChartLinkComplement) :=
  ⟨fun t ↦ ⟨survivingParallelChart (ε, stemParameter i a ha hb t), hm _⟩,
    (survivingParallelChart.continuous.comp
      (continuous_const.prodMk (stemParameter i a ha hb).continuous)).subtype_mk _⟩

private theorem bottomShiftTrack_zero (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ bottomRadius i) :
    bottomShiftTrack i ε hε 0 = stemTrack i ε a ha hb hm 0 := by
  apply Subtype.ext
  apply twistChart_embedding.isEmbedding.injective
  change chart (shiftedBoxChart i ε hε (0, 1)) =
    chart (survivingParallelChart (ε, stemParameter i a ha hb 0))
  rw [stemParameter_source]
  exact congrArg Subtype.val ((strandParallelBoxHomotopy i ε hε hm).map_zero_left 1)

private theorem bottomShiftTrack_one (i : Fin 4) (ε : ℝ) (hε : 0 < ε)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    bottomShiftTrack i ε hε 1 = straightBottomPlot (parallelPoint i) := by
  apply Subtype.ext
  apply twistChart_embedding.isEmbedding.injective
  change chart (shiftedBoxChart i ε hε (1, 1)) =
    (chartIntoSphereComplement (straightBottomPlot (parallelPoint i))).val
  rw [straightBottomPlot_sphere, incomingAtBottom_eq]
  exact congrArg Subtype.val ((strandParallelBoxHomotopy i ε hε hm).map_one_left 1)

private theorem stemTrack_target (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    stemTrack i ε a (by linarith [ha.1]) (cutRadius_lt_bottomRadius i ha hz).le hm 1 =
      capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i) := by
  apply Subtype.ext
  change survivingParallelChart (ε, stemParameter i a _ _ 1) =
    survivingParallelChart (ε, lowerCapParameter (twistBoxIsInner i) a ha (lowerCapEndpoint i))
  rw [stemParameter_target]

private theorem readS_straighten (p : ℂ × ℝ) : readS (straightenCoordinates p) = p.2 :=
  congrArg Prod.snd (straightenCoordinates.symm_apply_apply p)

private theorem stemTrack_im (i : Fin 4) (ε a : ℝ) (hε : 0 < ε) (ha : 0 ≤ a)
    (hb : a ≤ bottomRadius i)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) (t : I) :
    0 < (heightCoord (stemTrack i ε a ha hb hm t).val).1.im := by
  change 0 < (heightCoord (straightenCoordinates
    (((stemAbscissa i a t : ℝ) : ℂ) + (ε : ℂ) * Complex.I,
      capOrdinate (twistBoxIsInner i) (stemAbscissa i a t)))).1.im
  rw [heightCoord_straighten]
  simpa using hε

private theorem bottomShiftTrack_im (i : Fin 4) (ε : ℝ) (hε : 0 < ε) (t : I) :
    0 < (heightCoord (bottomShiftTrack i ε hε t).val).1.im := by
  change 0 < (heightCoord (straightenCoordinates
    (shiftedCoordinate i ε (t, 1), parameter i (twistBoxHeight 1)))).1.im
  rw [heightCoord_straighten]
  exact shiftedCoordinate_im_pos i ε hε _

private def shiftedLowerStem (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path (straightBottomPlot (parallelPoint i))
      (capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i)) :=
  let T := stemTrack i ε a (by linarith [ha.1]) (cutRadius_lt_bottomRadius i ha hz).le hm
  let S := bottomShiftTrack i ε hε
  ((Path.id.map S.continuous).symm.cast (bottomShiftTrack_one i ε hε hm).symm
    (bottomShiftTrack_zero i ε hε hm a _ _).symm).trans
    ((Path.id.map T.continuous).cast rfl (stemTrack_target i ε a hε hε' ha hz hm).symm)

private theorem shiftedLowerStem_aboveCrossing (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    ∃ Q : Path (straightBottomPlot (parallelPoint i))
        (capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i)),
      (shiftedLowerStem i ε a hε hε' ha hz hm).Homotopic Q ∧
        (∀ t, (Q t).val ∈ aboveCrossing) ∧ (∀ t : I, t ≠ 1 → 0 < (Q t).val.2) := by
  let x := straightBottomPlot (parallelPoint i)
  let y := capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i)
  let T := stemTrack i ε a (by linarith [ha.1]) (cutRadius_lt_bottomRadius i ha hz).le hm
  have hx : x.val ∈ aboveCrossing := by
    simpa only [Path.target] using bottomAccess_aboveCrossing i 1
  have hy_eq := stemTrack_target i ε a hε hε' ha hz hm
  change T 1 = y at hy_eq
  have hyzero : y.val.2 = 0 := by
    rw [← hy_eq]
    change (survivingParallelChart (ε, stemParameter i a _ _ 1)).2 = 0
    rw [stemPlot_eq]
    change lowerCapParallelHeight (twistBoxIsInner i) ε (stemAbscissa i a 1) = 0
    have h : stemAbscissa i a 1 = strandSide i * a := by simp [stemAbscissa, interpolate]
    rw [h]
    unfold strandSide
    split <;> simpa [lowerCapParallelHeight_even] using hz
  have hy_im : 0 < y.val.1.im := by
    rw [← hy_eq]
    change 0 < (survivingParallelChart (ε, stemParameter i a _ _ 1)).1.im
    rw [stemPlot_eq]
    exact hε
  have hy : y.val ∈ aboveCrossing :=
    ⟨hy_im, hyzero.ge, hyzero.le.trans (by norm_num), radius_ne_of_height_zero y⟩
  have hx' : readS x.val ∈ unrotatedInterval (twistBoxIsInner i) := by
    have h := bottomShiftTrack_one i ε hε hm
    change bottomShiftTrack i ε hε 1 = x at h
    rw [← h]
    change readS (straightenCoordinates
      (shiftedCoordinate i ε (1, 1), parameter i (twistBoxHeight 1))) ∈ _
    rw [readS_straighten, bottomParameter_eq]
    cases twistBoxIsInner i <;> norm_num [unrotatedInterval]
  have hy' : readS y.val ∈ unrotatedInterval (twistBoxIsInner i) := by
    rw [← hy_eq]
    change readS (straightenCoordinates
      (((stemAbscissa i a 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I,
        capOrdinate (twistBoxIsInner i) (stemAbscissa i a 1))) ∈ _
    rw [readS_straighten]
    exact capOrdinate_mem_unrotated i
      (stemAbscissa_sq_le i (le_trans (by norm_num) ha.1.le)
        (cutRadius_lt_bottomRadius i ha hz).le 1)
  refine positive_lowerAccess (twistBoxIsInner i) _ hx hy hx' hy'
    (by norm_num [x, straightBottomPlot]) hyzero ?_ ?_
  · intro t
    unfold shiftedLowerStem
    rw [Path.trans_apply]
    split_ifs
    · exact bottomShiftTrack_im i ε hε _
    · exact stemTrack_im i ε a hε _ _ hm _
  · intro t ht₀ ht₁
    unfold shiftedLowerStem
    rw [Path.trans_apply]
    split_ifs with ht
    · let s : I := unitInterval.symm ⟨2 * (t : ℝ), by
        constructor <;> linarith [t.property.1]⟩
      change 0 < (shiftedBoxChart i ε hε (s, 1)).2
      rw [shiftedBoxChart_height]
      have hs := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (sub_nonneg.mpr s.property.2)) (sq_nonneg ε)
      norm_num [twistBoxHeight]
      linarith only [hs]
    · change 0 < (survivingParallelChart (ε, stemParameter i a _ _ _)).2
      rw [stemPlot_eq]
      apply stemHeight_pos i ha hz
      intro he
      apply ht₁
      apply Subtype.ext
      have he' := congrArg Subtype.val he
      change 2 * (t : ℝ) - 1 = 1 at he'
      change (t : ℝ) = 1
      linarith only [he']

open private lowerParallelCap_plot from ExoticS4.Paper.Manifold.FourPlatSurvivingParallelLowerCap
open private leftHalf_im from ExoticS4.Paper.Manifold.FourPlatPeripheral

private theorem upperArc_aboveCrossing (t : I) : (crossingUpperArc t).val ∈ aboveCrossing := by
  let u := twistBoxLeftHalfCircle t
  refine ⟨?_, ?_, ?_, radius_ne_of_height_zero _⟩
  · change 0 < ((1 - (u : ℂ).re / 12) • Complex.I - 1).im
    simp only [sub_im, Complex.smul_im, I_im, smul_eq_mul, mul_one, one_im, sub_zero]
    linarith [(Complex.re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)]
  · exact div_nonneg (leftHalf_im t) (by norm_num)
  · change (u : ℂ).im / 12 ≤ 3 / 4
    linarith [(Complex.im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)]

private theorem aboveCrossing_compare {x y : ChartLinkComplement} (P Q : Path x y)
    (hP : ∀ t, (P t).val ∈ aboveCrossing) (hQ : ∀ t, (Q t).val ∈ aboveCrossing)
    (hx : 0 < x.val.2) : P.Homotopic Q := by
  let R := Path.segment x.val y.val
  have h₀ : x.val ∈ aboveCrossing := by simpa only [Path.source] using hP 0
  have h₁ : y.val ∈ aboveCrossing := by simpa only [Path.target] using hP 1
  have hheight (t : I) : (R t).2 = interpolate t x.val.2 y.val.2 := by
    dsimp only [R]
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    rfl
  have hpos (t : I) (ht : t ≠ 1) : 0 < (R t).2 := by
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he ↦ ht (Subtype.ext he))
    rw [hheight]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hx)
      (mul_nonneg t.property.1 h₁.2.1)
  have hR (t : I) : R t ∈ aboveCrossing := by
    by_cases ht : t = 1
    · simpa only [ht, Path.target] using h₁
    have hp := hpos t ht
    refine ⟨?_, hp.le, ?_, fun h ↦ (hp.ne' h).elim⟩
    · exact segment_im_pos h₀.1 h₁.1 t
    · rw [hheight]
      exact interpolate_le t h₀.2.2.1 h₁.2.2.1
  let S : Path x y := OAI.AlgebraicTopology.VanKampen.restrictPath R ChartLinkComplement
    (fun t ↦ aboveCrossing_subset (hR t))
  have hS t : (S t).val ∈ aboveCrossing := hR t
  exact (aboveCrossing_paths_homotopic S P hS hP (fun t _ ht ↦ hpos t ht)).symm.trans
    (aboveCrossing_paths_homotopic S Q hS hQ (fun t _ ht ↦ hpos t ht))

private def bottomInsideAccess : Path (twistBoxStraightBottom twistBoxAnnularBase)
    crossingParallelBase :=
  bottomComparisonPath.symm.trans crossingParallelToBottom.symm

private theorem bottomInsideAccess_hasCoordinates (t : I) :
    ∃ q : ℂ × ℝ, chart q = (bottomInsideAccess t).val ∧ q ∈ aboveCrossing := by
  simp only [bottomInsideAccess, Path.trans_apply, Path.symm_apply]
  split_ifs
  · refine ⟨(compareCoord _ 1, 3 / 4), rfl, ?_⟩
    exact ⟨(bottomComparison_positive _).1, by norm_num, le_rfl, by norm_num⟩
  · let s : I := unitInterval.symm ⟨2 * (t : ℝ) - 1, by
      constructor <;> linarith [le_of_not_ge (show ¬(t : ℝ) ≤ 1 / 2 by assumption), t.property.2]⟩
    let q : ℂ × ℝ := (parallelCoord 1, (3 / 4) * (s : ℝ))
    have he : chart q = (bottomInsideAccess t).val := by
      unfold bottomInsideAccess
      rw [Path.trans_apply, dite_eq_right (show ¬(t : ℝ) ≤ 1 / 2 by assumption)]
      rfl
    refine ⟨q, rfl, ?_⟩
    have hm := chart_complement_of_sphere q (he ▸ (bottomInsideAccess t).property)
    refine ⟨?_, mul_nonneg (by norm_num) s.property.1,
      mul_le_of_le_one_right (by norm_num) s.property.2,
      radius_ne_of_height_zero ⟨q, hm⟩⟩
    change 0 < (parallelCoord 1).im
    norm_num [parallelCoord, Circle.coe_exp, Complex.exp_pi_div_two_mul_I, Complex.smul_im]

private def insideAccessPlot (t : I) : ℂ × ℝ := (bottomInsideAccess_hasCoordinates t).choose

private theorem insideAccessPlot_chart (t : I) : chart (insideAccessPlot t) =
    (bottomInsideAccess t).val :=
  (bottomInsideAccess_hasCoordinates t).choose_spec.1

private theorem insideAccessPlot_aboveCrossing (t : I) : insideAccessPlot t ∈ aboveCrossing :=
  (bottomInsideAccess_hasCoordinates t).choose_spec.2

private def toInsideMark : Path bottomMark (crossingMark true) where
  toFun t := ⟨insideAccessPlot t, aboveCrossing_subset (insideAccessPlot_aboveCrossing t)⟩
  continuous_toFun := Continuous.subtype_mk ((twistChart_embedding.isEmbedding.continuous_iff).mpr
    ((continuous_subtypeVal.comp bottomInsideAccess.continuous).congr
      (fun t ↦ (insideAccessPlot_chart t).symm))) _
  source' := by
    apply Subtype.ext
    apply twistChart_embedding.isEmbedding.injective
    change chart (insideAccessPlot 0) = (chartIntoSphereComplement bottomMark).val
    rw [insideAccessPlot_chart, Path.source, straightBottomPlot_sphere]
  target' := by
    apply Subtype.ext
    apply twistChart_embedding.isEmbedding.injective
    change chart (insideAccessPlot 1) = (chartIntoSphereComplement (crossingMark true)).val
    rw [insideAccessPlot_chart, Path.target, crossingInsideMark_sphere]

private theorem toInsideMark_sphere :
    ((toInsideMark.map chartIntoSphereComplement.continuous).cast
      (straightBottomPlot_sphere _).symm crossingInsideMark_sphere.symm) = bottomInsideAccess :=
  Path.ext (funext fun t ↦ Subtype.ext (insideAccessPlot_chart t))

private def bottomCapAccess (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path bottomMark (capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i)) :=
  ((incomingAccess i).map straightBottomPlot.continuous).trans
    (shiftedLowerStem i ε a hε hε' ha hz hm)

private theorem bottomCapAccess_homotopic (i : Fin 4) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound (twistBoxIsInner i))
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound (twistBoxIsInner i)))
    (hz : lowerCapParallelHeight (twistBoxIsInner i) ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
    (b : Bool) (p : Path (capTrack (twistBoxIsInner i) ε a hε hε' ha hz (lowerCapEndpoint i))
      (crossingMark b))
    (hp : ∀ t, (p t).val.2 = 0 ∧ 0 < (p t).val.1.im) :
    ((bottomCapAccess i ε a hε hε' ha hz hm).trans p).Homotopic
      (match b with
      | true => toInsideMark
      | false => toInsideMark.trans crossingUpperArc) := by
  obtain ⟨Q, hQ, hQ', _⟩ := shiftedLowerStem_aboveCrossing i ε a hε hε' ha hz hm
  let A := (incomingAccess i).map straightBottomPlot.continuous
  have h := ((Path.Homotopic.refl A).hcomp hQ).hcomp (Path.Homotopic.refl p)
  apply h.trans
  refine aboveCrossing_compare _ _ ?_ ?_ (by change (0 : ℝ) < 3 / 4; norm_num)
  · intro t
    simp only [Path.trans_apply]
    split_ifs
    · exact bottomAccess_aboveCrossing i _
    · exact hQ' _
    · exact ⟨(hp _).2, (hp _).1.ge, (hp _).1.le.trans (by norm_num),
        radius_ne_of_height_zero _⟩
  · intro t
    cases b
    · simp only [Path.trans_apply]
      split_ifs
      · exact insideAccessPlot_aboveCrossing _
      · exact upperArc_aboveCrossing _
    · exact insideAccessPlot_aboveCrossing t

/-- The endpoint strand of a lower cap, indexed by the cap and side
(X, lines 947–950 and 1037–1039). -/
abbrev lowerCapStrand (inner right : Bool) : Fin 4 :=
  if right then (if inner then 2 else 3) else (if inner then 1 else 0)

private def capEndAccess (inner right : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path bottomMark (capTrack inner ε a hε hε' ha hz (if right then 1 else 0)) := by
  cases inner <;> cases right
  · exact bottomCapAccess 0 ε a hε hε' ha hz hm
  · exact bottomCapAccess 3 ε a hε hε' ha hz hm
  · exact bottomCapAccess 1 ε a hε hε' ha hz hm
  · exact bottomCapAccess 2 ε a hε hε' ha hz hm

set_option maxHeartbeats 800000 in
-- Specializing the two dependent endpoint casts to each strand exceeds the default limit.
private theorem capEndAccess_homotopic (inner right : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement)
    (p : Path (capTrack inner ε a hε hε' ha hz (if right then 1 else 0)) (crossingMark !right))
    (hp : ∀ t, (p t).val.2 = 0 ∧ 0 < (p t).val.1.im) :
    ((capEndAccess inner right ε a hε hε' ha hz hm).trans p).Homotopic
      (match right with
      | true => toInsideMark.trans crossingUpperArc
      | false => toInsideMark) := by
  cases inner <;> cases right
  · exact bottomCapAccess_homotopic 0 ε a hε hε' ha hz hm true p hp
  · exact bottomCapAccess_homotopic 3 ε a hε hε' ha hz hm false p hp
  · exact bottomCapAccess_homotopic 1 ε a hε hε' ha hz hm true p hp
  · exact bottomCapAccess_homotopic 2 ε a hε hε' ha hz hm false p hp

set_option maxHeartbeats 800000 in
-- The quotient comparison reduces the casts at the three joins of the based cap path.
private theorem lowerCapLoop_homotopic (inner : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    let C := Path.id.map (capTrack inner ε a hε hε' ha hz).continuous
    let A := capEndAccess inner false ε a hε hε' ha hz hm
    let B := capEndAccess inner true ε a hε hε' ha hz hm
    ((A.trans C).trans B.symm).Homotopic
      ((toInsideMark.trans (crossingUpperArc.trans crossingLowerArc).symm).trans
        toInsideMark.symm) := by
  dsimp only
  obtain ⟨p, q, hp, hq, h⟩ := lowerParallelCap_plot hε hε' ha hz
  let C := Path.id.map (capTrack inner ε a hε hε' ha hz).continuous
  let A := capEndAccess inner false ε a hε hε' ha hz hm
  let B := capEndAccess inner true ε a hε hε' ha hz hm
  have hA : (A.trans p.symm).Homotopic toInsideMark :=
    capEndAccess_homotopic inner false ε a hε hε' ha hz hm p.symm
      (fun t ↦ ⟨(hp _).1, (hp _).2.1⟩)
  have hB : (B.trans q).Homotopic (toInsideMark.trans crossingUpperArc) :=
    capEndAccess_homotopic inner true ε a hε hε' ha hz hm q
      (fun t ↦ ⟨(hq t).1, (hq t).2.1⟩)
  have hB' : (B.trans q).symm.Homotopic (toInsideMark.trans crossingUpperArc).symm := by
    rw [← Path.Homotopic.Quotient.eq] at hB ⊢
    simp only [Path.Homotopic.Quotient.mk_symm, hB]
  have h' := (hA.hcomp h).hcomp hB'
  change ((A.trans C).trans B.symm).Homotopic _
  apply Path.Homotopic.trans ?_ (h'.trans ?_)
  · rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  · rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]

/-- The lower cap from the left strand to the right strand, closed by the two accesses
from the straight lower annular base (X, lines 947–955 and 1037–1039). -/
def lowerCapBasedLoop (inner : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    Path (twistBoxStraightBottom twistBoxAnnularBase)
      (twistBoxStraightBottom twistBoxAnnularBase) :=
  let C := Path.id.map (capTrack inner ε a hε hε' ha hz).continuous
  let A := capEndAccess inner false ε a hε hε' ha hz hm
  let B := capEndAccess inner true ε a hε hε' ha hz hm
  ((((A.trans C).trans B.symm).map chartIntoSphereComplement.continuous).cast
    (straightBottomPlot_sphere _).symm (straightBottomPlot_sphere _).symm)

/-- Both lower cap passages give the inverse cap crossing meridian in the same
basing as the twist-box computation (X, lines 947–955 and 1037–1039). -/
theorem lowerCapBasedLoop_word (inner : Bool) (ε a : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ lowerCapDisplacementBound inner)
    (ha : a ∈ Ioo (1 / 2 : ℝ) (lowerCapRadiusBound inner))
    (hz : lowerCapParallelHeight inner ε a = 0)
    (hm : ∀ z : Circle, survivingParallelChart (ε, z) ∈ ChartLinkComplement) :
    PathGroup.conjPath peripheralBoxTrack
        (pathClass (lowerCapBasedLoop inner ε a hε hε' ha hz hm)) =
      capCrossingMeridian⁻¹ := by
  let m := (crossingUpperArc.trans crossingLowerArc).map chartIntoSphereComplement.continuous
  let c := crossingInsideMark_sphere.symm
  have h := ((lowerCapLoop_homotopic inner ε a hε hε' ha hz hm).map
    chartIntoSphereComplement).pathCast (straightBottomPlot_sphere _).symm
      (straightBottomPlot_sphere _).symm
  change (lowerCapBasedLoop inner ε a hε hε' ha hz hm).Homotopic _ at h
  have he : (lowerCapBasedLoop inner ε a hε hε' ha hz hm).Homotopic
      ((bottomInsideAccess.trans (m.cast c c).symm).trans bottomInsideAccess.symm) := by
    convert h using 1
    simp only [Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ _ c, Path.cast_symm,
      toInsideMark_sphere]
    unfold m
    rw [Path.map_trans]
  rw [pathClass_eq he, ← PathGroup.conjPath_pathClass, ← PathGroup.conjPath_trans, pathClass_symm,
    map_inv, crossingArcs_meridian, capCrossingMeridian]
  simp only [twistToCrossingParallel, bottomInsideAccess, PathGroup.conjPath_trans]

end ExoticS4.KnotBar.Satellite.FourPlat
