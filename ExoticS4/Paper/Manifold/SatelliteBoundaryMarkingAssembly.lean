import ExoticS4.Paper.Manifold.SatelliteKnotBarAssembly
import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryComparison
import ExoticS4.Paper.Manifold.SatelliteCutPantsModels
import ExoticS4.Paper.Manifold.DrilledBarBoundary

/-!
# The satellite boundary marking from a marked boundary diffeomorphism

The two self-cuff equations of a positive satellite boundary comparison identify the two
based self cuffs of the boundary diffeomorphism with the two strand meridians of the
physical satellite bar.  The zero-strand meridian has a phase shift, so its basing arc
passes through a rotated copy of the meridian.  Together with the native pants basing
paths this gives the tail/self-cuff bridge, and hence a `SatelliteBoundaryMarking`.
-/

set_option maxHeartbeats 2000000

open Set TauCeti TauCeti.EuclideanHalfSpace Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite StandardMarking CornerRounding CutPants DrilledTube
open EndPantsAnnuli

namespace BoundaryMarking

variable {X : Type*} [TopologicalSpace X]

/-- The based loop of a circle map at its marked basepoint. -/
def circleLoop (f : C(Circle, X)) : Path (f 1) (f 1) := f.toBasedLoop

/-- The arc along a circle map from its basepoint to the point at phase `c`. -/
def loopArc (f : C(Circle, X)) (c : ℝ) : Path (f 1) (f (Circle.exp (2*Real.pi*c))) where
  toFun s := f (Circle.exp (2*Real.pi*c*s))
  continuous_toFun := f.continuous.comp (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtypeVal))
  source' := by simp
  target' := by simp

/-- The loop of a circle map restarted at phase `c`. -/
def rotatedLoop (f : C(Circle, X)) (c : ℝ) :
    Path (f (Circle.exp (2*Real.pi*c))) (f (Circle.exp (2*Real.pi*c))) where
  toFun t := f (Circle.exp (2*Real.pi*c) * TauCeti.unitToCircle t)
  continuous_toFun := f.continuous.comp
    (continuous_const.mul TauCeti.unitToCircle.continuous)
  source' := by simp
  target' := by simp

theorem rotatedLoop_zero (f : C(Circle, X)) :
    rotatedLoop f 0 = (circleLoop f).cast (by simp) (by simp) := by
  apply Path.ext
  funext t
  change f (Circle.exp (2*Real.pi*0) * TauCeti.unitToCircle t) = f (TauCeti.unitToCircle t)
  rw [mul_zero, Circle.exp_zero, one_mul]

/-- Restarting a circle map at phase `c` is conjugate to the original based loop along the
arc from the basepoint to the new phase. -/
theorem conjPath_loopArc_rotatedLoop (f : C(Circle, X)) (c : ℝ) :
    PathGroup.conjPath (loopArc f c) (pathClass (rotatedLoop f c)) =
      pathClass (circleLoop f) := by
  apply conjPath_eq_of_homotopic
  have hcont : Continuous (fun q : I × I =>
      Circle.exp (2*Real.pi*c*(q.1 : ℝ)) * TauCeti.unitToCircle q.2) :=
    (Circle.exp.continuous.comp
      ((continuous_const.mul continuous_subtypeVal).comp continuous_fst)).mul
        (TauCeti.unitToCircle.continuous.comp continuous_snd)
  let H : C(I × I, X) :=
    { toFun := fun q => f (Circle.exp (2*Real.pi*c*q.1) * TauCeti.unitToCircle q.2)
      continuous_toFun := f.continuous.comp hcont }
  apply (homotopic_of_square H (loopArc f c) (rotatedLoop f c) (circleLoop f) (loopArc f c)
    _ _ _ _).symm
  · intro s
    change f (Circle.exp (2*Real.pi*c*s)) =
      f (Circle.exp (2*Real.pi*c*s) * TauCeti.unitToCircle 0)
    rw [TauCeti.unitToCircle_zero, mul_one]
  · intro t
    change f (Circle.exp (2*Real.pi*c) * TauCeti.unitToCircle t) =
      f (Circle.exp (2*Real.pi*c*(1:I)) * TauCeti.unitToCircle t)
    norm_num
  · intro t
    change f (TauCeti.unitToCircle t) =
      f (Circle.exp (2*Real.pi*c*(0:I)) * TauCeti.unitToCircle t)
    norm_num
  · intro s
    change f (Circle.exp (2*Real.pi*c*s)) =
      f (Circle.exp (2*Real.pi*c*s) * TauCeti.unitToCircle 1)
    rw [TauCeti.unitToCircle_one, mul_one]

/-- A straight path between two points of the unit interval. -/
def intervalPath (s t : I) : Path s t where
  toFun r := ⟨(1 - (r:ℝ)) * (s:ℝ) + (r:ℝ) * (t:ℝ),
    ⟨by nlinarith [r.property.1, r.property.2, s.property.1, t.property.1],
     by nlinarith [r.property.1, r.property.2, s.property.2, t.property.2]⟩⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable (p : ℕ) (hp : Odd p)

/-- The vertical path at `x` between two pants-product heights, in the physical bar. -/
def verticalPath (x : Pants) {s t : I} (γ : Path s t) :
    Path (physicalBar p hp (fromPants p hp (x, s)))
      (physicalBar p hp (fromPants p hp (x, t))) :=
  ((Path.refl x).prod γ).map
    ((physicalBar p hp).toContinuousMap.comp (fromPants p hp).hom).continuous

/-- Transporting a pants loop vertically between two heights does not change it. -/
theorem conjPath_verticalPath (x : Pants) (ℓ : Path x x) {s t : I} (γ : Path s t) :
    PathGroup.conjPath (verticalPath p hp x γ)
        (pathClass (ℓ.map (physicalSlice p hp t).continuous)) =
      pathClass (ℓ.map (physicalSlice p hp s).continuous) := by
  apply conjPath_eq_of_homotopic
  let F : C(Pants × I, physicalExterior p hp) :=
    (physicalBar p hp).toContinuousMap.comp (fromPants p hp).hom
  let H : C(I × I, physicalExterior p hp) :=
    F.comp (ℓ.toContinuousMap.prodMap γ.toContinuousMap)
  apply homotopic_of_square H (ℓ.map (physicalSlice p hp s).continuous)
    (verticalPath p hp x γ) (verticalPath p hp x γ)
    (ℓ.map (physicalSlice p hp t).continuous) _ _ _ _
  · intro q
    change physicalBar p hp (fromPants p hp (ℓ q, s)) =
      physicalBar p hp (fromPants p hp (ℓ q, γ 0))
    rw [γ.source]
  · intro q
    change physicalBar p hp (fromPants p hp (x, γ q)) =
      physicalBar p hp (fromPants p hp (ℓ 1, γ q))
    rw [ℓ.target]
  · intro q
    change physicalBar p hp (fromPants p hp (x, γ q)) =
      physicalBar p hp (fromPants p hp (ℓ 0, γ q))
    rw [ℓ.source]
  · intro q
    change physicalBar p hp (fromPants p hp (ℓ q, t)) =
      physicalBar p hp (fromPants p hp (ℓ q, γ 1))
    rw [γ.target]

/-- The based one-strand loop at height `t` is the first end word. -/
theorem basedLoop_one_eq_endWord (t : I) :
    pathClass ((basedLoop oneCuffAccess oneCuffLoop).map (physicalSlice p hp t).continuous) =
      endWord p hp t innerMeridianOne := by
  rw [(endWord_self_circles p hp t).1, PathGroup.conjPath_pathClass]
  simp only [basedLoop, Path.map_trans, Path.map_symm]

/-- The based zero-strand loop at height `t` is the second end word. -/
theorem basedLoop_zero_eq_endWord (t : I) :
    pathClass ((basedLoop zeroCuffAccess zeroCuffLoop).map (physicalSlice p hp t).continuous) =
      endWord p hp t innerMeridianZero := by
  rw [(endWord_self_circles p hp t).2, PathGroup.conjPath_pathClass]
  simp only [basedLoop, Path.map_trans, Path.map_symm]


/-- The physical comparison sends the compact bar basepoint at height `t` to the end basepoint. -/
theorem physicalBar_compactBarBase (t : I) :
    physicalBar p hp (compactBarBase p hp (1, t)) = endBase p hp t := by
  rw [← fromPants_base_eq]
  rfl

/-- Pull back a based loop class from the physical drilled satellite exterior to the compact
bar at `compactBarBase p hp (1, t)`. -/
def physicalBarGroup (t : I) :
    PathGroup (physicalExterior p hp) (endBase p hp t) ≃*
      PathGroup (Bar p hp) (compactBarBase p hp (1, t)) :=
  ((FundamentalGroup.homeomorphMulEquivOfEq (physicalBar p hp)
    (physicalBar_compactBarBase p hp t)).symm).op

/-- The first compact self class is the first end word, at every height. -/
theorem physicalBarGroup_endWord_one (t : I) :
    physicalBarGroup p hp t (endWord p hp t innerMeridianOne) =
      compactBarSelfClass p hp t 0 := by
  have hbase : (physicalBar p hp).toContinuousMap (compactBarBase p hp (1, t)) =
      endBase p hp t := physicalBar_compactBarBase p hp t
  have hpf : (fromPants p hp).hom (outerCuff 1, t) = compactBarBase p hp (1, t) :=
    fromPants_base_eq p hp (1, t)
  have heq : (physicalBarGroup p hp t).symm (compactBarSelfClass p hp t 0) =
      endWord p hp t innerMeridianOne := by
    change PathGroup.mapOfEq (physicalBar p hp).toContinuousMap hbase
      (PathGroup.mapOfEq (fromPants p hp).hom hpf
        (pathClass (pantsProductSelfLoop t 0))) = _
    rw [PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
      endWord, ← oneCuff_based,
      PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
      Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    apply congrArg pathClass
    ext s
    rfl
  exact ((physicalBarGroup p hp t).symm_apply_eq.mp heq).symm

/-- The second compact self class is the second end word, at every height. -/
theorem physicalBarGroup_endWord_zero (t : I) :
    physicalBarGroup p hp t (endWord p hp t innerMeridianZero) =
      compactBarSelfClass p hp t 1 := by
  have hbase : (physicalBar p hp).toContinuousMap (compactBarBase p hp (1, t)) =
      endBase p hp t := physicalBar_compactBarBase p hp t
  have hpf : (fromPants p hp).hom (outerCuff 1, t) = compactBarBase p hp (1, t) :=
    fromPants_base_eq p hp (1, t)
  have heq : (physicalBarGroup p hp t).symm (compactBarSelfClass p hp t 1) =
      endWord p hp t innerMeridianZero := by
    change PathGroup.mapOfEq (physicalBar p hp).toContinuousMap hbase
      (PathGroup.mapOfEq (fromPants p hp).hom hpf
        (pathClass (pantsProductSelfLoop t 1))) = _
    rw [PathGroup.mapOfEq_pathClass, PathGroup.mapOfEq_pathClass,
      endWord, ← zeroCuff_based,
      PathGroup.map_conjPath, PathGroup.map_pathClass, PathGroup.conjPath_pathClass,
      Path.map_symm, ← Path.map_trans, ← Path.map_trans]
    apply congrArg pathClass
    ext s
    rfl
  exact ((physicalBarGroup p hp t).symm_apply_eq.mp heq).symm


/-! ### The tail/self-cuff bridge -/

/-- Casting a loop does not change its path class when both endpoints are cast by the same
equality. -/
theorem pathClass_cast_eq' {Y : Type*} [TopologicalSpace Y] {x y : Y} (h : y = x)
    {α β : Path x x} (heq : pathClass α = pathClass β) :
    pathClass (α.cast h h) = pathClass (β.cast h h) := by
  subst h
  exact heq

/-- Casting the source of a basing path. -/
theorem basedLoop_cast_source' {Y : Type*} [TopologicalSpace Y] {a a' b : Y} (h : a' = a)
    (η : Path a b) (γ : Path b b) :
    basedLoop (η.cast h rfl) γ = (basedLoop η γ).cast h h := by
  subst h
  rfl

/-- Casting the tip of a basing path. -/
theorem basedLoop_cast_end' {Y : Type*} [TopologicalSpace Y] {a b b' : Y}
    (e : b = b') (η : Path a b) (γ : Path b' b') :
    basedLoop (η.cast rfl e.symm) γ = basedLoop η (γ.cast e e) := by
  subst e
  rfl

theorem basedLoop_trans_tail' {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (τ₁ : Path x y) (τ₂ : Path y z) (u : Path z z) :
    (basedLoop (τ₁.trans τ₂) u).Homotopic (basedLoop τ₁ (basedLoop τ₂ u)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

theorem basedLoop_homotopic' {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (τ : Path a b) {u v : Path b b} (h : u.Homotopic v) :
    (basedLoop τ u).Homotopic (basedLoop τ v) :=
  ((Path.Homotopic.refl τ).hcomp h).hcomp (Path.Homotopic.refl τ.symm)

theorem path_map_basedLoop' {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {x p : Y} (τ : Path x p) (γ : Path p p) (f : C(Y, Z)) :
    (basedLoop τ γ).map f.continuous = basedLoop (τ.map f.continuous) (γ.map f.continuous) := by
  simp only [basedLoop, Path.map_trans, Path.map_symm]

/-- Two circle maps agreeing on a full turn of phases are equal. -/
theorem circleMap_ext_of_exp_add {Y : Type*} [TopologicalSpace Y]
    (f g : C(Circle, Y)) (c : ℝ)
    (h : ∀ u : I, f (Circle.exp (c + 2*Real.pi*u)) = g (Circle.exp (c + 2*Real.pi*u))) :
    f = g := by
  apply ContinuousMap.ext
  intro w
  have hsurj : Function.Surjective (fun u : I => Circle.exp (c + 2*Real.pi*u)) := by
    intro z
    obtain ⟨u, hu⟩ := TauCeti.unitToCircle_surjective ((Circle.exp c)⁻¹ * z)
    refine ⟨u, ?_⟩
    change Circle.exp (c + 2*Real.pi*(u:ℝ)) = z
    rw [Circle.exp_add]
    change Circle.exp c * TauCeti.unitToCircle u = z
    rw [hu, mul_inv_cancel_left]
  obtain ⟨u, rfl⟩ := hsurj w
  exact h u

/-- The inclusion of a pants slice at a fixed height into the compact bar. -/
def fromPantsAt (t : I) : C(Pants, Bar p hp) :=
  (fromPants p hp).hom.comp ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

/-- The inner boundary point of the `b`-half-annulus at angular parameter `w`. -/
def halfAnnulusPoint (b : Bool) : C(Circle, Pants) where
  toFun w := (halfAnnulus b (w, 0)).val
  continuous_toFun := continuous_subtypeVal.comp
    ((halfAnnulus b).continuous.comp (continuous_id.prodMk continuous_const))

/-- The physical cuff circle in the compact bar, parametrized by the half-annulus coordinate. -/
def cuffModel (b : Bool) (t : I) : C(Circle, Bar p hp) :=
  (fromPantsAt p hp t).comp (halfAnnulusPoint b)

/-- The continuous map underlying the boundary diffeomorphism on a marked cuff. -/
def boundaryDiffeoCuff
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp))) (i : Fin 3) : C(Circle, Bar p hp) where
  toFun w := (D (positiveSatelliteBoundaryMarking.cuff i w)).val
  continuous_toFun := continuous_subtypeVal.comp
    (D.toHomeomorph.continuous.comp (positiveSatelliteBoundaryMarking.cuff i).continuous)

theorem cuffModel_true (u : I) :
    cuffModel p hp true mid (Circle.expLoop u) = fromPants p hp (oneCuffLoop u, mid) := by
  have h : ((halfAnnulus true (Circle.expLoop u, 0)).val : Pants) = oneCuffLoop u := by
    apply Subtype.ext
    exact halfAnnulus_inner true (Circle.expLoop u) |>.trans (oneCuffLoop_apply u).symm
  change fromPants p hp ((halfAnnulus true (Circle.expLoop u, 0)).val, mid) = _
  rw [h]

theorem cuffModel_false (u : I) :
    cuffModel p hp false mid (Circle.exp (-Real.arccos (1/6) + 2*Real.pi*u)) =
      fromPants p hp (zeroCuffLoop u, mid) := by
  have h : ((halfAnnulus false
      (Circle.exp (-Real.arccos (1/6) + 2*Real.pi*u), 0)).val : Pants) = zeroCuffLoop u := by
    apply Subtype.ext
    rw [halfAnnulus_inner, zeroCuffLoop_angle]
    simp [EndPantsAnnuli.center]
  change fromPants p hp
    ((halfAnnulus false (Circle.exp (-Real.arccos (1/6) + 2*Real.pi*u), 0)).val, mid) = _
  rw [h]

theorem boundaryDiffeoCuff_zero
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfZero : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
      (strandMeridian p hp longitudeWinding true w).val) :
    boundaryDiffeoCuff p hp D 0 = cuffModel p hp true mid := by
  apply circleMap_ext_of_exp_add (c := 0)
  intro u
  change (D (positiveSatelliteBoundaryMarking.cuff 0
    (Circle.exp (0 + 2*Real.pi*u)))).val = cuffModel p hp true mid
      (Circle.exp (0 + 2*Real.pi*u))
  rw [zero_add, ← Circle.expLoop_apply, cuffModel_true]
  apply (physicalBar p hp).injective
  rw [selfZero]
  exact strandMeridian_one p hp longitudeWinding u

theorem boundaryDiffeoCuff_one
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfOne : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
      (strandMeridian p hp longitudeWinding false w).val) :
    boundaryDiffeoCuff p hp D 1 = cuffModel p hp false mid := by
  apply circleMap_ext_of_exp_add (c := -Real.arccos (1/6))
  intro u
  change (D (positiveSatelliteBoundaryMarking.cuff 1
    (Circle.exp (-Real.arccos (1/6) + 2*Real.pi*u)))).val = cuffModel p hp false mid
      (Circle.exp (-Real.arccos (1/6) + 2*Real.pi*u))
  rw [cuffModel_false]
  apply (physicalBar p hp).injective
  rw [selfOne]
  exact strandMeridian_zero p hp longitudeWinding u

/-- The vertical path in the compact bar at a fixed pants point. -/
def heightPathBar (x : Pants) {s t : I} (γ : Path s t) :
    Path (fromPants p hp (x, s)) (fromPants p hp (x, t)) :=
  ((Path.refl x).prod γ).map (fromPants p hp).hom.continuous

/-- The path in the compact bar at a fixed height induced by a pants path. -/
def pantsPathBar {x y : Pants} (γ : Path x y) (t : I) :
    Path (fromPants p hp (x, t)) (fromPants p hp (y, t)) :=
  γ.map (fromPantsAt p hp t).continuous

/-- Transporting a pants loop vertically between two heights does not change it. -/
theorem conjPath_heightPathBar (x : Pants) (ℓ : Path x x) {s t : I} (γ : Path s t) :
    PathGroup.conjPath (heightPathBar p hp x γ)
        (pathClass (ℓ.map (fromPantsAt p hp t).continuous)) =
      pathClass (ℓ.map (fromPantsAt p hp s).continuous) := by
  apply conjPath_eq_of_homotopic
  let F : C(Pants × I, Bar p hp) := (fromPants p hp).hom
  let H : C(I × I, Bar p hp) := F.comp (ℓ.toContinuousMap.prodMap γ.toContinuousMap)
  apply homotopic_of_square H (ℓ.map (fromPantsAt p hp s).continuous)
    (heightPathBar p hp x γ) (heightPathBar p hp x γ)
    (ℓ.map (fromPantsAt p hp t).continuous) _ _ _ _
  · intro q
    change fromPants p hp (ℓ q, s) = fromPants p hp (ℓ q, γ 0)
    rw [γ.source]
  · intro q
    change fromPants p hp (x, γ q) = fromPants p hp (ℓ 1, γ q)
    rw [ℓ.target]
  · intro q
    change fromPants p hp (x, γ q) = fromPants p hp (ℓ 0, γ q)
    rw [ℓ.source]
  · intro q
    change fromPants p hp (ℓ q, t) = fromPants p hp (ℓ q, γ 1)
    rw [γ.target]

theorem oneCuffAccess_one : oneCuffAccess 1 = oneCuffSweep (1, 1) := by
  apply Subtype.ext
  rw [oneCuffAccess_apply, oneCuffSweep_top]
  norm_num

/-- The endpoint of the raw zero-cuff tail, written as the corresponding point of the
boundary diffeomorphism. -/
def tailZeroE
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfZero : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
      (strandMeridian p hp longitudeWinding true w).val) :
    cuffModel p hp true mid 1 = D (positiveSatelliteBoundaryMarking.cuff 0 1) :=
  (DFunLike.congr_fun (boundaryDiffeoCuff_zero p hp D selfZero) 1).symm

/-- The raw zero-cuff tail: vertical to the middle and across the one-strand access path. -/
def tailZeroRaw (t : I) : Path (fromPants p hp (outerCuff 1, t)) (cuffModel p hp true mid 1) :=
  (heightPathBar p hp (outerCuff 1) (intervalPath t mid)).trans
    ((pantsPathBar p hp oneCuffAccess mid).cast rfl (by
      rw [show cuffModel p hp true mid 1 =
          fromPants p hp ((halfAnnulus true (1, 0)).val, mid) from rfl]
      rw [show ((halfAnnulus true (1, 0)).val : Pants) = oneCuffSweep (1, 1) from by
        apply Subtype.ext
        rw [halfAnnulus_inner, oneCuffSweep_top]
        norm_num [EndPantsAnnuli.center]]))

/-- The phase of the zero-strand cuff at its marked origin. -/
def zeroPhase : ℝ := -Real.arccos (1/6) / (2*Real.pi)

/-- The endpoint of the raw one-cuff tail, written as the corresponding point of the
boundary diffeomorphism. -/
def tailOneE
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfOne : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
      (strandMeridian p hp longitudeWinding false w).val) :
    cuffModel p hp false mid 1 = D (positiveSatelliteBoundaryMarking.cuff 1 1) :=
  (DFunLike.congr_fun (boundaryDiffeoCuff_one p hp D selfOne) 1).symm

theorem tailOneArcEnd :
    cuffModel p hp false mid (Circle.exp (2*Real.pi*zeroPhase)) =
      fromPants p hp (zeroCuffLoop 0, mid) := by
  have harg : 2*Real.pi*zeroPhase = -Real.arccos (1/6) := by
    dsimp [zeroPhase]
    field_simp
    <;> ring
  rw [harg]
  simpa using cuffModel_false p hp 0

/-- The raw one-cuff tail: vertical to the middle, across the zero-strand access path, and back
along the phase arc from `-arccos(1/6)` to `0`. -/
def tailOneRaw (t : I) : Path (fromPants p hp (outerCuff 1, t)) (cuffModel p hp false mid 1) :=
  (heightPathBar p hp (outerCuff 1) (intervalPath t mid)).trans
    ((pantsPathBar p hp zeroCuffAccess mid).trans
      ((loopArc (cuffModel p hp false mid) zeroPhase).symm.cast
        (tailOneArcEnd p hp).symm rfl))

/-- The zero-cuff tail, based at the compact bar basepoint. -/
def tailZero
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfZero : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
      (strandMeridian p hp longitudeWinding true w).val) (t : I) :
    Path (compactBarBase p hp (1, t)) (D (positiveSatelliteBoundaryMarking.cuff 0 1)).val :=
  (tailZeroRaw p hp t).cast (fromPants_base_eq p hp (1, t)).symm (tailZeroE p hp D selfZero).symm

/-- The one-cuff tail, based at the compact bar basepoint. -/
def tailOne
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfOne : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
      (strandMeridian p hp longitudeWinding false w).val) (t : I) :
    Path (compactBarBase p hp (1, t)) (D (positiveSatelliteBoundaryMarking.cuff 1 1)).val :=
  (tailOneRaw p hp t).cast (fromPants_base_eq p hp (1, t)).symm (tailOneE p hp D selfOne).symm

/-- The third tail, using path connectedness of the compact bar. -/
def tailTwo
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp))) (t : I) :
    Path (compactBarBase p hp (1, t)) (D (positiveSatelliteBoundaryMarking.cuff 2 1)).val :=
  letI := barPathConnected p hp
  PathConnectedSpace.somePath _ _

/-- The three basing paths of the boundary marking. -/
def boundaryTails
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfZero : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
      (strandMeridian p hp longitudeWinding true w).val)
    (selfOne : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
      (strandMeridian p hp longitudeWinding false w).val) (t : I) :
    ∀ i : Fin 3, Path (compactBarBase p hp (1, t))
      (D (positiveSatelliteBoundaryMarking.cuff i 1)).val
  | 0 => tailZero p hp D selfZero t
  | 1 => tailOne p hp D selfOne t
  | 2 => tailTwo p hp D t

/-- The cuff loop in the compact bar induced by the boundary diffeomorphism. -/
def cuffLoopBar
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp))) (i : Fin 3) :
    Path (D (positiveSatelliteBoundaryMarking.cuff i 1)).val
      (D (positiveSatelliteBoundaryMarking.cuff i 1)).val :=
  (Circle.expLoop.map (positiveSatelliteBoundaryMarking.cuff i).continuous).map
    (continuous_subtypeVal.comp D.continuous)

theorem cuffLoopBar_zero
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfZero : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 0 w)).val =
      (strandMeridian p hp longitudeWinding true w).val) :
    (cuffLoopBar p hp D 0).cast (by
      have h := DFunLike.congr_fun (boundaryDiffeoCuff_zero p hp D selfZero) 1
      simpa only [boundaryDiffeoCuff, ContinuousMap.coe_mk] using h.symm) (by
      have h := DFunLike.congr_fun (boundaryDiffeoCuff_zero p hp D selfZero) 1
      simpa only [boundaryDiffeoCuff, ContinuousMap.coe_mk] using h.symm) =
      circleLoop (cuffModel p hp true mid) := by
  apply Path.ext
  funext s
  change (D (positiveSatelliteBoundaryMarking.cuff 0 (Circle.expLoop s))).val =
    (cuffModel p hp true mid (Circle.expLoop s))
  exact DFunLike.congr_fun (boundaryDiffeoCuff_zero p hp D selfZero) (Circle.expLoop s)

theorem cuffLoopBar_one
    (D : positiveSatelliteBoundaryMarking.carrier ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯
      ↥((𝓡∂ 3).boundary (Bar p hp)))
    (selfOne : ∀ w, physicalBar p hp (D (positiveSatelliteBoundaryMarking.cuff 1 w)).val =
      (strandMeridian p hp longitudeWinding false w).val) :
    (cuffLoopBar p hp D 1).cast (by
      have h := DFunLike.congr_fun (boundaryDiffeoCuff_one p hp D selfOne) 1
      simpa only [boundaryDiffeoCuff, ContinuousMap.coe_mk] using h.symm) (by
      have h := DFunLike.congr_fun (boundaryDiffeoCuff_one p hp D selfOne) 1
      simpa only [boundaryDiffeoCuff, ContinuousMap.coe_mk] using h.symm) =
      circleLoop (cuffModel p hp false mid) := by
  apply Path.ext
  funext s
  change (D (positiveSatelliteBoundaryMarking.cuff 1 (Circle.expLoop s))).val =
    (cuffModel p hp false mid (Circle.expLoop s))
  exact DFunLike.congr_fun (boundaryDiffeoCuff_one p hp D selfOne) (Circle.expLoop s)


/-- The circle loop of the one-strand cuff model is the one-cuff loop in the bar. -/
theorem circleLoop_cuffModel_true :
    circleLoop (cuffModel p hp true mid) =
      (oneCuffLoop.map (fromPantsAt p hp mid).continuous).cast (by
        have h := (cuffModel_true p hp 0).symm
        have he : Circle.expLoop (0 : I) = 1 := Circle.expLoop.source'
        have ho : oneCuffLoop (0 : I) = oneCuffSweep (1, 1) := oneCuffLoop.source'
        rw [he] at h
        change cuffModel p hp true mid 1 = fromPants p hp (oneCuffSweep (1, 1), mid)
        rw [← ho]
        exact h.symm) (by
        have h := (cuffModel_true p hp 0).symm
        have he : Circle.expLoop (0 : I) = 1 := Circle.expLoop.source'
        have ho : oneCuffLoop (0 : I) = oneCuffSweep (1, 1) := oneCuffLoop.source'
        rw [he] at h
        change cuffModel p hp true mid 1 = fromPants p hp (oneCuffSweep (1, 1), mid)
        rw [← ho]
        exact h.symm) := by
  apply Path.ext
  funext s
  change cuffModel p hp true mid (TauCeti.unitToCircle s) = _
  rw [TauCeti.unitToCircle_apply]
  exact cuffModel_true p hp s

/-- The circle loop of the zero-strand cuff model, restarted at the phase-shifted
origin, is the zero-cuff loop in the bar. -/
theorem rotatedLoop_cuffModel_false :
    rotatedLoop (cuffModel p hp false mid) zeroPhase =
      (zeroCuffLoop.map (fromPantsAt p hp mid).continuous).cast
        (tailOneArcEnd p hp) (tailOneArcEnd p hp) := by
  apply Path.ext
  funext s
  have harg : 2*Real.pi*zeroPhase = -Real.arccos (1/6) := by
    dsimp [zeroPhase]
    field_simp
    <;> ring
  have hcast : (zeroCuffLoop.map (fromPantsAt p hp mid).continuous).cast
      (tailOneArcEnd p hp) (tailOneArcEnd p hp) s =
      fromPants p hp (zeroCuffLoop s, mid) := by
    change fromPants p hp (zeroCuffLoop s, mid) = _
    rfl
  rw [hcast]
  change cuffModel p hp false mid
      (Circle.exp (2*Real.pi*zeroPhase) * TauCeti.unitToCircle s) = _
  rw [TauCeti.unitToCircle_apply, harg, ← Circle.exp_add]
  exact cuffModel_false p hp s

/-- The arc-tail conjugation identity in the form needed for the self cuffs. -/
theorem basedLoop_arcTail_circleLoop {Y : Type*} [TopologicalSpace Y]
    (f : C(Circle, Y)) (c : ℝ) :
    (basedLoop (loopArc f c).symm (circleLoop f)).Homotopic (rotatedLoop f c) := by
  rw [← pathClass_eq_iff]
  simp only [basedLoop, Path.symm_symm]
  exact (PathGroup.conjPath_symm_pathClass (loopArc f c) (circleLoop f)).symm.trans
    ((PathGroup.conjPath (loopArc f c)).symm_apply_eq.mpr
      (conjPath_loopArc_rotatedLoop f c).symm)


end BoundaryMarking

end ExoticS4.KnotBar.Satellite
