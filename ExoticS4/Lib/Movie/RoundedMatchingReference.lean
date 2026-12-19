/- Reference diagrams of the physical matching closures (F l.1203–1206, 1296–1300). -/
module

public import ExoticS4.Lib.Movie.RoundedMatchingSubdivision
public import ExoticS4.Lib.Movie.RoundedMatchingLink
public import ExoticS4.Lib.Movie.SmoothDiagramFraming
public import ExoticS4.Lib.Movie.EquatorialMatchingPole
public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality

/-!
# Choosing the flat reference diagrams for matching closures

The empty link and the equatorial circle have their prescribed references.
For all larger matchings the horizontal minimum in one common stereographic
chart records the matching pair and arity. The generic reference diagram
is selected only after testing for these three cases.
-/

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open Set Metric Function Gl2 Gl2.Tangle TauCeti
open SmoothSphericalCrossings
open scoped Manifold EuclideanSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private theorem matching_ext {m : ℕ} {a b : Matching m} (h : a.σ = b.σ) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem matching_one_eq (a : Matching 1) : a = Matching.oneArc := by
  apply matching_ext
  ext j
  fin_cases j
  · change (a.σ 0).val = 1
    have h : (a.σ 0).val ≠ 0 := fun hz => a.noFix 0 (Fin.ext hz)
    omega
  · change (a.σ 1).val = 0
    have h : (a.σ 1).val ≠ 1 := fun hz => a.noFix 1 (Fin.ext hz)
    omega

/-- The pairs at arity at least two (F l.1203–1206). -/
abbrev MatchingPair := Σ n : ℕ, Matching (n + 2) × Matching (n + 2)

private def pairCode : MatchingPair ↪ ℕ :=
  letI : ∀ n, Finite (Matching n) := fun _ =>
    Finite.of_injective Matching.σ (fun _ _ => matching_ext)
  letI : ∀ n, Countable (Matching (n + 2) × Matching (n + 2)) := fun _ => inferInstance
  let h := exists_injective_nat MatchingPair
  ⟨h.choose, h.choose_spec⟩

private def translation (c : MatchingPair) : ℝ := (pairCode c : ℝ) + 1

/-- The rounded links at arity at least two are translated horizontally by
an injective code for their marked matching pairs (F l.1203–1206, 1296–1300). -/
def link (c : MatchingPair) : FramedLink := sphericalLink c.2.1 c.2.2 (translation c)

private theorem endpoint_nonneg {m : ℕ} (i : Fin (2 * m)) : 0 ≤ endpoint i := by
  exact mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) (Nat.cast_nonneg _)

private theorem carrier_fst_nonneg {m : ℕ} {a b : Matching m} {p : ℝ × ℝ}
    (hp : p ∈ carrier a b) : 0 ≤ p.1 := by
  change p ∈ (⋃ i, upperArc a i) ∪ ⋃ j, lowerArc b j at hp
  rcases hp with h | h
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (endpoint_nonneg _).trans (upperArc_mem_Icc hi).1
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (endpoint_nonneg _).trans
      (upperArc_mem_Icc (show (p.1, -p.2) ∈ upperArc b i from hi)).1

private theorem origin_mem_carrier (c : MatchingPair) : (0, 0) ∈ carrier c.2.1 c.2.2 := by
  let i : Matching.Evens (c.1 + 2) := ⟨0, by exact ⟨0, rfl⟩⟩
  have hleft : leftEnd c.2.1 i = 0 := min_eq_left (Fin.zero_le _)
  refine Or.inl (mem_iUnion.mpr ⟨i, (mem_upperArc_collar _ _ _ (by norm_num)).mpr ?_⟩)
  exact ⟨le_rfl, Or.inl (by simp [hleft, endpoint])⟩

private theorem isLeast_fst_spatialCarrier (c : MatchingPair) :
    IsLeast ((fun z : E3 => (plane z).1) '' spatialCarrier c.2.1 c.2.2 (translation c))
      (translation c) := by
  constructor
  · refine ⟨planeLift (translation c, 0), ?_, ?_⟩
    · exact ⟨(0, 0), origin_mem_carrier c, by simp⟩
    · exact congrArg Prod.fst (rightInverse_plane _)
  · rintro x ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change translation c ≤ (plane (planeLift (p.1 + translation c, p.2))).1
    rw [rightInverse_plane]
    exact le_add_of_nonneg_left (carrier_fst_nonneg hp)

private theorem injective_link : Injective link := by
  intro c d h
  have hr := congrArg linkSupport h
  simp only [link, linkSupport_sphericalLink] at hr
  have hs := Set.image_injective.mpr Subtype.val_injective hr
  have hstereo : Injective (stereographic' 3 point).symm :=
    fun _ _ he => (stereographic' 3 point).symm.injOn (by simp) (by simp) he
  have hcarrier : spatialCarrier c.2.1 c.2.2 (translation c) =
      spatialCarrier d.2.1 d.2.2 (translation d) :=
    Set.image_injective.mpr hstereo hs
  have hmin := (isLeast_fst_spatialCarrier c).unique
    (hcarrier.symm ▸ isLeast_fst_spatialCarrier d)
  exact pairCode.injective (Nat.cast_injective (add_right_cancel hmin))

private theorem point_mem_equatorial : (point : E4) ∈ linkSupport equatorialUnknot := by
  refine ⟨⟨ne_zero_of_mem_unit_sphere point, ?_, ?_⟩, point.property⟩
  all_goals simp [point, EuclideanSpace.single]

private theorem link_ne_equatorial (c : MatchingPair) : link c ≠ equatorialUnknot := by
  intro h
  have hp : (point : E4) ∈ linkSupport (link c) := h.symm ▸ point_mem_equatorial
  exact point_notMem_linkSupport c.2.1 c.2.2 (translation c) hp

private theorem linkSupport_nonempty (c : MatchingPair) : (linkSupport (link c)).Nonempty := by
  have hsp : (spatialCarrier c.2.1 c.2.2 (translation c)).Nonempty :=
    ⟨_, ⟨(0, 0), origin_mem_carrier c, rfl⟩⟩
  rw [link, linkSupport_sphericalLink, sphereCarrier]
  exact (hsp.image _).image _

/-- The equatorial model at arity one and the prescribed planar models at
larger arities (F l.1203–1206, 1296–1300). -/
def roundPositive : {m : ℕ} → Matching (m + 1) → Matching (m + 1) → FramedLink
  | 0, _, _ => equatorialUnknot
  | n + 1, a, b => link ⟨n, a, b⟩

private def flatDecoration {R k : Type} [CommRing R]
    (P : Pigments R) {m : ℕ} (a b : Matching m) (X : FoamCat P k Empty) :
    DiagramDecoration MorseModel.closedBoundary (.flat X) where
  components := Arc₀.circles (Gl2DiskTheory.arcGenerator (k := k) P a)
    (Gl2DiskTheory.arcGenerator P b)
  boundaryComponent := Sum.elim Empty.elim Empty.elim
  boundary_shape := fun _ => Or.inl (fun p => nomatch p)
  overComponent := Fin.elim0
  underComponent := Fin.elim0
  correction := fun _ => 0

/-- The flat decorated diagram of the rounded matching. The component labels
are the cycles of the alternating successor, and the planar framing has no
normal correction (F l.1203–1206, 1276–1279). -/
def flatDiagram {R k : Type} [CommRing R]
    (P : Pigments R) {m : ℕ} (a b : Matching m) :
    FramedDiagram P k MorseModel.closedBoundary where
  diagram := Gl2DiskTheory.arcRoundedDiagram P a b
  decoration := flatDecoration P a b _

/-- The flat diagram with both halves marked at the seam, with the same
component labels and normal framing as the compact presentation
(F l.1203–1206, 1276–1279). -/
def seamDiagram {R k : Type} [CommRing R]
    (P : Pigments R) {m : ℕ} (a b : Matching m) :
    FramedDiagram P k MorseModel.closedBoundary where
  diagram := .flat (seamObj P a b)
  decoration := flatDecoration P a b _

/-- Every component label of the flat diagram corresponds to a component of
its actual planar carrier (F l.1203–1206). -/
theorem flatDiagram_components {R k : Type} [CommRing R]
    (P : Pigments R) {m : ℕ} (a b : Matching m) :
    (flatDiagram (k := k) P a b).decoration.components =
      Nat.card (ConnectedComponents (carrier a b)) := by
  classical
  change Arc₀.circles (Gl2DiskTheory.arcGenerator (k := k) P a) (Gl2DiskTheory.arcGenerator P b) = _
  unfold Arc₀.circles
  have h : (Gl2DiskTheory.arcGenerator (k := k) P b).perm⁻¹ *
      (Gl2DiskTheory.arcGenerator (k := k) P a).perm = a.evenPerm b :=
    Equiv.ext fun i => Subtype.ext (roundedDiagram_next (k := k) P a b i)
  rw [← Nat.card_eq_fintype_card, h]
  exact Nat.card_congr (componentsEquiv a b)

/-- The decoration of the seam diagram counts its actual cycles
(F l.1203–1206, 1296–1300). -/
theorem seamDiagram_components {R k : Type} [CommRing R]
    (P : Pigments R) {m : ℕ} (a b : Matching m) :
    (seamDiagram (k := k) P a b).decoration.components =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (seamWeb a b).next)) :=
  (flatDiagram_components (k := k) P a b).trans (Nat.card_congr (seamComponentsEquiv a b)).symm

private theorem eq_norm_sq_equatorial {x : E4} (hx : x ∈ linkSupport equatorialUnknot) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have hn : ‖x‖ = 1 := norm_eq_of_mem_sphere ⟨x, hx.2⟩
  simpa only [hn, one_pow, Fin.sum_univ_four, hx.1.2.1, hx.1.2.2,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
    (EuclideanSpace.real_norm_sq_eq x).symm

/-- Projection onto its equatorial plane gives the actual unit circle with
no crossings (F l.1203–1206, 1296–1300). -/
theorem equatorial_plane_carrier :
    (fun x : E4 => (x 0, x 1)) '' linkSupport equatorialUnknot =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact eq_norm_sq_equatorial hx
  · intro hp
    let x : E4 := !₂[p.1, p.2, 0, 0]
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [x, Fin.sum_univ_succ] using hp
    have hn : ‖x‖ = 1 := (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using hsq)
    have hx : x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr hn
    exact ⟨x, ⟨⟨ne_zero_of_mem_unit_sphere ⟨x, hx⟩, rfl, rfl⟩, hx⟩, rfl⟩

/-- The equatorial diagram uses an injective planar projection of the
prescribed link (F l.1203–1206, 1296–1300). -/
theorem equatorial_plane_inj :
    InjOn (fun x : E4 => (x 0, x 1)) (linkSupport equatorialUnknot) := by
  intro x hx y hy he
  exact PiLp.ext (fun i => by
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
    · exact hx.1.2.1.trans hy.1.2.1.symm
    · exact hx.1.2.2.trans hy.1.2.2.symm)

section Reference

variable {R k : Type} [CommRing R] (P : Pigments R)

/-- The global diagram realization together with the prescribed flat
presentations of the physical rounded matching links (F l.1203–1206, 1296–1300). -/
@[expose] def realizesLink : SphericalLinkRealization P k MorseModel.closedBoundary :=
  fun ℓ p D =>
    (linkSupport ℓ = ∅ ∧ D = MorseModel.emptyDiagram 0) ∨
      (ℓ = equatorialUnknot ∧ p.point = equatorialPole.point ∧
        D = flatDiagram P Matching.oneArc Matching.oneArc) ∨
      (∃ c : MatchingPair, ℓ = link c ∧ p.point = point ∧ D = seamDiagram P c.2.1 c.2.2) ∨
      realizesGlobalDiagram P k ℓ p D

open Classical in
/-- Prescribe the vacuum, equatorial, and larger matching references before
selecting a generic diagram (F l.1203–1206, 1296–1300). -/
def reference (ℓ : FramedLink) :
    Σ p : LinkPole ℓ, {D : FramedDiagram P k MorseModel.closedBoundary // realizesLink P ℓ p D} :=
  if h : linkSupport ℓ = ∅ then
    let p : LinkPole ℓ := ⟨point, fun hp => by simp [h] at hp⟩
    ⟨p, ⟨MorseModel.emptyDiagram 0, Or.inl ⟨h, rfl⟩⟩⟩
  else if h : ℓ = equatorialUnknot then
    let p : LinkPole ℓ := ⟨equatorialPole.point, fun hp => equatorialPole.avoids (h ▸ hp)⟩
    ⟨p, ⟨flatDiagram P Matching.oneArc Matching.oneArc, Or.inr (Or.inl ⟨h, rfl, rfl⟩)⟩⟩
  else if h : ∃ c : MatchingPair, ℓ = link c then
    let c := h.choose
    let p : LinkPole ℓ := ⟨point, fun hp => by
      have hp' : (point : E4) ∈ linkSupport (link c) := h.choose_spec ▸ hp
      exact point_notMem_linkSupport c.2.1 c.2.2 (translation c) hp'⟩
    ⟨p, ⟨seamDiagram P c.2.1 c.2.2, Or.inr (Or.inr (Or.inl ⟨c, h.choose_spec, rfl, rfl⟩))⟩⟩
  else
    let p := Classical.choice (nonempty_linkPole ℓ)
    ⟨p, ⟨SmoothSphericalCrossings.referenceDiagram P k ℓ p,
      Or.inr (Or.inr (Or.inr (referenceDiagram_represents P k ℓ p)))⟩⟩

/-- The reference at the canonical empty link has the literal vacuum complex
(F l.1287–1298). -/
theorem reference_empty [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (reference (k := k) P FramedLink.empty).2.val.diagram.complex = Diagram.vacuum := by
  classical
  have h : linkSupport FramedLink.empty = ∅ := by simp [linkSupport, FramedLink.empty]
  rw [reference, dite_eq_left h]
  rfl

/-- The one-arc round uses the equatorial pole and its single flat matching
diagram (F l.1203–1208, 1291–1298). -/
theorem reference_equatorial :
    (reference (k := k) P equatorialUnknot).1 = equatorialPole ∧
      (reference (k := k) P equatorialUnknot).2.val.diagram =
        Gl2DiskTheory.arcRoundedDiagram P Matching.oneArc Matching.oneArc := by
  classical
  rw [reference, dite_eq_right equatorialPole_support_nonempty.ne_empty,
    dite_eq_left (rfl : equatorialUnknot = equatorialUnknot)]
  exact ⟨rfl, rfl⟩

/-- Compare the compact flat complex to the actual selected reference at positive arity.
At arity one use the prescribed equatorial diagram. At larger arities use the subdivision
cylinder at the physical seam (F l.1203–1206, 1296–1300). -/
def referenceRoundPositiveEquiv [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {m : ℕ} (a b : Matching (m + 1)) :
    Cx.HEquiv (Gl2DiskTheory.arcRoundedDiagram P a b).complex
      (reference (k := k) P (roundPositive a b)).2.val.diagram.complex := by
  classical
  cases m with
  | zero =>
    rw [matching_one_eq a, matching_one_eq b]
    exact Cx.HEquiv.ofIso (CategoryTheory.eqToIso
      (congrArg Diagram.complex (reference_equatorial (k := k) P).2.symm))
  | succ n =>
    let c : MatchingPair := ⟨n, a, b⟩
    change Cx.HEquiv _ (reference (k := k) P (link c)).2.val.diagram.complex
    have h : ∃ d : MatchingPair, link c = link d := ⟨c, rfl⟩
    rw [reference, dite_eq_right (linkSupport_nonempty c).ne_empty,
      dite_eq_right (link_ne_equatorial c), dite_eq_left h]
    change Cx.HEquiv _ (seamDiagram P h.choose.2.1 h.choose.2.2).diagram.complex
    rw [show h.choose = c from injective_link h.choose_spec.symm]
    exact Cx.HEquiv.ofIso (seamComplexIso P a b)

/-- The physical round uses the canonical empty link at arity zero
(F l.1203–1206, 1296–1300). -/
def round {m : ℕ} (a b : Matching m) : FramedLink :=
  match m with
  | 0 => FramedLink.empty
  | _ + 1 => roundPositive a b

/-- The comparison for the chosen references at every arity
(F l.1203–1206, 1296–1300). -/
def referenceRoundComplexEquiv [Field k] [Algebra k R] [Invertible (2 : R)]
    {m : ℕ} (a b : Matching m) :
    Cx.HEquiv (Gl2DiskTheory.arcRoundedDiagram P a b).complex
      (reference (k := k) P (round a b)).2.val.diagram.complex :=
  match m with
  | 0 => by
    rw [round, reference_empty]
    exact Cx.HEquiv.ofIso (Gl2DiskTheory.arcRoundedVacuumIso P a b)
  | _ + 1 => referenceRoundPositiveEquiv (k := k) P a b

section Bend

variable [Field k] [Algebra k R] [Invertible (2 : R)] (hT : Transcendental k P.teeVal)

open Gl2DiskTheory in
/-- The matching Hom bends to the vacuum Hom of the selected physical round
(F l.1229–1231, 1296–1299). -/
def referenceBend {m : ℕ} (a b : Matching m) :
    (((arc P hT).disk m).Hom ((arc P hT).web a) ((arc P hT).web b)).H ≃ₗ[k]
      ((reference (k := k) P (round a b)).2.val.diagram.linkComplex).H :=
  arcBendToComplex P hT a b (referenceRoundComplexEquiv P a b)

open Gl2DiskTheory in
/-- The bend to the selected round preserves homological degree and lowers quantum degree
by the number of matching arcs (F l.1229–1231, 1296–1299). -/
theorem referenceBend_grade {m : ℕ} (a b : Matching m) (h q : ℤ) :
    ((((arc P hT).disk m).Hom ((arc P hT).web a) ((arc P hT).web b)).Hdeg h q).map
      (referenceBend P hT a b).toLinearMap =
      ((reference (k := k) P (round a b)).2.val.diagram.linkComplex).Hdeg h (q - m) := by
  simpa only [referenceBend, arcRoundShift, sub_eq_add_neg] using
    arcBendToComplex_grade P hT a b (referenceRoundComplexEquiv P a b) h q

open Gl2DiskTheory in
/-- The one-arc endomorphism homology bends to the vacuum Hom of the
equatorial reference complex (F l.1203–1208, 1296–1299). -/
def equatorialBend :
    (((arc P hT).disk 1).Hom ((arc P hT).web Matching.oneArc)
      ((arc P hT).web Matching.oneArc)).H ≃ₗ[k]
        ((reference (k := k) P equatorialUnknot).2.val.diagram.linkComplex).H :=
  arcBendToDiagram P hT Matching.oneArc Matching.oneArc _
    (reference_equatorial (k := k) P).2

open Gl2DiskTheory in
/-- The equatorial bend preserves homological degree and lowers quantum
degree by one (F l.1229–1231, 1296–1299). -/
theorem equatorialBend_grade (h q : ℤ) :
    ((((arc P hT).disk 1).Hom ((arc P hT).web Matching.oneArc)
      ((arc P hT).web Matching.oneArc)).Hdeg h q).map (equatorialBend P hT).toLinearMap =
        ((reference (k := k) P equatorialUnknot).2.val.diagram.linkComplex).Hdeg h (q - 1) := by
  simpa only [equatorialBend, arcRoundShift, sub_eq_add_neg, Nat.cast_one] using
    arcBendToDiagram_grade P hT Matching.oneArc Matching.oneArc _
      (reference_equatorial (k := k) P).2 h q

end Bend

end Reference

end ExoticS4.Movie.RoundedMatching
