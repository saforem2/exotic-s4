/-
# The constructed part of the arc-disk gluing inputs

The geometric reference data for the arc theory are already available: the
closed boundary and flat rounded matching links of `RoundedMatchingReference`
provide the boundary, realization, poles, reference diagrams, and the vacuum
endpoint.  This file packages those data, together with the Euler-characteristic
normalization of a spherical cobordism and the outgoing quantum shifts of the
same reference diagrams, into a prefix of `SphericalMovieData`.

No presentation, film, geometric-coverage, completeness, signed-movie, or
multi-input split datum is constructed here.  The remaining fields of
`ArcDiskGluingInputs` are listed at the end of this file.
-/
module

public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
public import ExoticS4.Lib.Gl2.Tangle.Shift
public import ExoticS4.Lib.Movie.RoundedMatchingReference
public import ExoticS4.Lib.Movie.LeeGraftOrientationAssembly

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.Diagram

open CategoryTheory

variable {R k C E B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

theorem eqToHom_comp_val_c3 {A : Type} [Fintype A] [DecidableEq A]
    {W : Web B A} {s t : ℤ} {Z : FoamCat P k B}
    (h : (⟨A, W, s⟩ : FoamCat P k B) = ⟨A, W, t⟩)
    (f : (⟨A, W, t⟩ : FoamCat P k B) ⟶ Z) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

theorem comp_eqToHom_val_c3 {A : Type} [Fintype A] [DecidableEq A]
    {W : Web B A} {s t : ℤ} {Z : FoamCat P k B}
    (f : Z ⟶ (⟨A, W, s⟩ : FoamCat P k B))
    (h : (⟨A, W, s⟩ : FoamCat P k B) = ⟨A, W, t⟩) :
    (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The two presentations of the shifted term have the same web and shift. -/
theorem composeFlatOffsetTerm_c3 (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (r : ℤ)
    (i : (compose θ f D (.flat (FoamCat.shiftObj X r))).complex.X.ι) :
    (compose θ f D (.flat (FoamCat.shiftObj X r))).complex.X.X i =
      ((FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex).X.X i :=
  congrArg (fun s => (⟨_, _, s⟩ : FoamCat P k B))
    (add_assoc (D.complex.X.X i.1).shift X.shift r).symm

set_option maxHeartbeats 1200000 in
-- The matrix comparison reduces the dependent tensor, regluing and closure objects.
set_option backward.isDefEq.respectTransparency false in
/-- Adding a stored quantum shift on the flat exterior implements the same
shift of the entire composed complex, including its differential. -/
def composeFlatOffsetIso_c3 (θ : Equiv.Perm (C ⊕ E)) (f : B ↪ C ⊕ E)
    (D : Diagram P k C) (X : FoamCat P k E) (r : ℤ) :
    (compose θ f D (.flat (FoamCat.shiftObj X r))).complex ≅
      (FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex := by
  let Xr := FoamCat.shiftObj X r
  let K := (compose θ f D (.flat Xr)).complex
  let L := (FoamCat.shiftCx r).obj (compose θ f D (.flat X)).complex
  have he (i : K.X.ι) : K.X.X i = L.X.X i := composeFlatOffsetTerm_c3 θ f D X r i
  refine Cx.coordinateIso K L (Equiv.refl _) (fun i => eqToIso (he i)) (fun _ => rfl) ?_
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  apply FoamCat.hom_ext
  have hd : (K.d (i, ()) (j, ())).val = (L.d (i, ()) (j, ())).val := by
    dsimp only [K, L, FoamCat.shiftCx, compose, complex, Cx.map, Functor.mapMat_,
      Pairing.tensor, Pairing.matMap, FoamCat.shiftFunctor, FoamCat.shiftMap, FoamCat.reindex,
      FoamCat.reglue]
    simp only [Mat_.add_apply, Pairing.matMap, Mat_.id_apply_self,
      show (Cx.single Xr 0).d () () = 0 from rfl,
      show (Cx.single X 0).d () () = 0 from rfl, Pairing.map_zero_right, add_zero]
    rfl
  exact (comp_eqToHom_val_c3 (K.d (i, ()) (j, ())) (he (j, ()))).trans
    (hd.trans (eqToHom_comp_val_c3 (he (i, ())) (L.d (i, ()) (j, ()))).symm)

end ExoticS4.Gl2.Tangle.Diagram

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set TauCeti Gl2 Gl2.Tangle

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

/-- The assembled global framed diagram with an arbitrary stored exterior
shift.  The decorated crossing sheets are independent of this shift. -/
def globalFramedDiagramWithShift (s : ℤ) : FramedDiagram P k MorseModel.closedBoundary :=
  let e := globalCrossingEquiv hK hdisj P k s
  { diagram := globalDiagram hK hdisj P k s
    decoration :=
      { components := SphericalLinkCircles.count L
        boundaryComponent := Sum.elim Empty.elim Empty.elim
        boundary_shape := fun _ => Or.inl (fun x => nomatch x)
        overComponent := fun i => (overSheet (e i)).1
        underComponent := fun i => (underSheet (e i)).1
        correction := framingCorrection L p } }

/-- Shifting the exterior of the global framed diagram by `q` shifts the whole
complex by `q`. -/
def globalFramedDiagramWithShift_normalization [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (s q : ℤ) :
    (globalFramedDiagramWithShift hK hdisj P k (s + q)).diagram.complex ≅
      (Gl2.Tangle.FoamCat.shiftCx q).obj
        (globalFramedDiagramWithShift hK hdisj P k s).diagram.complex :=
  Gl2.Tangle.Diagram.composeFlatOffsetIso_c3 (physicalGluing hK hdisj)
    Function.Embedding.ofIsEmpty
    (indexedTensor (fun v => (vertexPiece hK v).diagram P k))
    { exteriorObject P k with shift := s } q

open Classical in
/-- Store the outgoing shift on the vacuum or on the original flat exterior.
The normal correction and signed crossing leaves are retained
(F l.1272–1283). -/
def referenceShiftedTarget_c3 (L : FramedLink) (p : LinkPole L) (q : ℤ) :
    FramedDiagram P k MorseModel.closedBoundary :=
  if L = FramedLink.empty then MorseModel.emptyDiagram q else
    let h := (exists_disjoint_vertex_squares L p).choose_spec
    globalFramedDiagramWithShift h.1 h.2 P k (normalFramingShift L p + q)

open Classical in
/-- The spherical movie target uses one outgoing quantum shift of the framed
reference complex (F l.1276–1283). -/
def referenceTargetNormalization_c3 [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (L : FramedLink) (p : LinkPole L) (q : ℤ) :
    (referenceShiftedTarget_c3 P k L p q).diagram.complex ≅
      (Gl2.Tangle.FoamCat.shiftCx q).obj (referenceDiagram P k L p).diagram.complex := by
  by_cases he : L = FramedLink.empty
  · simp only [referenceShiftedTarget_c3, referenceDiagram, he, ite_true]
    exact eqToIso (congrArg
      (fun r => (MorseModel.emptyDiagram (P := P) (k := k) r).diagram.complex)
      (zero_add q).symm)
  · simp only [referenceShiftedTarget_c3, referenceDiagram, he, ite_false]
    let h := (exists_disjoint_vertex_squares L p).choose_spec
    exact globalFramedDiagramWithShift_normalization h.1 h.2 P k
      (normalFramingShift L p) q

end ExoticS4.Movie.SmoothSphericalCrossings

namespace ExoticS4.Movie.RoundedMatching

open CategoryTheory Gl2 Gl2.Tangle

variable {R k : Type} [CommRing R] (P : Pigments R)

def vacuumTargetNormalization_c3 [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (q : ℤ) :
    (MorseModel.emptyDiagram (P := P) (k := k) q).diagram.complex ≅
      (Gl2.Tangle.FoamCat.shiftCx q).obj (MorseModel.emptyDiagram (P := P) (k := k) 0).diagram.complex :=
  eqToIso (congrArg (fun r => (MorseModel.emptyDiagram (P := P) (k := k) r).diagram.complex)
    (zero_add q).symm)

def normalizedFlatTarget_c3 [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (D : FramedDiagram P k MorseModel.closedBoundary)
    {X : FoamCat P k Empty} (h : D.diagram = .flat X) (q : ℤ) :
    Σ D' : FramedDiagram P k MorseModel.closedBoundary,
      D'.diagram.complex ≅ (Gl2.Tangle.FoamCat.shiftCx q).obj D.diagram.complex := by
  obtain ⟨diagram, d⟩ := D
  change diagram = .flat X at h
  subst diagram
  exact ⟨⟨.flat (Gl2.Tangle.FoamCat.shiftObj X q),
    { components := d.components
      boundaryComponent := d.boundaryComponent
      boundary_shape := d.boundary_shape
      overComponent := d.overComponent
      underComponent := d.underComponent
      correction := d.correction }⟩, Iso.refl _⟩

open Classical in
/-- The chosen reference diagram with the outgoing shift `q` stored on the
vacuum, flat matching, or global exterior, as appropriate. -/
def normalizedTarget_c3 [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (ℓ : FramedLink) (q : ℤ) :
    Σ D : FramedDiagram P k MorseModel.closedBoundary,
      D.diagram.complex ≅
        (Gl2.Tangle.FoamCat.shiftCx q).obj (reference (k := k) P ℓ).2.val.diagram.complex := by
  by_cases hv : linkSupport ℓ = ∅
  · have h : (reference (k := k) P ℓ).2.val.diagram =
        (MorseModel.emptyDiagram 0).diagram := by
      rw [reference, dite_eq_left hv]
    exact ⟨MorseModel.emptyDiagram q,
      (vacuumTargetNormalization_c3 P q).trans
        ((Gl2.Tangle.FoamCat.shiftCx q).mapIso (eqToIso (congrArg (·.complex) h.symm)))⟩
  by_cases he : ℓ = equatorialUnknot
  · have h : (reference (k := k) P ℓ).2.val.diagram =
        (flatDiagram P Matching.oneArc Matching.oneArc).diagram := by
      rw [reference, dite_eq_right hv, dite_eq_left he]
    have hd : (flatDiagram (k := k) P Matching.oneArc Matching.oneArc).diagram =
        Gl2DiskTheory.arcRoundedDiagram P Matching.oneArc Matching.oneArc := rfl
    exact (normalizedFlatTarget_c3 P _ (h.trans hd) q)
  by_cases hm : ∃ c : MatchingPair, ℓ = link c
  · have h : (reference (k := k) P ℓ).2.val.diagram =
        (flatDiagram P hm.choose.2.1 hm.choose.2.2).diagram := by
      rw [reference, dite_eq_right hv, dite_eq_right he, dite_eq_left hm]
    have hd : (flatDiagram (k := k) P hm.choose.2.1 hm.choose.2.2).diagram =
        Gl2DiskTheory.arcRoundedDiagram P hm.choose.2.1 hm.choose.2.2 := rfl
    exact (normalizedFlatTarget_c3 P _ (h.trans hd) q)
  let p := Classical.choice (nonempty_linkPole ℓ)
  have h : (reference (k := k) P ℓ).2.val =
      SmoothSphericalCrossings.referenceDiagram P k ℓ p := by
    rw [reference, dite_eq_right hv, dite_eq_right he, dite_eq_right hm]
  exact ⟨SmoothSphericalCrossings.referenceShiftedTarget_c3 P k ℓ p q,
    (SmoothSphericalCrossings.referenceTargetNormalization_c3 P k ℓ p q).trans
      ((Gl2.Tangle.FoamCat.shiftCx q).mapIso
        (eqToIso (congrArg (fun D => D.diagram.complex) h.symm)))⟩

end ExoticS4.Movie.RoundedMatching

namespace ExoticS4.Movie

open Gl2 Gl2.Tangle CategoryTheory

/-- The geometric prefix of `SphericalMovieData`: reference diagrams and their
outgoing shifts, together with the isotopy-invariant exterior degree. -/
structure SphericalMovieDataPrefix {R k : Type} [CommRing R] [CommRing k]
    [Algebra k R] [Invertible (2 : R)] (P : Gl2.Pigments R)
    (B : DiagramBoundary Empty) (realizesLink : SphericalLinkRealization P k B) where
  /-- An admissible pole for the reference projection of each link. -/
  pole : ∀ ℓ : FramedLink, LinkPole ℓ
  /-- The reference diagram of the given spherical link. -/
  diagram : FramedLink → FramedDiagram P k B
  diagram_represents : ∀ ℓ, realizesLink ℓ (pole ℓ) (diagram ℓ)
  /-- The exterior degree `-χ` in the chosen framed normalization. -/
  quantumDegree : ∀ {ℓ ℓ'}, SphericalCobordism ℓ ℓ' → ℤ
  quantumDegree_isotopic : ∀ {ℓ ℓ'} {S S' : SphericalCobordism ℓ ℓ'}, S.Isotopic S' →
    quantumDegree S = quantumDegree S'
  /-- A framed movie stores its target with the outgoing quantum shift already inserted. -/
  shiftedTarget : FramedLink → ℤ → FramedDiagram P k B
  /-- Identify the stored target complex with the indicated shift of the reference complex. -/
  targetNormalization : ∀ ℓ q, (shiftedTarget ℓ q).diagram.complex ≅
    (Gl2.Tangle.FoamCat.shiftCx q).obj (diagram ℓ).diagram.complex

/-- The Euler characteristic of the collared surface gives the exterior quantum
degree. -/
def exteriorQuantumDegree {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') : ℤ := by
  letI := (LeeFilling.finiteSurfaceType_carrier S.filling).finiteCW
  exact -TauCeti.eulerChar S.filling.surface.carrier

/-- Collar-relative isotopy preserves the Euler characteristic of the surface. -/
theorem exteriorQuantumDegree_isotopic {ℓ ℓ' : FramedLink}
    {S T : SphericalCobordism ℓ ℓ'} (h : S.Isotopic T) :
    exteriorQuantumDegree S = exteriorQuantumDegree T := by
  unfold exteriorQuantumDegree
  letI := (LeeFilling.finiteSurfaceType_carrier S.filling).finiteCW
  letI := (LeeFilling.finiteSurfaceType_carrier T.filling).finiteCW
  rw [LeeGraftOrientationAssembly.sphericalCobordism_isotopic_eulerChar h]

/-- Every `SphericalMovieData` restricts to its geometric prefix. -/
def SphericalMovieData.toSphericalMovieDataPrefix
    {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label}
    {B : DiagramBoundary Empty} {realizesLink : SphericalLinkRealization P k B}
    (D : SphericalMovieData T B realizesLink) :
    SphericalMovieDataPrefix P B realizesLink where
  pole := D.pole
  diagram := D.diagram
  diagram_represents := D.diagram_represents
  quantumDegree := D.quantumDegree
  quantumDegree_isotopic := D.quantumDegree_isotopic
  shiftedTarget := D.shiftedTarget
  targetNormalization := D.targetNormalization

/-- The reference diagrams, Euler degree, and normalized targets supply the
full geometric prefix of `SphericalMovieData`. -/
def SphericalMovieDataPrefix.reference {R k : Type} [CommRing R] [CommRing k]
    [Algebra k R] [Invertible (2 : R)] (P : Gl2.Pigments R) :
    SphericalMovieDataPrefix P MorseModel.closedBoundary
      (RoundedMatching.realizesLink (k := k) P) where
  pole ℓ := (RoundedMatching.reference (k := k) P ℓ).1
  diagram ℓ := (RoundedMatching.reference (k := k) P ℓ).2.val
  diagram_represents ℓ := (RoundedMatching.reference (k := k) P ℓ).2.property
  quantumDegree := exteriorQuantumDegree
  quantumDegree_isotopic := fun h => exteriorQuantumDegree_isotopic h
  shiftedTarget ℓ q := (RoundedMatching.normalizedTarget_c3 (k := k) P ℓ q).1
  targetNormalization ℓ q := (RoundedMatching.normalizedTarget_c3 (k := k) P ℓ q).2

end ExoticS4.Movie

namespace ExoticS4

open Gl2 Gl2.Tangle CategoryTheory Movie

/-- The constructible geometric part of `ArcDiskGluingInputs`:

* the closed boundary and spherical realization,
* the geometric prefix of `SphericalMovieData`,
* the rounded positive-arity matching links, their one-arc identification, and
  their flat reference diagrams,
* the vacuum endpoint law.

The presentation-level fields of `SphericalMovieGeometry`, the signed movie
comparisons, and the multi-input split data are not part of this bundle. -/
structure RoundedArcInputs {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Empty planar boundary word used by closed link diagrams. -/
  closedBoundary : DiagramBoundary Empty
  /-- Geometric realization of spherical links. -/
  realizesLink : SphericalLinkRealization P k closedBoundary
  /-- Reference diagrams, exterior degree, and target normalizations. -/
  sphericalPrefix : Movie.SphericalMovieDataPrefix P closedBoundary realizesLink
  /-- Rounded boundary link assigned to each positive-arity pair of matchings. -/
  roundPositive : ∀ {m : ℕ}, Matching (m + 1) → Matching (m + 1) → FramedLink
  /-- The one-arc self-closure is the concrete equatorial unknot. -/
  round_oneArc : roundPositive Matching.oneArc Matching.oneArc = equatorialUnknot
  /-- At positive arity the reference diagram is the flat rounded matching. -/
  round_diagram : ∀ {m : ℕ} (a b : Matching (m + 1)),
    (sphericalPrefix.diagram (roundPositive a b)).diagram =
      Gl2DiskTheory.arcRoundedDiagram P a b
  /-- The reference diagram of the empty link is the foam vacuum. -/
  emptyDiagram : (sphericalPrefix.diagram FramedLink.empty).diagram.complex = Diagram.vacuum

/-- The concrete rounded-arc inputs supplied by the reference diagrams of
`RoundedMatchingReference`. -/
def RoundedArcInputs.reference {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] (P : Pigments R)
    (hT : Transcendental k P.teeVal) : RoundedArcInputs P hT where
  closedBoundary := MorseModel.closedBoundary
  realizesLink := Movie.RoundedMatching.realizesLink (k := k) P
  sphericalPrefix := Movie.SphericalMovieDataPrefix.reference P
  roundPositive := Movie.RoundedMatching.roundPositive
  round_oneArc := by
    rw [Movie.RoundedMatching.roundPositive]
  round_diagram := Movie.RoundedMatching.reference_roundPositive (k := k) P
  emptyDiagram := Movie.RoundedMatching.reference_empty (k := k) P

/-- The constructible rounded-arc fields extracted from a full gluing input. -/
def ArcDiskGluingInputs.toRoundedArcInputs {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
    {hT : Transcendental k P.teeVal} (I : ArcDiskGluingInputs P hT) :
    RoundedArcInputs P hT where
  closedBoundary := I.closedBoundary
  realizesLink := I.realizesLink
  sphericalPrefix := I.spherical.toSphericalMovieData.toSphericalMovieDataPrefix
  roundPositive := I.roundPositive
  round_oneArc := I.round_oneArc
  round_diagram := I.round_diagram
  emptyDiagram := I.presentationLaws.emptyDiagram

/-- A certificate that an `ArcDiskGluingInputs` extends a prescribed
`RoundedArcInputs` bundle. -/
structure RoundedArcInputs.Extension {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
    {hT : Transcendental k P.teeVal} (A : RoundedArcInputs P hT) where
  /-- The full gluing input extending the constructible bundle. -/
  arc : ArcDiskGluingInputs P hT
  /-- The constructible part of the full input is exactly `A`. -/
  toRoundedArcInputs_eq : arc.toRoundedArcInputs = A

/-- Any extension of a `RoundedArcInputs` bundle has exactly the fields
recorded by that bundle. -/
theorem ArcDiskGluingInputs.fields_of_rounded {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
    {hT : Transcendental k P.teeVal} {A : RoundedArcInputs P hT}
    (E : A.Extension) :
    E.arc.closedBoundary = A.closedBoundary ∧
      HEq E.arc.realizesLink A.realizesLink ∧
      HEq E.arc.spherical.toSphericalMovieData.toSphericalMovieDataPrefix
        A.sphericalPrefix ∧
      (∀ {m : ℕ} (a b : Matching (m + 1)), E.arc.roundPositive a b = A.roundPositive a b) ∧
      HEq E.arc.presentationLaws.emptyDiagram A.emptyDiagram := by
  cases E with
  | mk arc h =>
    cases h
    exact ⟨rfl, HEq.rfl, HEq.rfl, fun _ _ => rfl, HEq.rfl⟩

/-- In particular, every extension of the concrete reference bundle has the
closed boundary, realization, rounded links, and vacuum endpoint listed in
the task. -/
theorem ArcDiskGluingInputs.fields_of_reference {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] (P : Pigments R)
    (hT : Transcendental k P.teeVal)
    (E : (RoundedArcInputs.reference P hT).Extension) :
    E.arc.closedBoundary = MorseModel.closedBoundary ∧
      HEq E.arc.realizesLink (Movie.RoundedMatching.realizesLink (k := k) P) ∧
      (∀ {m : ℕ} (a b : Matching (m + 1)),
        E.arc.roundPositive a b = Movie.RoundedMatching.roundPositive a b) ∧
      E.arc.roundPositive Matching.oneArc Matching.oneArc = equatorialUnknot ∧
      (∀ {m : ℕ} (a b : Matching (m + 1)),
        (E.arc.spherical.diagram (E.arc.roundPositive a b)).diagram =
          Gl2DiskTheory.arcRoundedDiagram P a b) ∧
      (E.arc.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum := by
  obtain ⟨hclosed, hreal, hspherical, hround, hempty⟩ :=
    ArcDiskGluingInputs.fields_of_rounded E
  have hdiag : ∀ {m : ℕ} (a b : Matching (m + 1)),
      (E.arc.spherical.diagram (E.arc.roundPositive a b)).diagram =
        Gl2DiskTheory.arcRoundedDiagram P a b := by
    intro m a b
    have h := congrArg (fun X : RoundedArcInputs P hT =>
      (X.sphericalPrefix.diagram (X.roundPositive a b)).diagram) E.toRoundedArcInputs_eq
    exact h.trans ((RoundedArcInputs.reference P hT).round_diagram a b)
  have hempty' : (E.arc.spherical.diagram FramedLink.empty).diagram.complex =
      Diagram.vacuum := by
    have h := congrArg (fun X : RoundedArcInputs P hT =>
      (X.sphericalPrefix.diagram FramedLink.empty).diagram.complex)
      E.toRoundedArcInputs_eq
    exact h.trans ((RoundedArcInputs.reference P hT).emptyDiagram)
  have hone : E.arc.roundPositive Matching.oneArc Matching.oneArc = equatorialUnknot := by
    rw [hround]
    exact (RoundedArcInputs.reference P hT).round_oneArc
  exact ⟨hclosed, hreal, hround, hone, hdiag, hempty'⟩

end ExoticS4

/-!
## Remaining fields

The following fields of `ArcDiskGluingInputs`
(`ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean:624-673`) are **not**
constructed by this file.

* `Label` (line 627) and `templates` (line 629).  There is no concrete
  geometric template family in the repository; `LocalTemplates`
  (`ExoticS4/Lib/Movie/FramedVocabulary.lean:160-166`) is only the interface.

* The presentation part of `spherical` (line 635), i.e. the fields
  `Presentation`, `film`, `represents`, `represents_degree`, `move`, and
  `localMove` of `SphericalMovieData`
  (`ExoticS4/Lib/Movie/SphericalEvaluation.lean:120-130`), together with
  `presents` and `complete` of `SphericalMovieGeometry`
  (`ExoticS4/Lib/Movie/SphericalEvaluation.lean:136-145`).  The only
  existing constructor, `SphericalMovieData.ofSmooth`
  (`ExoticS4/Lib/Movie/SmoothSphericalDescent.lean:93-102`), is conditional
  on `FramedSmoothCompleteness` and a separate translation of smooth movies;
  neither is instantiated.

* `signedMovies` (line 637), whose fields `evaluator`, `localComparison`, and
  `sweepAround` are declared at
  `ExoticS4/Lib/Movie/SphericalEvaluation.lean:213-225`.  The constructor
  `SignedSphericalMovies.ofCarterSaitoCatalog`
  (`ExoticS4/Lib/Gl2/Tangle/Movie/CarterSaitoMovieAssembly.lean:1323-1352`)
  still requires the actual signed event catalogue and its comparisons; no
  such catalogue is supplied.

* The three non-vacuum fields of `presentationLaws` (line 639):
  `radial_presentation` (line 371), `comp_presentation` (line 379), and
  `filling_isotopic_or_twist` (line 398) in
  `ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean`.  The constructor
  `ArcSphericalPresentationLaws.ofIsotopicLift` (lines 419-453) reduces the
  last field to a proof that every filling isotopy lifts to
  `SphericalCobordism.Isotopic`, but that proof and the first two laws are
  still missing.

* `multiSplit` (line 648), whose fields `presMulti`, `exteriorMulti`, and
  `presentsMulti` are declared at
  `ExoticS4/Lib/Gluing/ArcMovieFunctoriality.lean:499-509`.  The geometric
  split-ball library (`MultiInputSplitBall`) supplies raw material only; there
  is no `MultiSplitMovieData` instance for `ofArc`.  The separate
  `GeometricSplitMovieData` interface
  (`ExoticS4/Lib/Gluing/MultiInputKhovanovBridge.lean:1801`) is likewise only
  an interface.

* `isotopy_compat` (lines 652-661) and `graft_compat` (lines 664-673), the
  compatibility of those exterior cobordisms with ball isotopy and grafting.
  No definition in the repository supplies these for `ofArc`.
-/