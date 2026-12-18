# C9 annular core: concrete-construction attempt

Worker `C9Core-2`, branch `feat/c9-annular-core`, against `upstream/main` at `1b03e1ee`
(Lean/Tau Ceti v4.37.0). Scope: determine whether a concrete `AnnularCoreGeometry k`
or `Prop72AnnularPackage` can be assembled from the existing arc/gl2 models, or produce a
precise obstruction with exact signatures.

## Result

No genuine construction exists in the current tree.  The repository has already reduced the
obstruction to the same statement: `blueprint/spikes/C9-annular-placement.md` (construction audit
on main after #2030) and `blueprint/spikes/C9-core-category-coherence.md`.  This attempt
confirmed those conclusions directly against the current signatures, and adds one compiled
piece of infrastructure that lowers the required input from `CutComplexTensorRealization` /
`PureLabelCutTensorModel` to `AnnularCutModel`:

* `ExoticS4/Paper/AnnularCoreCutModels.lean` defines `AnnularCoreCutModelData k`, bundling an
  `AnnularCutModel` plus Brundan–Stroppel bound and the expected `(0,0)` chain ranks for cores,
  surfaces, and pure labels, and proves
  `AnnularCoreCutModelData.toAnnularCoreGeometry` from the remaining geometric fields
  (`cores_generate`, `seam`, `seamVac`, `fibrePow`, `lemma_4_1`).  This is the exact analogue of
  `Prop72AnnularPackage.toAnnularCoreGeometry` but with the weaker cut-model interface that the
  existing arc/foam trace comparisons actually produce.
* No `sorry`, `axiom`, or `native_decide` was added.

## Why `Gl2DiskTheory.arc` cannot fill `Prop72AnnularPackage`

`Gl2DiskTheory.arc` (`ExoticS4/Lib/Gl2/Tangle/Movie/VacuumComparison.lean:174`) is a
`Gl2DiskTheory k`, i.e. a *disk* theory `disk : ℕ → DGCat k`, not an annular category with
`core : List Bool → Ann.Obj`.  Its objects are `Matching m`, indexed by the number of feet, so it
cannot supply `Ann`/`core` for `AnnularCoreGeometry` without an additional annular gluing
construction.  The file itself notes this distinction in `OrientedCore.lean:13-18`:
`SeamedWeb.cutDGCat` is "a disk dg category, not the category-valued annular trace".

The two existing unconditional annular cut-model constructors are:

```
ExoticS4/Paper/AnnularCocenterTraceWiring.lean:1604
def SignedPowerExcision.arcAnnularCutModel
    {B : AnnularCoreGeometry k} {op : SignedCutOperations (Gl2DiskTheory.arc pig hT)}
    {cut : Annular.GeometricLabelCut B.core B.pure irrep}
    (E : SignedPowerExcision op cut)
    {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    AnnularCutModel (B.Ann.Hom (B.core P) (B.core Q))
```

(requires `E : SignedPowerExcision op cut`, which itself contains `B : AnnularCoreGeometry k`), and

```
ExoticS4/Paper/AnnularCocenterTraceWiring.lean:1769
def AnnularComparison.arcAnnularCutModel
    {A : AnnularTheory k} (C : AnnularComparison (Gl2DiskTheory.arc pig hT) A)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    AnnularCutModel (A.Ann.Hom (A.core P) (A.core Q))
```

(requires a full `A : AnnularTheory k`).  Both are conditional on precisely the annular geometry
being constructed; neither produces it.  They yield only `AnnularCutModel`, not
`CutComplexTensorRealization` or `PureLabelCutTensorModel`, and they do not supply `surface`,
`pure`, `cores_generate`, or the seam data.

The only `CutComplexTensorRealization` constructors in the tree are forgetful maps from
`StrictMatchingRealization`, `StrictFoamRealization`, `ExternalMatchingRealization`,
`ExternalFoamRealization`, `PureLabelCutTensorModel`, and transport along quasi-isomorphisms
(`ExoticS4/Paper/PlanarHom/Prop7_2Assembly.lean:442,540,645,757,837,853,866,922`).  Each of
those requires a `CutComplexModel` with spine, crossing, and Alexander–Whitney data.  A grep of
all `CutComplexTensorRealization`, `StrictMatchingRealization`, `StrictFoamRealization`,
`ExternalMatchingRealization`, `ExternalFoamRealization`, `PureLabelPaddingModel`, and
`PureLabelCutTensorModel` references finds no concrete instance outside the abstract assembly
files.  `CutComplexModel` itself has no concrete instance anywhere; the only closed-model
regression is the negative result `ExoticS4/Spikes/U14Vacuum.lean:129`,
`IsEmpty (CutComplexModel k emptySpine (zeroComplex k) (zeroComplex k))`.

## Exact signatures of the required inputs

`AnnularCoreGeometry` (`ExoticS4/Paper/Annular.lean:38-85`):

```
structure AnnularCoreGeometry (k : Type) [Field k] where
  Ann : DGCat k
  core : List Bool → Ann.Obj
  cores_generate : Ann.Generates (Set.range core)
  hom_h : ∀ P Q, (Ann.Hom (core P) (core Q)).CohHLE 0
  hom_delta : ∀ P Q, (Ann.Hom (core P) (core Q)).CohGE 0
  end_rank : ∀ n, Module.finrank k
    ↥((Ann.Hom (core (List.replicate n true)) (core (List.replicate n true))).Hdeg 0 0) = catalan n
  surface : ℕ → DGCat k
  fibre : ∀ g, List Bool → (surface g).Obj
  formula_4_1 : ∀ g P Q, ((surface g).Hom (fibre g P) (fibre g Q)).CohHLE 0 ∧
    ∀ q : ℤ, q < 0 → ((surface g).Hom (fibre g P) (fibre g Q)).Hdeg 0 q = ⊥
  seam : DGCat k
  seamVac : seam.Obj
  fibrePow : ℕ → seam.Obj
  lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}
  pure : ℕ × ℤ → Ann.Obj
  prop_7_3 : ∀ a b, (Ann.Hom (pure a) (pure b)).CohGE 0 ∧
    Module.Finite k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) ∧
    Module.finrank k ↥((Ann.Hom (pure a) (pure b)).Hδ 0) = if a = b then 1 else 0
```

`Prop72AnnularPackage` (`ExoticS4/Paper/PlanarHom/Prop7_2Assembly.lean:1490-1524`) additionally
requires, for every `P Q : List Bool`, `g : ℕ`, and `a b : ℕ × ℤ`:

```
coreModel : ∀ P Q, CutComplexTensorRealization (Ann.Hom (core P) (core Q))
posEndRank : ∀ n, Module.finrank k
  ↥((trackTensor k (coreModel (List.replicate n true) (List.replicate n true)).tracks).Hdeg 0 0)
    = catalan n
surfaceModel : ∀ g P Q, CutComplexTensorRealization ((surface g).Hom (fibre g P) (fibre g Q))
pureModel : ∀ a b, PureLabelCutTensorModel (Ann.Hom (pure a) (pure b))
pure_id_ne_zero : ∀ a, (Ann.Hom (pure a) (pure a)).cls (Ann.id (pure a))
  (Ann.id_closed (pure a)) ≠ 0
pure_diag_rank : ∀ a, Module.finrank k ↥((trackTensor k (pureModel a a).tracks).Hdeg 0 0) = 1
pure_off_finite : ∀ a b, a ≠ b →
  Module.Finite k ↥((trackTensor k (pureModel a b).tracks).Hdeg 0 0)
pure_off_rank : ∀ a b, a ≠ b →
  Module.finrank k ↥((trackTensor k (pureModel a b).tracks).Hdeg 0 0) = 0
```

and `toAnnularCoreGeometry` (line 1623) additionally takes the non-Hom fields
`cores_generate`, `seam`, `seamVac`, `fibrePow`, and `lemma_4_1`.

`CutComplexTensorRealization` (`Prop7_2Assembly.lean:232-248`) and
`CutComplexTensorModel` (`TensorModel.lean:49-77`) require:

```
structure CutComplexTensorRealization (X : GComplex k) where
  E : Type
  [Fintype E] [DecidableEq E]
  S : Spine E
  C A : GComplex k
  tracks : List (GComplex k)
  model : CutComplexTensorModel k S C A tracks
  quasiIso : X.QuasiIsomorphic C

structure CutComplexTensorModel (k) {E} [Fintype E] [DecidableEq E]
    (S : Spine E) (C A : GComplex k) (tracks : List (GComplex k))
    extends CutComplexModel k S C A where
  τ : ∀ e, Fin (S.k e) → ℕ
  nonInterleaving : ∀ e, NonInterleaving (τ e)
  respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ
  crossSign : S.Word → E → ℕ → kˣ
  cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k)
  cross_d : ∀ z, (∀ w ∈ z.support, w.Preserves τ) →
    cross (C.d (zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z
  trackZero : (S.Word →₀ k) →ₗ[k] A.V
  incl_trackZero : ∀ z, (∀ w ∈ z.support, w.Preserves τ) →
    incl.f (trackZero z) = zero z
  aw : GComplex.Hom A (trackTensor k tracks)
  aw_quasiIso : aw.QuasiIso
  aw_unsorted : ∀ w, w.Preserves τ → ¬ w.Sorted τ →
    aw.f (trackZero (Finsupp.single w 1)) = 0
  aw_indep : ∀ c, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
    aw.f (trackZero c) = 0 → c = 0
  bs : (trackTensor k tracks).BrundanStroppelBound
```

`PureLabelCutTensorModel` (`Prop7_2Assembly.lean:887-901`) additionally requires
`padding : PureLabelPaddingModel X` (`PureLabelPadding.lean:1830-1851`), whose fields are an
intermediate complex `P`, a subcomplex `S ≤ P`, a relative finite filtration with
`UnitIncidenceSimplexLayer` associated graded layers, two quasi-isomorphisms, and the power-level
support bounds.  The only constructor is `PureLabelCutTensorModel.ofTriangular`
(`Prop7_2Assembly.lean:909`), requiring a `TriangularPaddingSystem` and a `CutComplexTensorModel`.
No concrete `PureLabelPaddingModel`, `TriangularPaddingSystem`, or `PureLabelCutTensorModel` exists
anywhere in the tree.

## What would be needed for a genuine construction

1. **An annular dg category.**  A `DGCat k` with a `List Bool`-indexed core family.  The natural
   candidate is a self-gluing/trace category built from a `Strict.DGBicat k` via
   `Strict.DGBicat.trace` (`ExoticS4/Lib/Strict/TraceCategory.lean:624`):
   `trace (M : A.BimoduleFamily) : DGCat k` has objects `Σ p : A.Conf, (M.Cat p p).Obj`.
   However, there is no concrete `Strict.DGBicat` built from the disk/foam model: the only
   `DGBicat` constructors are `StrictMonoidalDGCat.toDGBicat`, `pantsSeam`, `fourHoledSeam`, and
   `pageBands` (`AnnularFaceGluing.lean:26,31`, `MarkedCollar.lean:78`), all of which take
   `StrictMonoidalDGCat k` inputs.  There is no concrete `StrictMonoidalDGCat k` anywhere in the
   tree, and `blueprint/spikes/C9-core-category-coherence.md` records why the planar foam
   stacking does not supply one: `PlanarStack.objAssocIso` is a natural isomorphism rather than
   an equality, and `PlanarStack.seamUnit` adds `B ⊕ B` arc labels, so no raw band object can
   satisfy the strict right-unit equation (the cardinality obstruction `obj_ne_left`).  The
   signed band enhancement/strictification is the missing geometric construction.

2. **Core generation and cut models on that category.**  Once `Ann` and `core` exist, one must
   construct `coreModel : ∀ P Q, AnnularCutModel (Ann.Hom (core P) (core Q))`, the
   Brundan–Stroppel bounds, and the Catalan `(0,0)` chain ranks.  The existing
   `SignedPowerExcision.arcAnnularCutModel` shows exactly what would be needed: a
   `SignedPowerExcision op cut` whose `glue` compares the disk trace to the annular Hom, and
   whose `cut : GeometricLabelCut B.core B.pure irrep` itself requires the normalized power
   category, `WeightZeroAction`, the enlarged label category, and the geometric gluing functor.
   `GeometricLabelCut` (`ExoticS4/Lib/Annular/GeometricCut.lean:30-52`) is a separate substantial
   package with no concrete instance.

3. **Pure labels.**  Either genuine `PureLabelCutTensorModel`s (currently no instances at all,
   and `PureLabelCutTensorModel` is stronger than the `AnnularCutModel` produced by the existing
   arc comparisons) or `AnnularCoreCutModelData` with pure-label `AnnularCutModel`s, BS bounds,
   nonzero identities, and diagonal/off-diagonal ranks.  The latter is the route enabled by
   `AnnularCoreCutModels.lean`.

4. **Surfaces and seam.**  `surface : ℕ → DGCat k`, `fibre`, surface cut models, and the
   localized product seam with `lemma_4_1`.  There is no `InLocalizing` construction anywhere in
   the tree (the only occurrence of `InLocalizing` outside the interface is the field itself in
   `Annular.lean:74`), so even the seam localization has no prototype.

The blueprint audits `C9-annular-placement.md` and `C9-core-category-coherence.md` give the same
conclusion in more detail and identify the underlying paper inputs (X 1742–1961, 3934–4201;
F 243–266, 532–576).  No new paper discrepancy was found in this attempt.

## Files

* Added: `ExoticS4/Paper/AnnularCoreCutModels.lean` (compiled).
* Added: this report.
