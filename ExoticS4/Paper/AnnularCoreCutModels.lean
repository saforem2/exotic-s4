import ExoticS4.Paper.PlanarHom.Prop7_2Assembly

/-!
# `AnnularCoreGeometry` from annular cut models

`Prop72AnnularPackage.toAnnularCoreGeometry` (`PlanarHom/Prop7_2Assembly.lean`) discharges the
Hom-bound, Catalan-rank, and pure-label fields of `AnnularCoreGeometry` from
`CutComplexTensorRealization`s and `PureLabelCutTensorModel`s.  Those are strong geometric
inputs: each bundles a `CutComplexTensorModel` with spine, crossing, and Alexander–Whitney data.

The constructor here needs only the weaker `AnnularCutModel` interface of `AnnularBound.lean`,
together with the Brundan–Stroppel bound and the expected `(0,0)` chain ranks.  This is exactly
what the existing arc/foam trace comparisons produce.  It isolates the remaining geometric
obligation: construct such cut models for a genuine annular category, its surfaces, and its pure
labels, and prove generation and the seam localization.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory

namespace AnnularCutModel

variable {k : Type} [Field k] {X : GComplex k} (M : AnnularCutModel X)

/-- Finite-dimensionality of `X.Hdeg 0 0` is equivalent to that of the `(0,0)` chains of the
annular cut complex. -/
theorem finite_Hdeg_zero_iff :
    Module.Finite k ↥(X.Hdeg 0 0) ↔ Module.Finite k ↥(M.C.deg 0 0) := by
  have hnext : M.C.deg (0 + 1) 0 = ⊥ := M.deg_h (0 + 1) 0 (by omega)
  have hprev : M.C.deg (0 - 1) 0 = ⊥ := M.deg_delta (0 - 1) 0 (by omega)
  have hdeg : Module.Finite k ↥(M.C.Hdeg 0 0) ↔ Module.Finite k ↥(M.C.deg 0 0) :=
    ⟨fun h => Module.Finite.equiv (M.C.zeroDegreeClassEquiv hnext hprev).symm,
     fun h => Module.Finite.equiv (M.C.zeroDegreeClassEquiv hnext hprev)⟩
  exact (M.quasiIso.finite_Hdeg_iff 0 0).trans hdeg

end AnnularCutModel

/-- The data needed to build `AnnularCoreGeometry` from annular cut models rather than full
`CutComplexTensorModel`s (paper X, Claim 4.0, Formula (4.1), Propositions 7.2–7.3). -/
structure AnnularCoreCutModelData (k : Type) [Field k] where
  /-- The annular (solid-torus) dg category. -/
  Ann : DGCat k
  /-- Parallel core generators `x^P`. -/
  core : List Bool → Ann.Obj
  /-- Annular cut models of Hom complexes between parallel cores. -/
  coreModel : ∀ P Q, AnnularCutModel (Ann.Hom (core P) (core Q))
  /-- The Brundan–Stroppel bound on each core cut complex. -/
  coreBS : ∀ P Q, (coreModel P Q).C.BrundanStroppelBound
  /-- Catalan `(0,0)` chain rank for positive core powers. -/
  coreRank : ∀ n : ℕ,
    Module.finrank k
      ↥((coreModel (List.replicate n true) (List.replicate n true)).C.deg 0 0) = catalan n
  /-- Fiber-parallel surface dg categories `S¹ × U` with `b₁(U) = g`. -/
  surface : ℕ → DGCat k
  /-- Fiber-parallel curve generators on `surface g`. -/
  fibre : ∀ g, List Bool → (surface g).Obj
  /-- Annular cut models on `surface g`. -/
  surfaceModel : ∀ g P Q, AnnularCutModel ((surface g).Hom (fibre g P) (fibre g Q))
  /-- The Brundan–Stroppel bound on each surface cut complex. -/
  surfaceBS : ∀ g P Q, (surfaceModel g P Q).C.BrundanStroppelBound
  /-- Unshifted irreducible ("pure") annular labels. -/
  pure : ℕ × ℤ → Ann.Obj
  /-- Annular cut models between pure labels. -/
  pureModel : ∀ a b, AnnularCutModel (Ann.Hom (pure a) (pure b))
  /-- The Brundan–Stroppel bound on each pure-label cut complex. -/
  pureBS : ∀ a b, (pureModel a b).C.BrundanStroppelBound
  /-- Nonvanishing of each pure label's identity class. -/
  pure_id_ne_zero : ∀ a,
    (Ann.Hom (pure a) (pure a)).cls (Ann.id (pure a)) (Ann.id_closed (pure a)) ≠ 0
  /-- Rank `1` on the diagonal in `(0,0)` cut chains. -/
  pure_diag_rank : ∀ a,
    Module.finrank k ↥((pureModel a a).C.deg 0 0) = 1
  /-- Finiteness off the diagonal in `(0,0)` cut chains. -/
  pure_off_finite : ∀ a b, a ≠ b →
    Module.Finite k ↥((pureModel a b).C.deg 0 0)
  /-- Rank `0` off the diagonal in `(0,0)` cut chains. -/
  pure_off_rank : ∀ a b, a ≠ b →
    Module.finrank k ↥((pureModel a b).C.deg 0 0) = 0

namespace AnnularCoreCutModelData

variable {k : Type} [Field k] (G : AnnularCoreCutModelData k)

/-- Proposition 7.2(1) on parallel cores. -/
theorem corePlanarBounds : G.Ann.PlanarBounds G.core :=
  PlanarHom.planarBounds_of_annularCutModels G.coreModel G.coreBS

/-- `AnnularCoreGeometry.hom_h`. -/
theorem hom_h (P Q : List Bool) : (G.Ann.Hom (G.core P) (G.core Q)).CohHLE 0 :=
  G.corePlanarBounds.upper P Q

/-- `AnnularCoreGeometry.hom_delta`. -/
theorem hom_delta (P Q : List Bool) : (G.Ann.Hom (G.core P) (G.core Q)).CohGE 0 :=
  G.corePlanarBounds.lower P Q

/-- `AnnularCoreGeometry.end_rank`. -/
theorem end_rank (n : ℕ) :
    Module.finrank k
      ↥((G.Ann.Hom (G.core (List.replicate n true))
        (G.core (List.replicate n true))).Hdeg 0 0) = catalan n :=
  ((G.coreModel (List.replicate n true) (List.replicate n true)).finrank_Hdeg_zero).trans
    (G.coreRank n)

/-- Proposition 7.2(1) on `surface g`. -/
theorem surfacePlanarBounds (g : ℕ) : (G.surface g).PlanarBounds (G.fibre g) :=
  PlanarHom.planarBounds_of_annularCutModels (G.surfaceModel g) (G.surfaceBS g)

/-- `AnnularCoreGeometry.formula_4_1`. -/
theorem formula_4_1 (g : ℕ) (P Q : List Bool) :
    ((G.surface g).Hom (G.fibre g P) (G.fibre g Q)).CohHLE 0 ∧
      ∀ q : ℤ, q < 0 → ((G.surface g).Hom (G.fibre g P) (G.fibre g Q)).Hdeg 0 q = ⊥ :=
  ⟨(G.surfacePlanarBounds g).upper P Q,
   fun _ hq => (G.surfacePlanarBounds g).eq_bot_of_q_neg P Q hq⟩

/-- Proposition 7.2(1) on pure labels. -/
theorem purePlanarBounds : G.Ann.PlanarBounds G.pure :=
  PlanarHom.planarBounds_of_annularCutModels G.pureModel G.pureBS

/-- Proposition 7.2(2) on pure labels. -/
theorem pureSimpleLabels : G.Ann.SimpleLabels G.pure :=
  PlanarHom.simpleLabels_of_planarBounds_finrank G.purePlanarBounds
    (fun a => (G.pureModel a a).finrank_Hdeg_zero.trans (G.pure_diag_rank a))
    G.pure_id_ne_zero
    (fun a b hab => (G.pureModel a b).finite_Hdeg_zero_iff.mpr (G.pure_off_finite a b hab))
    (fun a b hab => (G.pureModel a b).finrank_Hdeg_zero.trans (G.pure_off_rank a b hab))

/-- `AnnularCoreGeometry.prop_7_3`. -/
theorem prop_7_3 (a b : ℕ × ℤ) :
    (G.Ann.Hom (G.pure a) (G.pure b)).CohGE 0 ∧
      Module.Finite k ↥((G.Ann.Hom (G.pure a) (G.pure b)).Hδ 0) ∧
      Module.finrank k ↥((G.Ann.Hom (G.pure a) (G.pure b)).Hδ 0) =
        if a = b then 1 else 0 :=
  G.pureSimpleLabels.prop_7_3_hom a b

/-- Assemble `AnnularCoreGeometry k` from annular cut models and the remaining geometric fields
(`cores_generate`, `seam`, `seamVac`, `fibrePow`, `lemma_4_1`). -/
def toAnnularCoreGeometry
    (cores_generate : G.Ann.Generates (Set.range G.core))
    (seam : DGCat k) (seamVac : seam.Obj) (fibrePow : ℕ → seam.Obj)
    (lemma_4_1 : ∀ n, (seam.coyoneda (fibrePow (2 * n))).InLocalizing {seamVac}) :
    AnnularCoreGeometry k where
  Ann := G.Ann
  core := G.core
  cores_generate := cores_generate
  hom_h := G.hom_h
  hom_delta := G.hom_delta
  end_rank := G.end_rank
  surface := G.surface
  fibre := G.fibre
  formula_4_1 := G.formula_4_1
  seam := seam
  seamVac := seamVac
  fibrePow := fibrePow
  lemma_4_1 := lemma_4_1
  pure := G.pure
  prop_7_3 := G.prop_7_3

end AnnularCoreCutModelData

end ExoticS4
