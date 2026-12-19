import ExoticS4.Paper.Manifold.FourPlatCrossingGeometricPresentation
import ExoticS4.Paper.Manifold.SatelliteSignedExteriorTransport

/-!
# The meridional annulus in the signed satellite presentation

The relative deformation retraction brings the cap access to the compact
link exterior. Its image in the glued exterior gives an access from the
common torus to the meridional annulus at height zero
(X, lines 857–898 and 947–961).
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat

private theorem exists_compactAccess {x y : FourPlat.Exterior}
    (a : Path (exteriorInComplement x) (exteriorInComplement y)) :
    ∃ b : Path x y, (b.map exteriorInComplement.continuous).Homotopic a := by
  obtain ⟨r, hr, ⟨H⟩⟩ := tubes_isNeighborhood.comp_halve.exterior_deformationRetract
  let b := (a.map r.continuous).cast (hr x).symm (hr y).symm
  refine ⟨b, Nonempty.intro ?_⟩
  apply Path.Homotopy.symm
  refine
    { toFun := fun p ↦ H (p.1, a p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (a.continuous.comp continuous_snd))
      map_zero_left := fun t ↦ H.map_zero_left (a t)
      map_one_left := fun t ↦ H.map_one_left (a t)
      prop' := ?_ }
  intro s t ht
  change H (s, a t) = a t
  apply H.eq_fst
  rcases ht with h | h
  · exact ⟨x, h ▸ a.source.symm⟩
  · exact ⟨y, h ▸ a.target.symm⟩

private theorem conjPath_eq_of_access_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    {a b : Path x y} (h : a.Homotopic b) (m : Path y y) :
    PathGroup.conjPath a (pathClass m) = PathGroup.conjPath b (pathClass m) := by
  rw [PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
  exact pathClass_eq ((h.hcomp (Path.Homotopic.refl m)).hcomp h.symm₂)

private theorem capAccess_homotopic {z : FourPlat.Exterior}
    (γ : Path capTwistBase (exteriorInComplement z))
    {a : Path (boundaryMap 1 (1, 1)) z}
    (ha : (a.map exteriorInComplement.continuous).Homotopic
      (signedCapBasepointPath.symm.trans γ)) :
    (signedCapBasepointPath.trans (a.map exteriorInComplement.continuous)).Homotopic γ := by
  let s := signedCapBasepointPath
  exact (((Path.Homotopic.refl s).hcomp ha).trans
    (Path.Homotopic.trans_assoc s s.symm γ).symm).trans
      (((Path.Homotopic.trans_symm s).hcomp (Path.Homotopic.refl γ)).trans
        (Path.Homotopic.refl_trans γ))

/-- The actual satellite torus cover admits a signed peripheral marking and a path from
its common basepoint to the height-zero annulus meridian. Conjugation along that path
gives the signed surviving meridian in the same amalgamated product
(X, lines 857–898 and 947–961). -/
theorem exists_signedSatelliteAnnulusMeridian (p : ℕ) (hp : Odd p) :
    let S := exteriorTorusCover p hp
    ∃ (M : PeripheralMarkingOf S p (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹)
      (γ : Path S.base (meridionalAnnulus p hp (1, 0))),
      M.groupEquiv (pathGroupEquiv (PathGroup.conjPath γ (compactBarMeridian p hp 0))) =
        signedSatelliteLinkHom p (LinkGroup.mD ^ (-crossingCompactMeridianSign)) := by
  obtain ⟨E, hJ, hL, hD⟩ := exists_capLinkEquiv_peripheralMeridian
  obtain ⟨δ, hδ⟩ := hD (longitudeArc (0 : I))
  obtain ⟨a, ha⟩ := exists_compactAccess (signedCapBasepointPath.symm.trans δ)
  let M := signedCapPeripheralMarking p hp E hJ hL
  refine ⟨M, signedFromLinkAccess p hp a, ?_⟩
  change signedCapGroupEquiv p hp E hJ hL
    (pathGroupEquiv (PathGroup.conjPath (signedFromLinkAccess p hp a)
      (compactBarMeridian p hp 0))) = _
  rw [compactBarMeridian_eq_fromLink, PathGroup.map_pathClass,
    signedCapGroupEquiv_fromLink_conjPath, ← PathGroup.conjPath_trans,
    conjPath_eq_of_access_homotopic (capAccess_homotopic δ ha), hδ]

end ExoticS4.KnotBar.Satellite.MarkedSatellite
