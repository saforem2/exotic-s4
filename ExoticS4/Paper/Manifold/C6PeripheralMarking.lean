import ExoticS4.Paper.Manifold.SatelliteSignedAnnulusMeridian
import ExoticS4.Paper.Manifold.SatelliteBarMeridianBasing

/-
# The calibrated peripheral marking of the satellite

The cap-based signed presentation identifies the compact-bar meridian at height zero
with `m_D ^ (-crossingCompactMeridianSign)`. If the compact meridian sign is negative,
the peripheral involution gives a positive marking whose meridian image is the conjugate
`c v c⁻¹`; prepending the corresponding loop calibrates it to `satelliteMeridian p`.
Vertical transport along the attaching annulus gives every height `t`
(X, lines 857–898 and 947–961).
-/

open TauCeti Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open FourPlat
open private exists_compactAccess capAccess_homotopic conjPath_eq_of_access_homotopic
  from ExoticS4.Paper.Manifold.SatelliteSignedAnnulusMeridian

noncomputable section

/-- The straight path from `0` to `t` in the unit interval. -/
def unitIntervalPath (s t : I) : Path s t where
  toFun r := ⟨(1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) * (t : ℝ),
    ⟨by nlinarith [r.property.1, r.property.2, s.property.1, t.property.1],
     by nlinarith [r.property.1, r.property.2, s.property.2, t.property.2]⟩⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable (p : ℕ) (hp : Odd p)

/-- Vertical transport along the attaching annulus carries the height-zero
meridian to the meridian at height `t`. -/
private theorem positiveAnnulusLoop_transport (t : I) :
    ((positiveAnnulusLoop 0).trans ((Path.refl (1 : Circle)).prod
      (unitIntervalPath 0 t))).Homotopic
    (((Path.refl (1 : Circle)).prod (unitIntervalPath 0 t)).trans
      (positiveAnnulusLoop t)) := by
  have h1 : ((positiveAnnulusLoop 0).trans ((Path.refl (1 : Circle)).prod
      (unitIntervalPath 0 t))) =
      (Circle.expLoop.trans (Path.refl 1)).prod
        ((Path.refl (0 : I)).trans (unitIntervalPath 0 t)) :=
    Path.trans_prod_eq_prod_trans _ _ _ _
  have h2 : (((Path.refl (1 : Circle)).prod (unitIntervalPath 0 t)).trans
      (positiveAnnulusLoop t)) =
      ((Path.refl (1 : Circle)).trans Circle.expLoop).prod
        ((unitIntervalPath 0 t).trans (Path.refl t)) :=
    Path.trans_prod_eq_prod_trans _ _ _ _
  rw [h1, h2]
  exact ⟨Path.Homotopic.prodHomotopy
    ((Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _).symm)
    ((Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _).symm)⟩

/-- The annular meridian at height zero transported along the vertical path to
height `t` is the annular meridian at height `t`. -/
theorem conjPath_annulusHeight_meridian (t : I) :
    PathGroup.conjPath (((Path.refl (1 : Circle)).prod
      (unitIntervalPath 0 t)).map (meridionalAnnulus p hp).continuous)
      (compactBarMeridian p hp t) = compactBarMeridian p hp 0 := by
  have h := Path.Homotopic.map (positiveAnnulusLoop_transport t) (meridionalAnnulus p hp)
  rw [Path.map_trans, Path.map_trans] at h
  have hmap (s : I) : (positiveAnnulusLoop s).map (meridionalAnnulus p hp).continuous =
      satelliteAnnulusMeridian p hp s := rfl
  rw [hmap, hmap] at h
  exact conjPath_eq_of_homotopic h

/-- At height zero, the positive cap marking reads the compact-bar meridian as the
peripheral inverse of `m_D`, namely `c v c⁻¹`, along the cap-induced access. -/
theorem positiveCap_annulusMeridian (hs : crossingCompactMeridianSign = -1)
    (E : PathGroup LinkComplement capTwistBase ≃* LinkGroup)
    (hJ : E capCrossingMeridian = LinkGroup.mJ⁻¹)
    (hL : E (PathGroup.conjPath twistToCrossingParallel
      (pathClass crossingDiskParallel)) = LinkGroup.lJ)
    (δ : Path capTwistBase (exteriorInComplement (knotMeridianBase (longitudeArc 0))))
    (hδ : E (PathGroup.conjPath δ
      (pathClass ((knotBoundaryMeridian (longitudeArc 0)).map
        exteriorInComplement.continuous))) =
      LinkGroup.mD ^ (-crossingCompactMeridianSign))
    (a : Path (boundaryMap 1 (1, 1)) (knotMeridianBase (longitudeArc 0)))
    (ha : (a.map exteriorInComplement.continuous).Homotopic
      (signedCapBasepointPath.symm.trans δ)) :
    exteriorPathEquiv p hp 0 (positiveCapPeripheralMarking p hp E hJ hL hs)
      (signedFromLinkAccess p hp a) (compactBarMeridian p hp 0) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.v * LinkGroup.c⁻¹) := by
  have hM : (positiveCapPeripheralMarking p hp E hJ hL hs).groupEquiv =
      (signedCapToPositive p hp E hJ hL hs).toMonoidHom.comp
        (signedCapGroupEquiv p hp E hJ hL).toMonoidHom := by
    ext g
    exact (signedCapToPositive_groupEquiv p hp E hJ hL hs g).symm
  change (positiveCapPeripheralMarking p hp E hJ hL hs).groupEquiv
    (pathGroupEquiv (PathGroup.conjPath (signedFromLinkAccess p hp a)
      (compactBarMeridian p hp 0))) = _
  have hM' := signedCapToPositive_groupEquiv p hp E hJ hL hs
    (pathGroupEquiv (PathGroup.conjPath (signedFromLinkAccess p hp a)
      (compactBarMeridian p hp 0)))
  rw [← hM', compactBarMeridian_eq_fromLink, PathGroup.map_pathClass]
  rw [signedCapGroupEquiv_fromLink_conjPath, ← PathGroup.conjPath_trans,
    conjPath_eq_of_access_homotopic (capAccess_homotopic δ ha), hδ]
  change signedCapToPositive p hp E hJ hL hs
    (link (LinkGroup.mJ ^ crossingCompactMeridianSign) LinkGroup.lJ⁻¹
      (companionMeridian p) (companionLongitude p)
      (LinkGroup.mD ^ (-crossingCompactMeridianSign))) = _
  have hpos := signedCapToPositive_link p hp E hJ hL hs (LinkGroup.mD)
  simp only [hs, neg_neg, zpow_one] at hpos ⊢
  simpa only [LinkGroup.mD, LinkGroup.peripheralInversion_u] using hpos

/-- A calibrated peripheral marking of the satellite exterior at height `t`,
conditional on the compact crossing meridian having negative sign
(X, lines 857–898 and 947–961). -/
def satellitePeripheralMarking (hs : crossingCompactMeridianSign = -1) (t : I) :
    SatellitePeripheralMarking p hp t := by
  let E : PathGroup LinkComplement capTwistBase ≃* LinkGroup :=
    Classical.choose exists_capLinkEquiv_peripheralMeridian
  have hspec := Classical.choose_spec exists_capLinkEquiv_peripheralMeridian
  obtain ⟨hJ, hL, hD⟩ := hspec
  let δ : Path capTwistBase (exteriorInComplement (knotMeridianBase (longitudeArc (0 : I)))) :=
    Classical.choose (hD (longitudeArc (0 : I)))
  have hδ := Classical.choose_spec (hD (longitudeArc (0 : I)))
  let a : Path (boundaryMap 1 (1, 1)) (knotMeridianBase (longitudeArc (0 : I))) :=
    Classical.choose (exists_compactAccess (signedCapBasepointPath.symm.trans δ))
  have ha := Classical.choose_spec (exists_compactAccess (signedCapBasepointPath.symm.trans δ))
  let M := positiveCapPeripheralMarking p hp E hJ hL hs
  have hword : exteriorPathEquiv p hp 0 M (signedFromLinkAccess p hp a)
      (compactBarMeridian p hp 0) =
      satelliteLinkHom p (LinkGroup.c * LinkGroup.v * LinkGroup.c⁻¹) :=
    positiveCap_annulusMeridian p hp hs E hJ hL δ hδ a ha
  let τ : Path (MarkedSatellite.exteriorTorusCover p hp).base
      (MarkedSatellite.exteriorTorusCover p hp).base :=
    Classical.choose (exists_meridianBasing_of_peripheralInversion_u M
      (signedFromLinkAccess p hp a) hword)
  have hτ := Classical.choose_spec (exists_meridianBasing_of_peripheralInversion_u M
    (signedFromLinkAccess p hp a) hword)
  obtain ⟨_, hmer⟩ := hτ
  let α : Path (fromLink p hp (knotMeridianBase (longitudeArc 0)))
      (fromLink p hp (knotMeridianBase (longitudeArc t))) :=
    ((Path.refl (1 : Circle)).prod (unitIntervalPath 0 t)).map
      (meridionalAnnulus p hp).continuous
  have hα : PathGroup.conjPath α (compactBarMeridian p hp t) =
      compactBarMeridian p hp 0 := by
    change PathGroup.conjPath α
      (pathClass (satelliteAnnulusMeridian p hp t)) = _
    exact conjPath_annulusHeight_meridian p hp t
  refine ⟨M, (τ.trans (signedFromLinkAccess p hp a)).trans α, ?_⟩
  change M.groupEquiv (pathGroupEquiv (PathGroup.conjPath
    ((τ.trans (signedFromLinkAccess p hp a)).trans α) (compactBarMeridian p hp t))) = _
  have hc : PathGroup.conjPath ((τ.trans (signedFromLinkAccess p hp a)).trans α)
      (compactBarMeridian p hp t) =
      PathGroup.conjPath (τ.trans (signedFromLinkAccess p hp a))
        (PathGroup.conjPath α (compactBarMeridian p hp t)) :=
    PathGroup.conjPath_trans _ _ _
  rw [hc, hα]
  exact hmer

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite