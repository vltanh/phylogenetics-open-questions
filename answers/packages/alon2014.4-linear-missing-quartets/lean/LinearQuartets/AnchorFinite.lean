module
public import LinearQuartets.SmallModels
public import LinearQuartets.AnchorForcing
public import LinearQuartets.SixAnchor0
public import LinearQuartets.SixAnchor1
public import LinearQuartets.SixAnchor2
public import LinearQuartets.SixAnchor3
public import LinearQuartets.SixAnchor4
public import LinearQuartets.SixAnchor5

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

theorem six_anchor_extension (a : Fin 6) (q : Fin 15 → Fin 3)
    (h : LocalFits sixRows (triples (anchorDomain a)) q) :
    Fits sixRows (anchorDomain a) q := by
  fin_cases a
  · have hd : {0,1,2,3,4,5,6,7,8,9} = anchorDomain 0 := by decide
    have he : SixAnchor0Constraints = triples (anchorDomain 0) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor0Constraints q (he.symm ▸ h)
      SixAnchor0Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor0_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,10,11,12,13} = anchorDomain 1 := by decide
    have he : SixAnchor1Constraints = triples (anchorDomain 1) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor1Constraints q (he.symm ▸ h)
      SixAnchor1Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor1_checked
    exact hd ▸ hh
  · have hd : {0,1,2,6,7,8,10,11,12,14} = anchorDomain 2 := by decide
    have he : SixAnchor2Constraints = triples (anchorDomain 2) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor2Constraints q (he.symm ▸ h)
      SixAnchor2Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor2_checked
    exact hd ▸ hh
  · have hd : {0,3,4,6,7,9,10,11,13,14} = anchorDomain 3 := by decide
    have he : SixAnchor3Constraints = triples (anchorDomain 3) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor3Constraints q (he.symm ▸ h)
      SixAnchor3Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor3_checked
    exact hd ▸ hh
  · have hd : {1,3,5,6,8,9,10,12,13,14} = anchorDomain 4 := by decide
    have he : SixAnchor4Constraints = triples (anchorDomain 4) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor4Constraints q (he.symm ▸ h)
      SixAnchor4Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor4_checked
    exact hd ▸ hh
  · have hd : {2,4,5,7,8,9,11,12,13,14} = anchorDomain 5 := by decide
    have he : SixAnchor5Constraints = triples (anchorDomain 5) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixAnchor5Constraints q (he.symm ▸ h)
      SixAnchor5Certificate (fun _ => none) (by simp [contextMatches]) SixAnchor5_checked
    exact hd ▸ hh

end LinearQuartets
