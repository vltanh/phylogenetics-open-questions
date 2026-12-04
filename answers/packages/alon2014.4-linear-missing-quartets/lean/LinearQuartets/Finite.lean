module
public import LinearQuartets.Embeddings
public import LinearQuartets.FiveFull
public import LinearQuartets.FiveHole0
public import LinearQuartets.FiveHole1
public import LinearQuartets.FiveHole2
public import LinearQuartets.FiveHole3
public import LinearQuartets.FiveHole4
public import LinearQuartets.SixHole0
public import LinearQuartets.SixHole1
public import LinearQuartets.SixHole2
public import LinearQuartets.SixHole3
public import LinearQuartets.SixHole4
public import LinearQuartets.SixHole5
public import LinearQuartets.SixHole6
public import LinearQuartets.SixHole7
public import LinearQuartets.SixHole8
public import LinearQuartets.SixHole9
public import LinearQuartets.SixHole10
public import LinearQuartets.SixHole11
public import LinearQuartets.SixHole12
public import LinearQuartets.SixHole13
public import LinearQuartets.SixHole14
public import LinearQuartets.SixClassify

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_rows_unique (r s : Fin 15) (hole : Fin 5)
    (h : ∀ i, i ≠ hole → fiveRows r i = fiveRows s i) : r = s := by
  revert r s hole h
  decide +kernel

theorem five_full_extension (q : Fin 5 → Fin 3)
    (h : LocalFits fiveRows (triples univ) q) : Fits fiveRows univ q := by
  have hd : {0,1,2,3,4} = (univ : Finset (Fin 5)) := by decide
  have he : FiveFullConstraints = triples (univ : Finset (Fin 5)) := congrArg triples hd
  have hh := certificate_sound fiveRows _ FiveFullConstraints q (he.symm ▸ h)
    FiveFullCertificate (fun _ => none) (by simp [contextMatches]) FiveFull_checked
  exact hd ▸ hh

theorem five_hole_extension (hole : Fin 5) (q : Fin 5 → Fin 3)
    (h : LocalFits fiveRows (triples (univ.erase hole)) q) :
    Fits fiveRows (univ.erase hole) q := by
  fin_cases hole
  · have hd : {1,2,3,4} = (univ.erase (0 : Fin 5)) := by decide
    have he : FiveHole0Constraints = triples (univ.erase (0 : Fin 5)) := congrArg triples hd
    have hh := certificate_sound fiveRows _ FiveHole0Constraints q (he.symm ▸ h)
      FiveHole0Certificate (fun _ => none) (by simp [contextMatches]) FiveHole0_checked
    exact hd ▸ hh
  · have hd : {0,2,3,4} = (univ.erase (1 : Fin 5)) := by decide
    have he : FiveHole1Constraints = triples (univ.erase (1 : Fin 5)) := congrArg triples hd
    have hh := certificate_sound fiveRows _ FiveHole1Constraints q (he.symm ▸ h)
      FiveHole1Certificate (fun _ => none) (by simp [contextMatches]) FiveHole1_checked
    exact hd ▸ hh
  · have hd : {0,1,3,4} = (univ.erase (2 : Fin 5)) := by decide
    have he : FiveHole2Constraints = triples (univ.erase (2 : Fin 5)) := congrArg triples hd
    have hh := certificate_sound fiveRows _ FiveHole2Constraints q (he.symm ▸ h)
      FiveHole2Certificate (fun _ => none) (by simp [contextMatches]) FiveHole2_checked
    exact hd ▸ hh
  · have hd : {0,1,2,4} = (univ.erase (3 : Fin 5)) := by decide
    have he : FiveHole3Constraints = triples (univ.erase (3 : Fin 5)) := congrArg triples hd
    have hh := certificate_sound fiveRows _ FiveHole3Constraints q (he.symm ▸ h)
      FiveHole3Certificate (fun _ => none) (by simp [contextMatches]) FiveHole3_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3} = (univ.erase (4 : Fin 5)) := by decide
    have he : FiveHole4Constraints = triples (univ.erase (4 : Fin 5)) := congrArg triples hd
    have hh := certificate_sound fiveRows _ FiveHole4Constraints q (he.symm ▸ h)
      FiveHole4Certificate (fun _ => none) (by simp [contextMatches]) FiveHole4_checked
    exact hd ▸ hh

theorem six_hole_extension (hole : Fin 15) (q : Fin 15 → Fin 3)
    (h : LocalFits sixRows (triples (univ.erase hole)) q) :
    Fits sixRows (univ.erase hole) q := by
  fin_cases hole
  · have hd : {1,2,3,4,5,6,7,8,9,10,11,12,13,14} = (univ.erase (0 : Fin 15)) := by decide
    have he : SixHole0Constraints = triples (univ.erase (0 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole0Constraints q (he.symm ▸ h)
      SixHole0Certificate (fun _ => none) (by simp [contextMatches]) SixHole0_checked
    exact hd ▸ hh
  · have hd : {0,2,3,4,5,6,7,8,9,10,11,12,13,14} = (univ.erase (1 : Fin 15)) := by decide
    have he : SixHole1Constraints = triples (univ.erase (1 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole1Constraints q (he.symm ▸ h)
      SixHole1Certificate (fun _ => none) (by simp [contextMatches]) SixHole1_checked
    exact hd ▸ hh
  · have hd : {0,1,3,4,5,6,7,8,9,10,11,12,13,14} = (univ.erase (2 : Fin 15)) := by decide
    have he : SixHole2Constraints = triples (univ.erase (2 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole2Constraints q (he.symm ▸ h)
      SixHole2Certificate (fun _ => none) (by simp [contextMatches]) SixHole2_checked
    exact hd ▸ hh
  · have hd : {0,1,2,4,5,6,7,8,9,10,11,12,13,14} = (univ.erase (3 : Fin 15)) := by decide
    have he : SixHole3Constraints = triples (univ.erase (3 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole3Constraints q (he.symm ▸ h)
      SixHole3Certificate (fun _ => none) (by simp [contextMatches]) SixHole3_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,5,6,7,8,9,10,11,12,13,14} = (univ.erase (4 : Fin 15)) := by decide
    have he : SixHole4Constraints = triples (univ.erase (4 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole4Constraints q (he.symm ▸ h)
      SixHole4Certificate (fun _ => none) (by simp [contextMatches]) SixHole4_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,6,7,8,9,10,11,12,13,14} = (univ.erase (5 : Fin 15)) := by decide
    have he : SixHole5Constraints = triples (univ.erase (5 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole5Constraints q (he.symm ▸ h)
      SixHole5Certificate (fun _ => none) (by simp [contextMatches]) SixHole5_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,7,8,9,10,11,12,13,14} = (univ.erase (6 : Fin 15)) := by decide
    have he : SixHole6Constraints = triples (univ.erase (6 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole6Constraints q (he.symm ▸ h)
      SixHole6Certificate (fun _ => none) (by simp [contextMatches]) SixHole6_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,8,9,10,11,12,13,14} = (univ.erase (7 : Fin 15)) := by decide
    have he : SixHole7Constraints = triples (univ.erase (7 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole7Constraints q (he.symm ▸ h)
      SixHole7Certificate (fun _ => none) (by simp [contextMatches]) SixHole7_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,9,10,11,12,13,14} = (univ.erase (8 : Fin 15)) := by decide
    have he : SixHole8Constraints = triples (univ.erase (8 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole8Constraints q (he.symm ▸ h)
      SixHole8Certificate (fun _ => none) (by simp [contextMatches]) SixHole8_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,10,11,12,13,14} = (univ.erase (9 : Fin 15)) := by decide
    have he : SixHole9Constraints = triples (univ.erase (9 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole9Constraints q (he.symm ▸ h)
      SixHole9Certificate (fun _ => none) (by simp [contextMatches]) SixHole9_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,9,11,12,13,14} = (univ.erase (10 : Fin 15)) := by decide
    have he : SixHole10Constraints = triples (univ.erase (10 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole10Constraints q (he.symm ▸ h)
      SixHole10Certificate (fun _ => none) (by simp [contextMatches]) SixHole10_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,9,10,12,13,14} = (univ.erase (11 : Fin 15)) := by decide
    have he : SixHole11Constraints = triples (univ.erase (11 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole11Constraints q (he.symm ▸ h)
      SixHole11Certificate (fun _ => none) (by simp [contextMatches]) SixHole11_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,9,10,11,13,14} = (univ.erase (12 : Fin 15)) := by decide
    have he : SixHole12Constraints = triples (univ.erase (12 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole12Constraints q (he.symm ▸ h)
      SixHole12Certificate (fun _ => none) (by simp [contextMatches]) SixHole12_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,9,10,11,12,14} = (univ.erase (13 : Fin 15)) := by decide
    have he : SixHole13Constraints = triples (univ.erase (13 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole13Constraints q (he.symm ▸ h)
      SixHole13Certificate (fun _ => none) (by simp [contextMatches]) SixHole13_checked
    exact hd ▸ hh
  · have hd : {0,1,2,3,4,5,6,7,8,9,10,11,12,13} = (univ.erase (14 : Fin 15)) := by decide
    have he : SixHole14Constraints = triples (univ.erase (14 : Fin 15)) := congrArg triples hd
    have hh := certificate_sound sixRows _ SixHole14Constraints q (he.symm ▸ h)
      SixHole14Certificate (fun _ => none) (by simp [contextMatches]) SixHole14_checked
    exact hd ▸ hh

theorem six_local_classification (q : Fin 15 → Fin 3)
    (h : LocalFits sixRows fiveMasks q) : Fits sixRows univ q := by
  have he : SixClassifyConstraints = fiveMasks := by decide
  have hd : {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14} = (univ : Finset (Fin 15)) := by decide
  have hh := certificate_sound sixRows _ SixClassifyConstraints q (he.symm ▸ h)
    SixClassifyCertificate (fun _ => none) (by simp [contextMatches]) SixClassify_checked
  exact hd ▸ hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counter_all_triples :
    ∀ a ∈ counterDomain, ∀ b ∈ counterDomain, ∀ c ∈ counterDomain,
      ∃ r : Fin 105, sixRows r a = counterValues a ∧
        sixRows r b = counterValues b ∧ sixRows r c = counterValues c := by decide +kernel

theorem sharp_counterexample :
    LocalFits sixRows (triples counterDomain) counterValues ∧
    ¬ Fits sixRows counterDomain counterValues := by
  constructor
  · intro S hS
    have hD := mem_powersetCard.mp hS
    obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hD.2
    obtain ⟨r,ha,hb,hc⟩ := counter_all_triples a (hD.1 (by simp)) b (hD.1 (by simp)) c (hD.1 (by simp))
    refine ⟨r,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · unfold Fits
    decide +kernel

end LinearQuartets
