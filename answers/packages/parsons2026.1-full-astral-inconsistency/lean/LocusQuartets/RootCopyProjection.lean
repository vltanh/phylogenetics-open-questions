module

public import LocusQuartets.RootCopyMasks

@[expose] public noncomputable section

namespace LocusQuartets.Root

open Kingman

variable {a b : ℕ}

private theorem doubles_side (x y : Bool) :
    doublesParalog (doublesDesc x y a) (doublesDesc x y b) = false ↔
      (1 ∈ lineages a → 0 ∉ lineages b ∧ 6 ∉ lineages b) ∧
      (3 ∈ lineages a → 2 ∉ lineages b ∧ 7 ∉ lineages b) := by
  rw [doubles_clear]
  norm_num only [mem_doublesDesc,show lineages 255 = {0,1,2,3,4,5,6,7} by decide +kernel,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem central_side (x : Bool) :
    centralParalog (centralDesc x a) (centralDesc x b) = false ↔
      (0 ∈ lineages a → 1 ∉ lineages b ∧ 2 ∉ lineages b ∧ 5 ∉ lineages b) := by
  rw [central_clear]
  norm_num only [mem_centralDesc,show lineages 63 = {0,1,2,3,4,5} by decide +kernel,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem doubles_spec_desc (x y : Bool) (hd : Disjoint (lineages a) (lineages b)) :
    spec doublesPhysical (doublesDesc x y a) (doublesDesc x y b) = spec doubles a b := by
  apply Bool.eq_iff_iff.mpr
  rw [spec_doublesPhysical (doublesDesc_disjoint x y hd),doubles_side,doubles_side,
    spec_doubles hd]
  tauto

theorem central_spec_desc (x : Bool) (hd : Disjoint (lineages a) (lineages b)) :
    spec centralPhysical (centralDesc x a) (centralDesc x b) = spec central a b := by
  apply Bool.eq_iff_iff.mpr
  rw [spec_centralPhysical (centralDesc_disjoint x hd),central_side,central_side,spec_central hd]

end LocusQuartets.Root
