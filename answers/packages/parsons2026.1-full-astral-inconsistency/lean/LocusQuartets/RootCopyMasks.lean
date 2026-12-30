module

public import LocusQuartets.RootCopyTags

@[expose] public noncomputable section

namespace LocusQuartets.Root

open Kingman

variable {a b i : ℕ}

private theorem mem_spread (k j : ℕ) :
    i ∈ lineages (spread (2^k) j a) ↔ i ∈ lineages j ∧ k ∈ lineages a := by
  simp only [spread,← bit_disjoint,show lineages (2^k) = {k} by simp [lineages],
    Finset.disjoint_singleton_right]
  split
  next h => simp only [h,and_false,lineages_zero,Finset.notMem_empty]
  next h => rw [and_iff_left (not_not.mp h)]

theorem mem_doublesDesc (x y : Bool) :
    i ∈ lineages (doublesDesc x y a) ↔
      (i ∈ lineages a ∧ i ∈ lineages 255) ∨
      (i = 8 ∧ x = true ∧ 1 ∈ lineages a) ∨
      (i = 9 ∧ y = true ∧ 3 ∈ lineages a) := by
  have hu (j : ℕ) : i ∈ lineages (spread 2 j a) ↔ i ∈ lineages j ∧ 1 ∈ lineages a :=
    mem_spread 1 j
  have hv (j : ℕ) : i ∈ lineages (spread 8 j a) ↔ i ∈ lineages j ∧ 3 ∈ lineages a :=
    mem_spread 3 j
  simp only [doublesDesc,lineages_union,Finset.mem_union,lineages_inter,Finset.mem_inter,
    hu,hv]
  cases x <;> cases y <;>
    simp only [ite_true,ite_false,Bool.false_eq_true,show lineages 256 = {8} by decide +kernel,
      show lineages 512 = {9} by decide +kernel,Finset.mem_singleton,lineages_zero,
      Finset.notMem_empty,false_and,true_and,or_false,and_false,false_or,or_assoc]

theorem mem_centralDesc (x : Bool) :
    i ∈ lineages (centralDesc x a) ↔
      (i ∈ lineages a ∧ i ∈ lineages 63) ∨
      ((i = 6 ∨ i = 7 ∧ x = true) ∧ 0 ∈ lineages a) := by
  simp only [centralDesc,lineages_union,Finset.mem_union,lineages_inter,Finset.mem_inter,
    show (1:ℕ) = 2^0 from rfl,mem_spread]
  cases x <;> simp only [ite_true,ite_false,Bool.false_eq_true,
    show lineages 64 = {6} by decide +kernel,show lineages 192 = {6,7} by decide +kernel,
    Finset.mem_insert,Finset.mem_singleton,and_false,and_true,or_false]

theorem doublesDesc_disjoint (x y : Bool) (hd : Disjoint (lineages a) (lineages b)) :
    Disjoint (lineages (doublesDesc x y a)) (lineages (doublesDesc x y b)) := by
  apply Finset.disjoint_left.mpr
  intro i h₁ h₂
  rw [mem_doublesDesc] at h₁ h₂
  rcases h₁ with ⟨ha,h⟩|⟨rfl,_,ha⟩|⟨rfl,_,ha⟩
  · rcases h₂ with ⟨hb,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact Finset.disjoint_left.mp hd ha hb
    · exact (by decide +kernel : 8 ∉ lineages 255) h
    · exact (by decide +kernel : 9 ∉ lineages 255) h
  · simp only [show 8 ∉ lineages 255 by decide +kernel,and_false,false_or,
      show (8:ℕ) ≠ 9 by decide,false_and,or_false,true_and] at h₂
    exact Finset.disjoint_left.mp hd ha h₂.2
  · simp only [show 9 ∉ lineages 255 by decide +kernel,and_false,false_or,
      show (9:ℕ) ≠ 8 by decide,false_and,true_and] at h₂
    exact Finset.disjoint_left.mp hd ha h₂.2

theorem centralDesc_disjoint (x : Bool) (hd : Disjoint (lineages a) (lineages b)) :
    Disjoint (lineages (centralDesc x a)) (lineages (centralDesc x b)) := by
  apply Finset.disjoint_left.mpr
  intro i h₁ h₂
  rw [mem_centralDesc] at h₁ h₂
  have no (hi : i ∈ lineages 63) : ¬(i = 6 ∨ i = 7 ∧ x = true) := by
    rintro (rfl|⟨rfl,_⟩)
    · exact (by decide +kernel : 6 ∉ lineages 63) hi
    · exact (by decide +kernel : 7 ∉ lineages 63) hi
  rcases h₁ with ⟨ha,h⟩|⟨h,ha⟩ <;> rcases h₂ with ⟨hb,h'⟩|⟨h',hb⟩
  · exact Finset.disjoint_left.mp hd ha hb
  · exact no h h'
  · exact no h' h
  · exact Finset.disjoint_left.mp hd ha hb

end LocusQuartets.Root
