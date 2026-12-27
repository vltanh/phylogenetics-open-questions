module

public import CoverTransfer.Lineages

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem directLeaf {S : Type} (a b d : S) :
    price (.tip d) a b = among a b d := by
  rw [twoStatePrice _ _ _ (by simp [observed]),observed]
  by_cases h : d ∈ ({a,b} : Finset S)
  · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr h)]
    simp only [mem_insert,mem_singleton] at h
    simp [among,h]
  have miss : ({d} : Finset S) \ {a,b} = {d} := by
    ext i
    rw [mem_sdiff,mem_singleton]
    constructor
    · exact And.left
    rintro rfl
    exact ⟨rfl,h⟩
  simp only [mem_insert,mem_singleton] at h
  simp [miss,among,h]

private theorem routeLow {S : Type} (a b d r : S) (p : Bool) :
    among a b d ≤ edit (if p then b else a) r + edit r d := by
  unfold among
  split
  · exact Nat.zero_le _
  rename_i h
  by_contra! e
  have u : (if p then b else a) = r := by
    by_contra ne
    rw [edit,ite_eq_right ne] at e
    omega
  have v : r = d := by
    by_contra ne
    have t : edit r d = 1 := by simp [edit,ne]
    rw [t] at e
    omega
  apply h
  cases p
  · exact Or.inl (u.trans v).symm
  exact Or.inr (u.trans v).symm

theorem parentalSwitch {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x : V → S)
    (d : J → S) (terminal : ∀ j, G.tree j = .tip (d j)) :
    IsLeast {s | ∃ pick r, simpleScore G x pick r d = s} (parental G x) := by
  have base (j : J) :
      price (G.tree j) (x (G.first j)) (x (G.second j)) =
        among (x (G.first j)) (x (G.second j)) (d j) := by
    rw [terminal,directLeaf]
  simp only [parental,base]
  constructor
  · refine ⟨fun j => decide (d j ≠ x (G.first j)),d,?_⟩
    unfold simpleScore
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro j _
    by_cases h : d j = x (G.first j)
    · simp [edit,among,h]
    simp [edit,among,h,eq_comm]
  rintro _ ⟨pick,r,rfl⟩
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  rw [apply_ite x]
  exact routeLow _ _ _ _ _

end
end CoverTransfer
