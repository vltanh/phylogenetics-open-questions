module

public import NNISPRGap.BlockLaw
public import NNISPRGap.Index

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

private theorem leaf_total (x : Row) (i : Leaf) :
    (∑ B : Finset Row with x ∈ B, leafTerm i B) = 1/7 := by
  have hx : x ∈ deleteBlock i x := by simp [deleteBlock]
  rw [sum_eq_single_of_mem (deleteBlock i x) (mem_filter.mpr ⟨mem_univ _, hx⟩)]
  · exact ite_eq_left ⟨x, rfl⟩
  · intro B hB hne
    apply ite_eq_right
    rintro ⟨y, rfl⟩
    have hxy := (mem_filter.mp (mem_filter.mp hB).2).2
    apply hne
    unfold deleteBlock
    rw [hxy]

private theorem cherry_total (x : Row) (c : Cherry) :
    (∑ B : Finset Row with x ∈ B, cherryTerm c B) = if c ∈ shape x then 1/14 else 0 := by
  calc
    _ = ∑ B : Finset Row with x ∈ B, if B = pairBlock c then (1/14 : ℝ) else 0 := by
      refine sum_congr rfl fun B hB ↦ ?_
      have hne : B.Nonempty := ⟨x, (mem_filter.mp hB).2⟩
      simp [cherryTerm, hne]
    _ = _ := by rw [sum_ite_eq']; simp [pairBlock]

private theorem singleton_total (x : Row) :
    (∑ B : Finset Row with x ∈ B, alone B) = 1/7 := by
  rw [sum_eq_single_of_mem {x} (by simp)]
  · simp [alone]
  · intro B hB hne
    apply ite_eq_right
    intro hcard
    obtain ⟨y, rfl⟩ := card_eq_one.mp hcard
    exact hne (singleton_inj.mpr (mem_singleton.mp (mem_filter.mp hB).2).symm)

theorem cuts_sum (x : Row) :
    (∑ B : Finset Row, if x ∈ B then cuts5 B else 0) = 1 := by
  rw [← sum_filter]
  unfold cuts5
  rw [sum_add_distrib, sum_add_distrib, singleton_total, sum_comm]
  simp only [leaf_total]
  rw [sum_comm]
  simp only [cherry_total, sum_ite_mem_eq, sum_const, nsmul_eq_mul, card_univ,
    (shape_valid x).1]
  norm_num [Leaf]

end NNISPRGap
