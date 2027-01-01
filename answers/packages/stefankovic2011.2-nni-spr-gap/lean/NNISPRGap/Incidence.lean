module

public import NNISPRGap.BlockLaw
public import NNISPRGap.Sizes
public import NNISPRGap.Index

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

private theorem leaf_nonneg (B : Finset Row) (i : Leaf) : 0 ≤ leafTerm i B :=
  ite_nonneg (by norm_num) le_rfl

private theorem cherry_nonneg (B : Finset Row) (c : Cherry) : 0 ≤ cherryTerm c B :=
  ite_nonneg (by norm_num) le_rfl

private theorem alone_nonneg (B : Finset Row) : 0 ≤ alone B :=
  ite_nonneg (by norm_num) le_rfl

private theorem delete_weight (i : Leaf) (x : Row) : 1/7 ≤ cuts5 (deleteBlock i x) := by
  let B := deleteBlock i x
  have ht : leafTerm i B = 1/7 := by
    rw [leafTerm, ite_eq_left (show ∃ y, B = deleteBlock i y from ⟨x, rfl⟩)]
  rw [← ht]
  refine (single_le_sum (fun j _ => leaf_nonneg B j) (mem_univ i)).trans ?_
  exact (le_add_of_nonneg_right (sum_nonneg fun c _ => cherry_nonneg B c)).trans
    (le_add_of_nonneg_right (alone_nonneg B))

theorem cuts_nonneg (B : Finset Row) : 0 ≤ cuts5 B := by
  exact add_nonneg (add_nonneg (sum_nonneg fun i _ => leaf_nonneg B i)
    (sum_nonneg fun c _ => cherry_nonneg B c)) (alone_nonneg B)

theorem cuts_positive {B : Finset Row} (h : 0 < cuts5 B) :
    1/14 ≤ cuts5 B ∧ B.card ≤ 5 := by
  by_cases hl : ∃ i y, B = deleteBlock i y
  · obtain ⟨i, y, rfl⟩ := hl
    exact ⟨(by norm_num : (1:ℝ)/14 ≤ 1/7).trans (delete_weight i y), (delete_size i y).le⟩
  by_cases hc : ∃ c, B.Nonempty ∧ B = pairBlock c
  · obtain ⟨c, hne, rfl⟩ := hc
    have ht : cherryTerm c (pairBlock c) = 1/14 := by simp [cherryTerm, hne]
    rw [← ht]
    refine ⟨?_, (pair_size c hne).le.trans (by decide)⟩
    refine (single_le_sum (fun j _ => cherry_nonneg (pairBlock c) j) (mem_univ c)).trans ?_
    exact (le_add_of_nonneg_left (sum_nonneg fun i _ => leaf_nonneg (pairBlock c) i)).trans
      (le_add_of_nonneg_right (alone_nonneg _))
  have hs : cuts5 B = alone B := by
    have hl0 (i : Leaf) : leafTerm i B = 0 := ite_eq_right (fun h => hl ⟨i, h⟩)
    have hc0 (c : Cherry) : cherryTerm c B = 0 := ite_eq_right (fun h => hc ⟨c, h⟩)
    simp [cuts5, hl0, hc0]
  have hb : B.card = 1 := by
    by_contra he
    simp [hs, alone, he] at h
  rw [hs, alone, ite_eq_left hb, hb]
  norm_num

theorem cuts_share (T V : Core) (hT : validCore T) (hV : validCore V)
    (h : leafSPR T V) : share cuts5 (indexTree T) (indexTree V) := by
  obtain ⟨i, hi⟩ := h.2
  refine ⟨deleteBlock i (indexTree T), mem_filter.mpr ⟨mem_univ _, rfl⟩,
    lt_of_lt_of_le (by norm_num) (delete_weight i _), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [listed T hT, listed V hV]
  exact hi.symm

end NNISPRGap
