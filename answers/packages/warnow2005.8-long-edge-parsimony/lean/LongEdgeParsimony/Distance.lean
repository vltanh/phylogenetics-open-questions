module

public import LongEdgeParsimony.Matching

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

theorem breakpoint_eq {M : ℕ} (g h : Genome M) :
    BDistance g h = (Adj g \ Adj h).card := by
  rw [BDistance, card_sdiff, card_sdiff, inter_comm (Adj h),
    (adjacent_matching g).1, (adjacent_matching h).1]
  omega

theorem breakpoint_symmetric {M : ℕ} (g h : Genome M) :
    BDistance g h = BDistance h g := by
  rw [BDistance, BDistance, add_comm]

theorem breakpoint_triangle {M : ℕ} (g h k : Genome M) :
    BDistance g k ≤ BDistance g h + BDistance h k := by
  rw [breakpoint_eq, breakpoint_eq, breakpoint_eq]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [mem_union, mem_sdiff] at hx ⊢
  tauto

theorem changes_bound {M : ℕ} (g h : Genome M) :
    ((Adj g \ Adj h) ∪ (Adj h \ Adj g)).card = 2 * BDistance g h := by
  have hd : Disjoint (Adj g \ Adj h) (Adj h \ Adj g) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [card_union_of_disjoint hd, ← breakpoint_eq, ← breakpoint_eq, breakpoint_symmetric h, two_mul]

theorem link_card {M : ℕ} (x y : List (Signed M)) : (link x y).card ≤ 1 := by
  unfold link
  split <;> simp

theorem inversion_bound {M : ℕ} (g h : Genome M) (hi : Inversion g h) :
    BDistance g h ≤ 2 := by
  obtain ⟨u,v,k,hu,hk,hk',hv,ht⟩ := hi
  rw [breakpoint_eq, same_adj _ _ hu, ← same_adj _ _ ht, adj_circle, adj_circle, hv]
  generalize he : u.val.take k = x
  generalize hf : u.val.drop k = y
  have hex : x ≠ [] := by
    rw [← he]
    have hp := u.property.2
    by_cases h : M = 0
    · omega
    simp [List.take_eq_nil_iff, hk.ne', List.ne_nil_of_length_pos (by omega : 0 < u.val.length)]
  have hxy : u.val = x ++ y := by rw [← he, ← hf, List.take_append_drop]
  rw [hxy]
  by_cases hy : y = []
  · rw [hy, List.append_nil, List.append_nil, circle, circle, reverse_chain, reverse_link]
    simp
  rw [circle_append _ _ hex hy, circle_append _ _ (by simp [ReverseSigned, hex]) hy, reverse_chain]
  apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add (link_card x y) (link_card y x)))
  apply card_le_card
  intro f hf
  simp only [mem_sdiff, mem_union] at hf ⊢
  tauto

theorem breakpoint_le_inversion {M : ℕ} (g h : Genome M) :
    BDistance g h ≤ 2 * IDistance g h := by
  suffices ∀ d, InversionWalk g h d → BDistance g h ≤ 2*d from this _ (shortest_walk g h)
  intro d hw
  induction hw with
  | zero hs => rw [breakpoint_eq, same_adj _ _ hs]; simp
  | @step g h k d hi _ ih =>
    exact (breakpoint_triangle g h k).trans
      ((Nat.add_le_add (inversion_bound g h hi) ih).trans_eq (by ring))

end LongEdgeParsimonyProof
