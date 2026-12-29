module

public import CherryBoundary.Tree

@[expose] public section

namespace CherryBoundary

open BTree
open scoped BigOperators

variable {α : Type} [DecidableEq α]

theorem before_right_mem (s : List α) {a b : α} (h : Before s a b) : b ∈ s := by
  induction s with
  | nil => exact False.elim h
  | cons x s ih =>
    rcases h with ⟨_, hb⟩ | h
    · exact List.mem_cons_of_mem x hb
    · exact List.mem_cons_of_mem x (ih h)

/-- Two length-two subsequences can use a common earliest outgroup occurrence. -/
theorem word_triplet_iff_pairs (s : List α) (x y z : α) :
    WordTriplet s x y z ↔ Before s z x ∧ Before s z y := by
  induction s with
  | nil => simp [WordTriplet, Before]
  | cons a s ih =>
    constructor
    · intro h
      rcases h with ⟨ha, hx, hy⟩ | h
      · exact ⟨Or.inl ⟨ha, hx⟩, Or.inl ⟨ha, hy⟩⟩
      · obtain ⟨hx, hy⟩ := ih.mp h
        exact ⟨Or.inr hx, Or.inr hy⟩
    · rintro ⟨hx, hy⟩
      rcases hx with ⟨ha, hx⟩ | hx
      · rcases hy with ⟨_, hy⟩ | hy
        · exact Or.inl ⟨ha, hx, hy⟩
        · exact Or.inl ⟨ha, hx, before_right_mem s hy⟩
      · rcases hy with ⟨ha, hy⟩ | hy
        · exact Or.inl ⟨ha, before_right_mem s hx, hy⟩
        · exact Or.inr (ih.mpr ⟨hx, hy⟩)

theorem display_leaf_false (a x y z : α) : ¬ (BTree.leaf a).Displays x y z := by
  rintro ⟨p, q, r, _, _, _, _, h⟩
  simpa [BTree.depth] using h

theorem displays_fork_iff (l r : BTree α) (x y z : α) :
    (BTree.fork l r).Displays x y z ↔
      l.Displays x y z ∨ r.Displays x y z ∨
      (0 < l.mult x ∧ 0 < l.mult y ∧ 0 < r.mult z) ∨
      (0 < r.mult x ∧ 0 < r.mult y ∧ 0 < l.mult z) := by
  constructor
  · rintro ⟨p, q, s, hp, hq, hs, he, hlt⟩
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        cases s with
        | inl s =>
          exact Or.inl ⟨p, q, s, hp, hq, hs, by simpa [BTree.depth] using he,
            by simpa [BTree.depth] using hlt⟩
        | inr s =>
          exact Or.inr (Or.inr (Or.inl ⟨(BTree.mult_pos_iff l x).mpr ⟨p, hp⟩,
            (BTree.mult_pos_iff l y).mpr ⟨q, hq⟩,
            (BTree.mult_pos_iff r z).mpr ⟨s, hs⟩⟩))
      | inr q => cases s <;> simp [BTree.depth] at hlt
    | inr p =>
      cases q with
      | inl q => cases s <;> simp [BTree.depth] at hlt
      | inr q =>
        cases s with
        | inl s =>
          exact Or.inr (Or.inr (Or.inr ⟨(BTree.mult_pos_iff r x).mpr ⟨p, hp⟩,
            (BTree.mult_pos_iff r y).mpr ⟨q, hq⟩,
            (BTree.mult_pos_iff l z).mpr ⟨s, hs⟩⟩))
        | inr s =>
          exact Or.inr (Or.inl ⟨p, q, s, hp, hq, hs,
            by simpa [BTree.depth] using he, by simpa [BTree.depth] using hlt⟩)
  · rintro (h | h | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩)
    · exact BTree.displays_left l r h
    · exact BTree.displays_right l r h
    · exact BTree.displays_cross_left l r hx hy hz
    · exact BTree.displays_cross_right l r hx hy hz

theorem displays_fork_swap (l r : BTree α) (x y z : α) :
    (BTree.fork l r).Displays x y z ↔ (BTree.fork r l).Displays x y z := by
  rw [displays_fork_iff, displays_fork_iff]
  tauto

theorem chain_mult_word (s : List α) (a b : α) :
    (BTree.chain s (.leaf a)).mult b = (s ++ [a]).count b := by
  rw [BTree.chain_mult]
  by_cases h : a=b <;> simp [BTree.mult,List.count_append,List.count_cons,h,Ne.symm]

theorem chain_contains_word (s : List α) (a b : α) :
    0 < (BTree.chain s (.leaf a)).mult b ↔ b ∈ s ++ [a] := by
  rw [chain_mult_word]
  exact List.count_pos_iff

/-- This includes the final cherry correctly: the final two word positions are siblings. -/
theorem chain_display_iff_word (s : List α) (a x y z : α) (hxy : x ≠ y) :
    (BTree.chain s (.leaf a)).Displays x y z ↔ WordTriplet (s ++ [a]) x y z := by
  induction s with
  | nil => simp [BTree.chain, display_leaf_false, WordTriplet]
  | cons b s ih =>
    rw [BTree.chain, displays_fork_iff]
    have hl (v : α) : 0 < (BTree.leaf b).mult v ↔ b=v := by
      by_cases hv : b=v <;> simp [BTree.mult,hv]
    have hleft : ¬ (0 < (BTree.leaf b).mult x ∧ 0 < (BTree.leaf b).mult y ∧
        0 < (BTree.chain s (.leaf a)).mult z) := by
      rintro ⟨hx,hy,_⟩
      exact hxy (((hl x).mp hx).symm.trans ((hl y).mp hy))
    simp only [display_leaf_false, false_or, hleft, chain_contains_word s a x,
      chain_contains_word s a y, hl z, ih, List.cons_append, WordTriplet]
    tauto

theorem caterpillar_pair_encoding {α : Type} [DecidableEq α] (s : List α) (a x y z : α) (hxy : x ≠ y) :
    (BTree.chain s (.leaf a)).Displays x y z ↔
      Before (s ++ [a]) z x ∧ Before (s ++ [a]) z y := by
  rw [chain_display_iff_word s a x y z hxy, word_triplet_iff_pairs]

theorem caterpillar_duplication_encoding {α : Type} [DecidableEq α] [Fintype α] (s : List α) (a : α) :
    (BTree.chain s (.leaf a)).duplications = ∑ b : α, ((s ++ [a]).count b - 1) := by
  simp only [BTree.duplications, chain_mult_word]

/-- Every nonleaf binary tree has a cherry. -/
theorem cherry_pos_of_not_leaf (t : BTree α) (h : ¬ t.IsLeaf) : 0 < t.cherries := by
  have hn : t.cherries ≠ 0 := by
    intro hz
    exact h ((BTree.cherries_eq_zero_iff t).mp hz)
  omega

/-- With one cherry, each branching vertex has a leaf child; hence its internal vertices form
one path. This is the usual binary caterpillar shape characterization. -/
theorem one_cherry_leaf_child (l r : BTree α) (h : (BTree.fork l r).cherries ≤ 1) :
    l.IsLeaf ∨ r.IsLeaf := by
  by_cases hl : l.IsLeaf
  · exact Or.inl hl
  by_cases hr : r.IsLeaf
  · exact Or.inr hr
  have hpl := cherry_pos_of_not_leaf l hl
  have hpr := cherry_pos_of_not_leaf r hr
  cases l <;> cases r <;> simp_all [BTree.IsLeaf, BTree.cherries] <;> omega

end CherryBoundary
