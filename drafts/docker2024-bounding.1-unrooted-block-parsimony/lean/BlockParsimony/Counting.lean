import BlockParsimony.Paths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace BlockParsimony
open scoped BigOperators
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]
variable {N : Incidence V E} {S T : Finset E} {label : E → B}

/-- Literal edge accounting; no tree assumption or score estimate is an input. -/
theorem local_exchange_bound (x : V → C) (b : B) :
    localScore N T label b x ≤
      localScore N S label b x + (piece (T \ S) label b).card := by
  classical
  have hsub : changes N (piece T label b) x ⊆
      changes N (piece S label b) x ∪ piece (T \ S) label b := by
    intro e he
    simp only [changes, piece, Finset.mem_filter] at he
    by_cases hs : e ∈ S
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, he.1.2⟩, he.2⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he.1.1, hs⟩, he.1.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem local_ratio (hspan : Spans N S) (hcycle : CycleRespecting N label)
    (x : V → C) (b : B) (k : ℕ)
    (hbudget : (piece (T \ S) label b).card ≤ k) :
    localScore N T label b x ≤ (k + 1) * localScore N S label b x := by
  by_cases hz : localScore N S label b x = 0
  · rw [zero_piece_transfer hspan hcycle x b hz, hz]
    simp
  · have hp : 1 ≤ localScore N S label b x := Nat.one_le_iff_ne_zero.mpr hz
    have he := local_exchange_bound (N := N) (S := S) (T := T) (label := label) x b
    nlinarith

/-- Piece scores are an exact partition of the edge change count. -/
theorem sum_local_scores [Fintype B] (N : Incidence V E) (S : Finset E)
    (label : E → B) (x : V → C) :
    (∑ b, localScore N S label b x) = score N S x := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter (changes N S x)
    (Finset.univ : Finset B) label
  simpa [localScore, score, piece, changes, Finset.filter_filter, and_left_comm,
    and_comm, and_assoc] using h

/-- Stronger local version: each piece has its own exchange budget. -/
theorem piecewise_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (budget : B → ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ budget b) :
    score N T x ≤ ∑ b, (budget b + 1) * localScore N S label b x := by
  rw [← sum_local_scores N T label x]
  exact Finset.sum_le_sum (fun b _ => local_ratio hspan hcycle x b (budget b) (hbudget b))

/-- A graph-theoretic bound for every coloring, derived from paths and cycles. -/
theorem coloring_ratio [Fintype B] (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (k : ℕ)
    (hbudget : ∀ b, (piece (T \ S) label b).card ≤ k) :
    score N T x ≤ (k + 1) * score N S x := by
  calc
    score N T x ≤ ∑ b, (k + 1) * localScore N S label b x :=
      piecewise_ratio hspan hcycle x (fun _ => k) hbudget
    _ = (k + 1) * score N S x := by rw [← Finset.mul_sum, sum_local_scores]

/-- A budget for all edges outside a reference tree controls every target.
For an ordinary block, its complement in a spanning tree has cardinality equal
to the block cycle rank. -/
theorem exchange_budget_of_complement [Fintype E] (label : E → B) (S T : Finset E)
    (b : B) (k : ℕ) (h : (piece (Finset.univ \ S) label b).card ≤ k) :
    (piece (T \ S) label b).card ≤ k := by
  apply (Finset.card_le_card ?_).trans h
  intro e he
  obtain ⟨he, hb⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩, hb⟩

/-- The complement budget can be checked by a cardinality subtraction. -/
theorem complement_card [Fintype E] (label : E → B) (S : Finset E) (b : B) :
    (piece (Finset.univ \ S) label b).card + (piece S label b).card =
      (piece Finset.univ label b).card := by
  classical
  have hsub : piece S label b ⊆ piece Finset.univ label b := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  have heq : piece (Finset.univ \ S) label b =
      piece Finset.univ label b \ piece S label b := by
    ext e
    simp only [piece, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [heq]
  exact Finset.card_sdiff_add_card_eq_card hsub

end BlockParsimony
