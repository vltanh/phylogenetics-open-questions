module
public import B1Count.Defs
public noncomputable section
namespace B1Count
open scoped BigOperators

theorem maximum_value (n : ℕ) (hn : 1≤n) (b : Bool) :
    ∃ t ∈ winners b n, B1 t=maximum n := by
  sorry

theorem local_digit_rule (n : ℕ) (hn : 1≤n) (t : Shape) (ht : t ∈ shapes n) :
    t ∈ winners false n ↔ t.conforms=true := by
  sorry

theorem all_winners_binary (n : ℕ) (hn : 1≤n) : winners false n = winners true n := by
  sorry

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) := by
  sorry

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d := by
  sorry

theorem count_exists : ∃ g, countTable g := by
  sorry

theorem exact_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) (b : Bool) :
    (winners b n).card = g n := by
  sorry

theorem nine_leaf_count : (winners false 9).card=5 := by
  sorry

end B1Count
