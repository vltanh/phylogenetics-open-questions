module
public import B1Count.Main
public noncomputable section
namespace B1CountChallenge
open B1Count Filter Topology
open scoped BigOperators

theorem maximum_value (n : ℕ) (hn : 1≤n) (b : Bool) :
    ∃ t ∈ winners b n, B1 t=maximum n := by
  apply B1Count.maximum_value <;> assumption

theorem local_digit_rule (n : ℕ) (hn : 1≤n) (t : Shape) (ht : t ∈ shapes n) :
    t ∈ winners false n ↔ t.conforms=true := by
  apply B1Count.local_digit_rule <;> assumption

theorem all_winners_binary (n : ℕ) (hn : 1≤n) : winners false n = winners true n := by
  apply B1Count.all_winners_binary <;> assumption

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) := by
  apply B1Count.split_count <;> assumption

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d := by
  apply B1Count.total_allocations <;> assumption

theorem count_exists : ∃ g, countTable g := by
  apply B1Count.count_exists <;> assumption

theorem exact_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) (b : Bool) :
    (winners b n).card = g n := by
  apply B1Count.exact_count <;> assumption

theorem nine_leaf_count : (winners false 9).card=5 := by
  apply B1Count.nine_leaf_count <;> assumption
end B1CountChallenge
