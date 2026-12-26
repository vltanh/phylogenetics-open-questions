module
public import B1Count.Main
public noncomputable section

namespace B1CountChallenge
open B1Count
open scoped BigOperators

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) :=
  B1Count.split_count n hn

theorem total_allocations (d : ℕ) :
    (∑ t ∈ Finset.range (2^d), 2^(d-popcount t)) = 3^d :=
  B1Count.total_allocations d

theorem count_exists : ∃ g, countTable g :=
  B1Count.count_exists

theorem full_carry_pattern {a b d : ℕ} (ha : a<2^d) (hb : b<2^d) :
    (∀ k, carry a b k = if k≤d then 1 else 0) ↔
      (a ||| b)=2^d-1 :=
  B1Count.full_carry_pattern ha hb

theorem grammar_count (g : ℕ → ℕ) (hg : countTable g) (n : ℕ) (hn : 1≤n) :
    grammarCount n=g n :=
  B1Count.grammar_count g hg n hn

theorem grammar_nine_count : grammarCount 9=5 :=
  B1Count.grammar_nine_count

theorem grammar_profile (t : Tree) (ht : grammar t) :
    t.height=height t.size ∧ ∀ k, 1≤k → t.tailCount k = tail t.size k :=
  B1Count.grammar_profile t ht

theorem grammar_value (t : Tree) (ht : grammar t) : t.score = maximum t.size :=
  B1Count.grammar_value t ht

theorem value_attained_by_grammar_shape (n : ℕ) (hn : 1≤n) :
    ∃ t ∈ shapes n, t.binary=true ∧ t.conforms=true ∧ B1 t=maximum n :=
  B1Count.value_attained_by_grammar_shape n hn

end B1CountChallenge
