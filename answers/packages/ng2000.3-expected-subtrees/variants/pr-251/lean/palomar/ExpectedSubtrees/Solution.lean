module

public import ExpectedSubtrees.Reduction

@[expose] public section

namespace ExpectedSubtreesChallenge

open ExpectedSubtrees
open scoped BigOperators

theorem lcp_of_lt (x y z : List Bool) (h : lcp x z < lcp y z) :
    lcp x y = lcp x z := by
  exact ExpectedSubtrees.lcp_of_lt x y z h

theorem anchor_iff {n : ℕ} (T : LeafTree n) (a b : Fin n) :
    Displays T (anchorQuery a b) ↔ rank T a < rank T b := by
  exact ExpectedSubtrees.anchor_iff T a b

theorem rank_triplet_iff {n : ℕ} (T : LeafTree n) (a b c : Fin n)
    (hab : rank T a ≠ rank T b) (hac : rank T a ≠ rank T c)
    (hbc : rank T b ≠ rank T c) :
    Displays T ⟨some a, some b, some c⟩ ↔
      rank T a < rank T b ∧ rank T a < rank T c := by
  exact ExpectedSubtrees.rank_triplet_iff T a b c hab hac hbc

theorem pair_forcing {n k : ℕ} (μ : Mixture n k) (P Q : Fin k → Prop)
    (disjoint : ∀ i, ¬ (P i ∧ Q i))
    (hp : ∑ i, μ.weight i * bit (P i) = 1 / 2)
    (hq : ∑ i, μ.weight i * bit (Q i) = 1 / 2)
    (i : Fin k) (hi : 0 < μ.weight i) : P i ∨ Q i := by
  exact ExpectedSubtrees.pair_forcing μ P Q disjoint hp hq i hi

theorem support_mean {n k : ℕ} (μ : Mixture n k) (g : Fin k → ℝ) (c : ℝ)
    (lower : ∀ i, 0 < μ.weight i → c ≤ g i)
    (mean : ∑ i, μ.weight i * g i = c)
    (i : Fin k) (hi : 0 < μ.weight i) : g i = c := by
  exact ExpectedSubtrees.support_mean μ g c lower mean i hi

theorem middle_on_support {n k : ℕ} {I : Finset (BetweenConstraint n)}
    (μ : Mixture n k) (hm : ∀ q, IsQuery I q → mass μ q = 1 / 2)
    (t : BetweenConstraint n) (ht : t ∈ I) (i : Fin k) (hi : 0 < μ.weight i) :
    (rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
    (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
      rank (μ.tree i) t.middle < rank (μ.tree i) t.first) := by
  exact ExpectedSubtrees.middle_on_support μ hm t ht i hi

theorem queryList_length {n : ℕ} (I : Finset (BetweenConstraint n)) :
    (queryList I).length = 8 * I.card := by
  exact ExpectedSubtrees.queryList_length I

theorem queryList_spec {n : ℕ} (I : Finset (BetweenConstraint n)) (q : Query n) :
    q ∈ queryList I ↔ IsQuery I q := by
  exact ExpectedSubtrees.queryList_spec I q

theorem generated_proper {n : ℕ} (I : Finset (BetweenConstraint n))
    (q : Query n) (hq : IsQuery I q) :
    q.out ≠ q.left ∧ q.out ≠ q.right ∧ q.left ≠ q.right := by
  exact ExpectedSubtrees.generated_proper I q hq

theorem coherent_iff_between {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ Satisfiable I := by
  exact ExpectedSubtrees.coherent_iff_between I

theorem coherent_iff_two {n : ℕ} (I : Finset (BetweenConstraint n)) :
    Coherent I ↔ TwoCoherent I := by
  exact ExpectedSubtrees.coherent_iff_two I

theorem short_penalty {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n) :
    bit (¬ ((rank T t.first < rank T t.middle ∧ rank T t.middle < rank T t.last) ∨
      (rank T t.last < rank T t.middle ∧ rank T t.middle < rank T t.first))) ≤
      6 - (2 * bit (Displays T (anchorQuery t.first t.middle)) +
      3 * bit (Displays T (anchorQuery t.middle t.first)) +
      2 * bit (Displays T (anchorQuery t.middle t.last)) +
      2 * bit (Displays T (firstQuery t)) + 3 * bit (Displays T (lastQuery t))) := by
  exact ExpectedSubtrees.short_penalty T t

theorem short_error {n k : ℕ} (μ : Mixture n k) (t : BetweenConstraint n)
    {ε : ℝ} (ha : 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle))
    (hb : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first))
    (hc : 1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last))
    (he : 1 / 2 - ε ≤ mass μ (firstQuery t)) (hf : 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    ∑ i, μ.weight i * bit (¬ ((rank (μ.tree i) t.first < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.last) ∨
      (rank (μ.tree i) t.last < rank (μ.tree i) t.middle ∧
        rank (μ.tree i) t.middle < rank (μ.tree i) t.first))) ≤ 12 * ε := by
  exact ExpectedSubtrees.short_error μ t ha hb hc he hf

theorem short_decode {n k : ℕ} (μ : Mixture n k) (I : Finset (BetweenConstraint n))
    {ε : ℝ} (he : 12 * ε * I.card < 1)
    (hm : ∀ t ∈ I, 1 / 2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
       1 / 2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
       1 / 2 - ε ≤ mass μ (firstQuery t) ∧ 1 / 2 - ε ≤ mass μ (lastQuery t)) :
    Satisfiable I := by
  exact ExpectedSubtrees.short_decode μ I he hm

end ExpectedSubtreesChallenge
