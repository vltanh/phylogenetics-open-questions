module

public import DefinitiveQuartets.Defs

public section

namespace DefinitiveQuartets

open scoped BigOperators

variable {Instance Query Reply Tree : Type}

theorem singleton_trace (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (correct : p.Recovers view)
    (rootQuery : ∃ q next, p = Program.ask q next) (tree : Tree) :
    p.scan (Possible trees view) = Result.unique tree ↔ trees = {tree} := by
  sorry

theorem incompatible_trace (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (rootQuery : ∃ q next, p = Program.ask q next) :
    p.scan (Possible trees view) = Result.incompatible ↔ trees = ∅ := by
  sorry

theorem ambiguous_reply (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (q : Query)
    (ambiguous : p.scan (Possible trees view) = Result.ambiguous q) :
    ∃ t ∈ trees, ∃ u ∈ trees, view q t ≠ view q u := by
  sorry

theorem unique_family_iff_single_extension [DecidableEq Reply] (family : Set Instance)
    (parents : Instance → Set Tree) (view : Query → Tree → Reply)
    (strategy : Instance → Program Query Reply Tree)
    (correct : ∀ i ∈ family, (strategy i).Recovers view)
    (defined : ∀ i ∈ family, ∃ tree, parents i = {tree}) :
    (∀ d, AnswersReconstruction family parents d →
      AnswersFeasibility family parents view (encodeFromDecoder view d)) ∧
    (∀ o, AnswersFeasibility family parents view o →
      AnswersReconstruction family parents (decodeFromOracle strategy o)) := by
  sorry

theorem centroid_recursion_bound (n : ℕ) (hn : 4 ≤ n)
    (queries : ℕ → ℕ) (sizes : ℕ → ℕ → ℕ)
    (initial : ∀ k ∈ Finset.Icc 2 (n - 2), sizes k 0 ≤ 2 * k - 1)
    (active : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k, 2 ≤ sizes k t)
    (step : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k,
      sizes k (t + 1) - 1 ≤ (sizes k t - 1) / 2) :
    3 * (∑ k ∈ Finset.Icc 2 (n - 2), queries k) ≤ 3 * (n - 3) * Nat.clog 2 (2 * n - 5) := by
  sorry

theorem parsimonious_zero_one {Source Target : Type} (bijection : Source ≃ Target) :
    (IsEmpty Source ↔ IsEmpty Target) ∧
      ((Nonempty Source ∧ Subsingleton Source) ↔ (Nonempty Target ∧ Subsingleton Target)) := by
  sorry

theorem verified_isolation {IsolationCoin DecoderCoin : Type}
    [Fintype IsolationCoin] [Fintype DecoderCoin]
    [Nonempty IsolationCoin] [Nonempty DecoderCoin]
    (outcome : IsolationCoin → Set Tree) (decoder : IsolationCoin → DecoderCoin → Option Tree)
    (p c : ℚ) (cp : 0 ≤ c)
    (isolates : p ≤ probability (fun i => ∃ t, outcome i = {t}))
    (success : ∀ i t, outcome i = {t} → c ≤ probability (fun j => decoder i j = some t)) :
    p * c ≤ probability (fun pair : IsolationCoin × DecoderCoin =>
      ∃ t ∈ outcome pair.1, decoder pair.1 pair.2 = some t) := by
  sorry

end DefinitiveQuartets
