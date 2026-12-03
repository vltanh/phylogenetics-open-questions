module
public import DefinitiveQuartets.Defs

@[expose] public section

namespace DefinitiveQuartets

open scoped BigOperators

variable {Instance Query Reply Tree : Type}

/-- Theorem 2. Finishing the trace certifies uniqueness among all parents. -/
theorem singleton_trace (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (correct : p.Recovers view)
    (rootQuery : ∃ q next, p = Program.ask q next) (tree : Tree) :
    p.scan (Possible trees view) = Result.unique tree ↔ trees = {tree} := by
  sorry

/-- Theorem 2. A returned ambiguous query has two distinct feasible replies. -/
theorem ambiguous_reply (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (q : Query)
    (ambiguous : p.scan (Possible trees view) = Result.ambiguous q) :
    ∃ t ∈ trees, ∃ u ∈ trees, view q t ≠ view q u := by
  sorry

/-- Corollary 3, the two oracle reductions behind the polynomial-time equivalence.
    The efficiency of the concrete reconstruction program is proved in the paper. -/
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

/-- Theorem 2, query bound. `sizes k t` counts eligible attachment edges before
    the `t`th query of the insertion after `k` non-anchor leaves. -/
theorem centroid_recursion_bound (n : ℕ) (hn : 4 ≤ n)
    (queries : ℕ → ℕ) (sizes : ℕ → ℕ → ℕ)
    (initial : ∀ k ∈ Finset.Icc 2 (n - 2), sizes k 0 ≤ 2 * k - 1)
    (active : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k, 2 ≤ sizes k t)
    (step : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k,
      sizes k (t + 1) - 1 ≤ (sizes k t - 1) / 2) :
    3 * (∑ k ∈ Finset.Icc 2 (n - 2), queries k) ≤ 3 * (n - 3) * Nat.clog 2 (2 * n - 5) := by
  sorry

/-- Theorem 1 uses the published solution bijection at precisely zero and one solutions. -/
theorem parsimonious_zero_one {Source Target : Type} (bijection : Source ≃ Target) :
    (IsEmpty Source ↔ IsEmpty Target) ∧
      ((Nonempty Source ∧ Subsingleton Source) ↔ (Nonempty Target ∧ Subsingleton Target)) := by
  sorry

/-- Theorem 1, one isolation trial and verified decoding with independent finite seeds.
    Computational reductions, seed bounds and amplification are given in the paper. -/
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
