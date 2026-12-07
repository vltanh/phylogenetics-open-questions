import SparsePuzzling.Defs

set_option autoImplicit false

open scoped BigOperators NNReal ENNReal

noncomputable section

namespace SparsePuzzling

theorem balanced_pivot_from_counts {V : Type} [DecidableEq V]
    (pivots : Finset V) (nonempty : pivots.Nonempty)
    (arms : V → Finset V) (count : V → V → ℕ) (total : ℕ)
    (partition : ∀ p ∈ pivots, ∑ u ∈ arms p, count p u = total)
    (move : ∀ p ∈ pivots, ∀ u ∈ arms p, (total+1)/2 < count p u →
      u ∈ pivots ∧ p ∈ arms u ∧ count p u + count u p = total+1) :
    ∃ p ∈ pivots, ∀ u ∈ arms p, count p u ≤ (total+1)/2 := by
  sorry

theorem attachment_quartet_from_paths {V : Type} [DecidableEq V] (g : SimpleGraph V)
    (e : Edge V) (endpoint a b c : V) (he : endpoint ∈ e) (left right : List V)
    (hleft : pathBetween (fun v w => g.Adj v w ∧ e ≠ {v,w}) endpoint a left)
    (hright : pathBetween (fun v w => g.Adj v w ∧ e ≠ {v,w}) b c right)
    (disjoint : List.Disjoint left right) :
    displayed (attachedAdj g e) (.inr false) (.inl a) (.inl b) (.inl c) := by
  sorry

theorem logarithmic_insertion (count : ℕ) (positive : 0 < count) (remaining : ℕ → ℕ)
    (start : remaining 0 = count) (rounds : ℕ)
    (steps : ∀ r < rounds, 1 < remaining r ∧ remaining (r + 1) ≤ (remaining r + 1) / 2) :
    rounds ≤ ceilLogTwo count := by
  sorry

theorem total_query_bound (taxa : ℕ) (rounds : ℕ → ℕ) (remaining : ℕ → ℕ → ℕ)
    (start : ∀ k ∈ Finset.Ico 3 taxa, remaining k 0 = 2*k-3)
    (steps : ∀ k ∈ Finset.Ico 3 taxa, ∀ r < rounds k,
      1 < remaining k r ∧ remaining k (r+1) ≤ (remaining k r+1)/2) :
    ∑ k ∈ Finset.Ico 3 taxa, rounds k ≤ queryBound taxa := by
  sorry

theorem fixed_query_certificate {S Q R : Type} (query : S → Q) (next : S → R → S)
    (truth observed : Q → R) (seed : S) (n : ℕ)
    (agreement : ∀ i < n, observed (query (run query next truth seed i)) =
      truth (query (run query next truth seed i))) :
    run query next observed seed n = run query next truth seed n := by
  sorry

theorem multilocus_recovery {A : Type} [Fintype A] (m q : ℕ) (_positive : 0 < m)
    (marginal : Fin m → A → ℝ) (nonneg : ∀ l a, 0 ≤ marginal l a)
    (mass : ∀ l, ∑ a, marginal l a = 1) (delta : ℝ) (margin : 0 < delta)
    (diff : Fin q → Bool → Fin m → A → ℝ)
    (range : ∀ i alt l a, -1 ≤ diff i alt l a ∧ diff i alt l a ≤ 1)
    (means : ∀ i alt, (m : ℝ) * delta ≤ ∑ l, ∑ a, marginal l a * diff i alt l a)
    (fail : (Fin m → A) → Prop)
    (witness : ∀ x, fail x → ∃ i alt, ∑ l, diff i alt l (x l) ≤ 0) :
    productProbability marginal fail ≤ 2 * q * Real.exp (-(m : ℝ) * delta ^ 2 / 2) := by
  sorry

theorem margin_under_error {A : Type} [Fintype A] (mass : A → ℝ) (nonneg : ∀ x, 0 ≤ mass x)
    (actual predicted : A → Fin 3) (trueSplit alternative : Fin 3) (epsilon : ℝ)
    (bounded : (∑ x, if actual x ≠ predicted x then mass x else 0) ≤ epsilon) :
    voteMargin mass actual trueSplit alternative - 2 * epsilon ≤
      voteMargin mass predicted trueSplit alternative := by
  sorry

end SparsePuzzling
