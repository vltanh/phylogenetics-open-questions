import SparsePuzzling.Defs

open scoped BigOperators

namespace SparsePuzzling

/-- Theorem 1, the graph search has a pivot that halves the candidate edge set. -/
theorem balanced_pivot {V : Type} [Fintype V] [DecidableEq V] (g : SimpleGraph V)
    (binary : Binary g) (candidates : Finset (Edge V)) (valid : candidates ⊆ treeEdges g)
    (connected : edgeConnected candidates) (large : 1 < candidates.card) :
    ∃ p : V, degree g p = 3 ∧
      ∀ u, g.Adj p u → (arm g candidates p u).card ≤ (candidates.card + 1) / 2 := by
  sorry

/-- Theorem 1, the quartet split locates the direction of the true attachment edge. -/
theorem attachment_quartet {V : Type} [Fintype V] [DecidableEq V] (g : SimpleGraph V)
    (binary : Binary g) (e : Edge V) (isEdge : e ∈ treeEdges g)
    (p u v w a b c : V) (pu : g.Adj p u) (pv : g.Adj p v) (pw : g.Adj p w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : representative g p u a) (hb : representative g p v b) (hc : representative g p w c)
    (onArm : e ∈ arm g (treeEdges g) p u) :
    displayed (attachedAdj g e) (.inr false) (.inl a) (.inl b) (.inl c) := by
  sorry

/-- Theorem 1, the exact number of halvings needed for a single insertion. -/
theorem logarithmic_insertion (count : ℕ) (positive : 0 < count) (remaining : ℕ → ℕ)
    (start : remaining 0 = count) (rounds : ℕ)
    (steps : ∀ r < rounds, 1 < remaining r ∧ remaining (r + 1) ≤ (remaining r + 1) / 2) :
    rounds ≤ ceilLogTwo count := by
  sorry

/-- Theorems 1–2, agreement on the fixed path implies agreement of adaptive outputs. -/
theorem fixed_query_certificate {S Q R : Type} (query : S → Q) (next : S → R → S)
    (truth observed : Q → R) (seed : S) (n : ℕ)
    (agreement : ∀ i < n, observed (query (run query next truth seed i)) =
      truth (query (run query next truth seed i))) :
    run query next observed seed n = run query next truth seed n := by
  sorry

/-- Theorem 2, finite independent loci and arbitrary dependence among quartet comparisons. -/
theorem multilocus_recovery {A : Type} [Fintype A] (m q : ℕ) (positive : 0 < m)
    (marginal : Fin m → A → ℝ) (nonneg : ∀ l a, 0 ≤ marginal l a)
    (mass : ∀ l, ∑ a, marginal l a = 1) (delta : ℝ) (margin : 0 < delta)
    (diff : Fin q → Bool → Fin m → A → ℝ)
    (range : ∀ i alt l a, -1 ≤ diff i alt l a ∧ diff i alt l a ≤ 1)
    (means : ∀ i alt, (m : ℝ) * delta ≤ ∑ l, ∑ a, marginal l a * diff i alt l a)
    (fail : (Fin m → A) → Prop)
    (witness : ∀ x, fail x → ∃ i alt, ∑ l, diff i alt l (x l) ≤ 0) :
    productProbability marginal fail ≤ 2 * q * Real.exp (-(m : ℝ) * delta ^ 2 / 2) := by
  sorry

/-- Theorem 2 corollary, vote margin is stable under arbitrary topology prediction errors. -/
theorem margin_under_error {A : Type} [Fintype A] (mass : A → ℝ) (nonneg : ∀ x, 0 ≤ mass x)
    (actual predicted : A → Fin 3) (trueSplit alternative : Fin 3) (epsilon : ℝ)
    (bounded : (∑ x, if actual x ≠ predicted x then mass x else 0) ≤ epsilon) :
    voteMargin mass actual trueSplit alternative - 2 * epsilon ≤
      voteMargin mass predicted trueSplit alternative := by
  sorry

end SparsePuzzling
