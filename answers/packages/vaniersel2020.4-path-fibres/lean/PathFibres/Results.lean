module

public import PathFibres.Defs

public section

namespace PathFibres

/-- Theorem 1, infinite isomorphism fibre iff an unsaturated bounded graph fits. -/
theorem infinite_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n) :
    unbounded D k ↔ ∃ m, ∃ H : Labeled n m, core D k H ∧ ¬ saturated H := by
  sorry

/-- Theorem 1, finite fibre is exactly the list of saturated bounded graphs. -/
theorem finite_fibre {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (h : ¬ unbounded D k) (H : Labeled n m) :
    network D k H ↔ core D k H ∧ saturated H := by
  sorry

/-- Theorem 1 variant, infinite fibre among competitors with maximum rank exactly k. -/
theorem exact_infinite_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n) :
    exactUnbounded D k ↔ ∃ m, ∃ H : Labeled n m, core D k H ∧ ¬ saturated H := by
  sorry

/-- Corollary 2, bounded certificate of ambiguity under the source's level cap. -/
theorem small_competitor {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (H : Labeled n m) (net : network D k H)
    (amb : ∃ l, ∃ G : Labeled n l, network D k G ∧ ¬ iso H G) :
    ∃ l, l ≤ n + 6 * positions D + 4 ∧ ∃ G : Labeled n l, network D k G ∧ ¬ iso H G := by
  sorry

/-- Corollary 3, deleting one geodesically avoidable edge certifies infinite ambiguity. -/
theorem removable_edge {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (short : D.full = false) (H R : Labeled n m) (net : network D k H)
    (eqLabels : H.leaf = R.leaf) (u v : Fin m) (edge : H.graph.Adj u v)
    (del : ∀ a b, R.graph.Adj a b ↔ H.graph.Adj a b ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
    (same : fits D R) : unbounded D k := by
  sorry

/-- Corollary 3, every edge-visible full-multiset realization has bounded order. -/
theorem visible_bound {n m k : ℕ} (hn : 2 ≤ n) (D : Data n) (full : D.full = true)
    (H : Labeled n m) (net : network D k H) (vis : visible H) :
    m ≤ n + positions D := by
  sorry

end PathFibres
