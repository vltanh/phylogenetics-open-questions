import EpisodeMaps.Main

namespace EpisodeMapsChallenge

open EpisodeMaps

section Bounds
variable {D S : Type*} [Preorder D] [CompleteLattice S]

/-- Lemma 1(a). Source-reviewed draft; uncompiled. -/
theorem self_le_lowerHull (lower : D → S) (v : D) : lower v ≤ lowerHull lower v := by
  exact EpisodeMaps.self_le_lowerHull lower v

/-- Lemma 1(a). Source-reviewed draft; uncompiled. -/
theorem upperHull_le_self (upper : D → S) (v : D) : upperHull upper v ≤ upper v := by
  exact EpisodeMaps.upperHull_le_self upper v

/-- Lemma 1(b). Source-reviewed draft; uncompiled. -/
theorem lowerHull_monotone (lower : D → S) : Monotone (lowerHull lower) := by
  exact EpisodeMaps.lowerHull_monotone lower

/-- Lemma 1(b). Source-reviewed draft; uncompiled. -/
theorem upperHull_monotone (upper : D → S) : Monotone (upperHull upper) := by
  exact EpisodeMaps.upperHull_monotone upper

/-- Lemma 1(c). Source-reviewed draft; uncompiled. -/
theorem lowerHull_le_of_monotone (lower f : D → S) (hf : Monotone f)
    (hl : ∀ v, lower v ≤ f v) (v : D) : lowerHull lower v ≤ f v := by
  exact EpisodeMaps.lowerHull_le_of_monotone lower f hf hl v

/-- Lemma 1(c). Source-reviewed draft; uncompiled. -/
theorem le_upperHull_of_monotone (upper f : D → S) (hf : Monotone f)
    (hu : ∀ v, f v ≤ upper v) (v : D) : f v ≤ upperHull upper v := by
  exact EpisodeMaps.le_upperHull_of_monotone upper f hf hu v

/-- Theorem 2. Source-reviewed draft; uncompiled. -/
theorem feasible_normalize_iff (lower upper f : D → S) :
    Feasible (lowerHull lower) (upperHull upper) f ↔ Feasible lower upper f := by
  exact EpisodeMaps.feasible_normalize_iff lower upper f

/-- Theorem 3(a). Source-reviewed draft; uncompiled. -/
theorem feasible_iff_pairwise (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ d a, d ≤ a → lower d ≤ upper a := by
  exact EpisodeMaps.feasible_iff_pairwise lower upper

/-- Theorem 3(b). Source-reviewed draft; uncompiled. -/
theorem feasible_iff_hulls (lower upper : D → S) :
    (∃ f, Feasible lower upper f) ↔ ∀ v, lowerHull lower v ≤ upperHull upper v := by
  exact EpisodeMaps.feasible_iff_hulls lower upper


end Bounds

section Pins
variable {D S : Type*} [Preorder D] [DecidableEq D] [CompleteLattice S]

/-- Lemma 4. Source-reviewed draft; uncompiled. -/
theorem feasible_pinned_iff (lower upper a f : D → S) (p : Finset D)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    Feasible (pinned lower a p) (pinned upper a p) f ↔
      Feasible lower upper f ∧ Pins p a f := by
  exact EpisodeMaps.feasible_pinned_iff lower upper a f p ha

/-- Theorem 5. Source-reviewed draft; uncompiled. -/
theorem normalized_pinned_budget_iff (lower upper a f : D → S) (p : Finset D)
    (score : (D → S) → ℕ) (budget : ℕ)
    (ha : ∀ v ∈ p, lower v ≤ a v ∧ a v ≤ upper v) :
    (Feasible (lowerHull (pinned lower a p)) (upperHull (pinned upper a p)) f ∧
      score f ≤ budget) ↔
    (Feasible lower upper f ∧ Pins p a f ∧ score f ≤ budget) := by
  exact EpisodeMaps.normalized_pinned_budget_iff lower upper a f p score budget ha


end Pins

section Search
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Theorem 6. Source-reviewed draft; uncompiled. -/
theorem mem_search_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p w : List A) :
    w ∈ search oracle r p ↔
      ∃ s : List A, s.length = r ∧ w = p ++ s ∧ good w := by
  exact EpisodeMaps.mem_search_iff good oracle hO r p w

/-- Corollary 7. Source-reviewed draft; uncompiled. -/
theorem mem_search_root_iff (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (w : List A) :
    w ∈ search oracle r [] ↔ w.length = r ∧ good w := by
  exact EpisodeMaps.mem_search_root_iff good oracle hO r w

/-- Theorem 8. Source-reviewed draft; uncompiled. -/
theorem search_branches_disjoint (good : List A → Prop) (oracle : List A → ℕ → Bool)
    (hO : OracleCorrect good oracle) (r : ℕ) (p : List A) (a b : A) (hab : a ≠ b) :
    Disjoint (search oracle r (p ++ [a])) (search oracle r (p ++ [b])) := by
  exact EpisodeMaps.search_branches_disjoint good oracle hO r p a b hab


end Search

section Examples


/-- Proposition 9(a). Source-reviewed draft; uncompiled. -/
theorem anchored_surjective {A : Type*} {n : ℕ} (f : AnchoredMap A n) :
    Function.Surjective f.1 := by
  exact EpisodeMaps.anchored_surjective f

/-- Proposition 9(b). Source-reviewed draft; uncompiled. -/
theorem anchored_map_count {A : Type*} [Fintype A] [DecidableEq A] (n : ℕ) :
    Fintype.card (AnchoredMap A n) = Fintype.card A ^ n := by
  exact EpisodeMaps.anchored_map_count n

/-- Proposition 9(c). Source-reviewed draft; uncompiled. -/
theorem anchored_occupied_count {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (f : AnchoredMap A n) :
    (Finset.univ.image f.1).card = Fintype.card A := by
  exact EpisodeMaps.anchored_occupied_count f

/-- Proposition 10. Source-reviewed draft; uncompiled. -/
theorem optimal_support_gap (x : Fin 3) : gapCost x ≤ 2 ↔ x = 0 ∨ x = 2 := by
  exact EpisodeMaps.optimal_support_gap x


end Examples
end EpisodeMapsChallenge
