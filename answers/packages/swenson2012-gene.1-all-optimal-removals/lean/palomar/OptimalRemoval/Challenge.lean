import OptimalRemoval.Defs

/- Intentional Challenge placeholders only; proof sources are in Solution. -/
namespace OptimalRemovalChallenge
open OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M : Model α β} {R Q U E D P : Finset α} {k : ℕ}

theorem witness_distinct (w : NADWitness M R) :
    w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.b ≠ w.c := by
  sorry

theorem witness_must_be_hit (w : NADWitness M (U \ E))
    (hED : E ⊆ D) (hD : Feasible M U D) :
    w.a ∈ D ∨ w.b ∈ D ∨ w.c ∈ D := by
  sorry

theorem candidates_partition (w : NADWitness M (U \ E)) :
    candidates M U k E P =
      candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P) ∪
        candidates M U k (insert w.c E) (insert w.b (insert w.a P)) := by
  sorry

theorem candidate_branches_disjoint (w : NADWitness M (U \ E)) :
    Disjoint (candidates M U k (insert w.a E) P)
      (candidates M U k (insert w.b E) (insert w.a P)) ∧
    Disjoint
      (candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P))
      (candidates M U k (insert w.c E) (insert w.b (insert w.a P))) := by
  sorry

theorem candidate_count_recurrence (w : NADWitness M (U \ E)) :
    (candidates M U k E P).card =
      (candidates M U k (insert w.a E) P).card +
        (candidates M U k (insert w.b E) (insert w.a P)).card +
        (candidates M U k (insert w.c E) (insert w.b (insert w.a P))).card := by
  sorry

theorem candidates_zero (hE : E ⊆ U) (hk : E.card = k) :
    candidates M U k E P = terminal M U E P := by
  sorry

theorem candidates_conflict (hEP : ¬ Disjoint E P) :
    candidates M U k E P = ∅ := by
  sorry

theorem search_eq_candidates (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card)
    (r : ℕ) (E P : Finset α) (hE : E ⊆ U) (hk : E.card + r = k) :
    search M U r E P = candidates M U k E P := by
  sorry

theorem search_card_le (M : Model α β) (U : Finset α)
    (r : ℕ) (E P : Finset α) : (search M U r E P).card ≤ 3 ^ r := by
  sorry

theorem all_optimal_correct (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    search M U k ∅ ∅ = candidates M U k ∅ ∅ := by
  sorry

theorem all_optimal_count_le (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    (candidates M U k ∅ ∅).card ≤ 3 ^ k := by
  sorry

theorem mem_best (F : Finset (Finset α)) (score : Finset α → ℚ) (D : Finset α) :
    D ∈ best F score ↔ D ∈ F ∧ ∀ E ∈ F, score E ≤ score D := by
  sorry

theorem best_nonempty (F : Finset (Finset α)) (score : Finset α → ℚ)
    (hF : F.Nonempty) : (best F score).Nonempty := by
  sorry

theorem best_preserves_optimality (M : Model α β) (U : Finset α) (k : ℕ)
    (score : Finset α → ℚ) (D : Finset α)
    (hD : D ∈ best (candidates M U k ∅ ∅) score) :
    D.card = k ∧ Feasible M U D ∧
      ∀ E ∈ candidates M U k ∅ ∅, score E ≤ score D := by
  sorry

theorem marginal_le_count (F : Finset (Finset α)) (x : α) :
    marginal F x ≤ F.card := by
  sorry

theorem marginal_union (F G : Finset (Finset α)) (h : Disjoint F G) (x : α) :
    marginal (F ∪ G) x = marginal F x + marginal G x := by
  sorry

theorem sharp_count (k : ℕ) : (sharpFamily k).card = 3 ^ k := by
  sorry

theorem blocks_lower_bound (k : ℕ) (D : Finset (Fin k × Fin 3))
    (hD : HitsBlocks k D) : k ≤ D.card := by
  sorry

theorem blocks_optimal_iff (k : ℕ) (D : Finset (Fin k × Fin 3)) :
    D ∈ sharpFamily k ↔ HitsBlocks k D ∧ D.card = k := by
  sorry

end OptimalRemovalChallenge
