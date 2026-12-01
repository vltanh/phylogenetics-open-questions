import OptimalRemoval

namespace OptimalRemovalChallenge
open OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M : Model α β} {R Q U E D P : Finset α} {k : ℕ}

theorem witness_distinct (w : NADWitness M R) :
    w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.b ≠ w.c := by
  exact OptimalRemoval.witness_distinct w

theorem witness_must_be_hit (w : NADWitness M (U \ E))
    (hED : E ⊆ D) (hD : Feasible M U D) :
    w.a ∈ D ∨ w.b ∈ D ∨ w.c ∈ D := by
  exact OptimalRemoval.witness_must_be_hit w hED hD

theorem candidates_partition (w : NADWitness M (U \ E)) :
    candidates M U k E P =
      candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P) ∪
        candidates M U k (insert w.c E) (insert w.b (insert w.a P)) := by
  exact OptimalRemoval.candidates_partition w

theorem candidate_branches_disjoint (w : NADWitness M (U \ E)) :
    Disjoint (candidates M U k (insert w.a E) P)
      (candidates M U k (insert w.b E) (insert w.a P)) ∧
    Disjoint
      (candidates M U k (insert w.a E) P ∪
        candidates M U k (insert w.b E) (insert w.a P))
      (candidates M U k (insert w.c E) (insert w.b (insert w.a P))) := by
  exact OptimalRemoval.candidate_branches_disjoint w

theorem candidate_count_recurrence (w : NADWitness M (U \ E)) :
    (candidates M U k E P).card =
      (candidates M U k (insert w.a E) P).card +
        (candidates M U k (insert w.b E) (insert w.a P)).card +
        (candidates M U k (insert w.c E) (insert w.b (insert w.a P))).card := by
  exact OptimalRemoval.candidate_count_recurrence w

theorem candidates_zero (hE : E ⊆ U) (hk : E.card = k) :
    candidates M U k E P = terminal M U E P := by
  exact OptimalRemoval.candidates_zero hE hk

theorem candidates_conflict (hEP : ¬ Disjoint E P) :
    candidates M U k E P = ∅ := by
  exact OptimalRemoval.candidates_conflict hEP

theorem search_eq_candidates (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card)
    (r : ℕ) (E P : Finset α) (hE : E ⊆ U) (hk : E.card + r = k) :
    search M U r E P = candidates M U k E P := by
  exact OptimalRemoval.search_eq_candidates M U k hmin r E P hE hk

theorem search_card_le (M : Model α β) (U : Finset α)
    (r : ℕ) (E P : Finset α) : (search M U r E P).card ≤ 3 ^ r := by
  exact OptimalRemoval.search_card_le M U r E P

theorem all_optimal_correct (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    search M U k ∅ ∅ = candidates M U k ∅ ∅ := by
  exact OptimalRemoval.all_optimal_correct M U k hmin

theorem all_optimal_count_le (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    (candidates M U k ∅ ∅).card ≤ 3 ^ k := by
  exact OptimalRemoval.all_optimal_count_le M U k hmin

theorem mem_best (F : Finset (Finset α)) (score : Finset α → ℚ) (D : Finset α) :
    D ∈ best F score ↔ D ∈ F ∧ ∀ E ∈ F, score E ≤ score D := by
  exact OptimalRemoval.mem_best F score D

theorem best_nonempty (F : Finset (Finset α)) (score : Finset α → ℚ)
    (hF : F.Nonempty) : (best F score).Nonempty := by
  exact OptimalRemoval.best_nonempty F score hF

theorem best_preserves_optimality (M : Model α β) (U : Finset α) (k : ℕ)
    (score : Finset α → ℚ) (D : Finset α)
    (hD : D ∈ best (candidates M U k ∅ ∅) score) :
    D.card = k ∧ Feasible M U D ∧
      ∀ E ∈ candidates M U k ∅ ∅, score E ≤ score D := by
  exact OptimalRemoval.best_preserves_optimality M U k score D hD

theorem marginal_le_count (F : Finset (Finset α)) (x : α) :
    marginal F x ≤ F.card := by
  exact OptimalRemoval.marginal_le_count F x

theorem marginal_union (F G : Finset (Finset α)) (h : Disjoint F G) (x : α) :
    marginal (F ∪ G) x = marginal F x + marginal G x := by
  exact OptimalRemoval.marginal_union F G h x

theorem sharp_count (k : ℕ) : (sharpFamily k).card = 3 ^ k := by
  exact OptimalRemoval.sharp_count k

theorem blocks_lower_bound (k : ℕ) (D : Finset (Fin k × Fin 3))
    (hD : HitsBlocks k D) : k ≤ D.card := by
  exact OptimalRemoval.blocks_lower_bound k D hD

theorem blocks_optimal_iff (k : ℕ) (D : Finset (Fin k × Fin 3)) :
    D ∈ sharpFamily k ↔ HitsBlocks k D ∧ D.card = k := by
  exact OptimalRemoval.blocks_optimal_iff k D

end OptimalRemovalChallenge
