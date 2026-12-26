import GreedyAnchors.Main

namespace GreedyAnchorsChallenge

open GreedyAnchors

universe u
variable {V : Type u} {G : Graph V}

/-- Theorem 1. -/
theorem length_one_feasible {α : Type*} (sequences : List (List α)) (F : Set (α × α))
    (hshort : ∀ s, s ∈ sequences → s.length ≤ 1) : FamilyFeasible sequences F := by
  exact GreedyAnchors.length_one_feasible sequences F hshort

/-- Lemma 2. -/
theorem sequence_short (s : SeqId G) : (sequence s).length ≤ 2 := by
  exact GreedyAnchors.sequence_short s

/-- Lemma 2. -/
theorem requested_crosses_sequences (S : Set V) (f : Fragment G) (hf : f ∈ closed S) : owner f.1 ≠ owner f.2 := by
  exact GreedyAnchors.requested_crosses_sequences S f hf

/-- Lemma 2. -/
theorem reduction_sequence_count {n : ℕ} (H : Graph (Fin n)) :
    (reductionSequences H).length = 2 * n + (incidenceList H).length := by
  exact GreedyAnchors.reduction_sequence_count H

/-- Lemma 2. -/
theorem reduction_residue_count {n : ℕ} (H : Graph (Fin n)) :
    ((reductionSequences H).map List.length).sum =
      2 * n + 2 * (incidenceList H).length := by
  exact GreedyAnchors.reduction_residue_count H

/-- Lemma 2. -/
theorem reduction_input_length {n : ℕ} (H : Graph (Fin n)) :
    (reductionInput H).length = 2 * (incidenceList H).length + n := by
  exact GreedyAnchors.reduction_input_length H

/-- Lemma 2. -/
theorem anchorPrefix_spec [Fintype V] : listSet (anchorPrefix G) = Anchors G := by
  exact GreedyAnchors.anchorPrefix_spec (G := G)

/-- Theorem 3. -/
theorem feasible_iff_independent (S : Set V) : Feasible (closed (G := G) S) ↔ Independent G S := by
  exact GreedyAnchors.feasible_iff_independent S

/-- Theorem 3. -/
theorem three_column_realization (S : Set V) (hS : Independent G S) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ closed S → Satisfies c f := by
  exact GreedyAnchors.three_column_realization S hS

/-- Lemma 4. -/
theorem feasible_list_accepted (xs : List (Fragment G)) (F : Set (Fragment G))
    (h : Feasible (F ∪ listSet xs)) :
    fragmentScan xs F = F ∪ listSet xs := by
  exact GreedyAnchors.feasible_list_accepted xs F h

/-- Theorem 5. -/
theorem full_scan_simulation (pre : List (Fragment G)) (order : List V)
    (hp : listSet pre = Anchors G) :
    fragmentScan (pre ++ order.map (vertexFragment (G := G))) ∅ =
      closed (independentScan G order ∅) := by
  exact GreedyAnchors.full_scan_simulation pre order hp

/-- Theorem 5, finite target. -/
theorem canonical_target_equivalence {n : ℕ} (H : Graph (Fin n)) (target : Fin n) :
    vertexFragment target ∈ fragmentScan (reductionInput H) ∅ ↔
      target ∈ independentScan H (canonicalOrder n) ∅ := by
  exact GreedyAnchors.canonical_target_equivalence H target

/-- Theorem 5, intermediate copying prefixes. -/
theorem anchor_subset_three_columns (F : Set (Fragment G)) (hF : F ⊆ Anchors G) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ F → Satisfies c f := by
  exact GreedyAnchors.anchor_subset_three_columns F hF

/-- Theorem 5, arbitrary candidate prefixes. -/
theorem full_scan_three_columns (pre : List (Fragment G)) (order : List V)
    (hp : listSet pre = Anchors G) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ fragmentScan (pre ++ order.map vertexFragment) ∅ → Satisfies c f := by
  exact GreedyAnchors.full_scan_three_columns pre order hp

end GreedyAnchorsChallenge
