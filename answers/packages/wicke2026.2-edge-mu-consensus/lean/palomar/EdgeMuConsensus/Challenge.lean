import EdgeMuConsensus.Model

open scoped BigOperators

namespace EdgeMuConsensusDraft

theorem invariant_entry_sum {P X : Type*} [Fintype P] [DecidableEq P]
    (leafCounts : P → X → ℕ) (hybrid : P) (x : X) :
    (∑ p, (if p = hybrid then 2 else 1) * leafCounts p x) =
      2 * leafCounts hybrid x + ∑ p ∈ Finset.univ.erase hybrid, leafCounts p x := by
  sorry

theorem suffix_vector_injective {P X : Type*} [DecidableEq P]
    (counts : P → X → ℕ) (hybrid : X → ℕ)
    (supports : ∀ p, ∃ x, 0 < counts p x)
    (separated : ∀ p q, p ≠ q → ∀ x, 0 < counts p x → counts q x = 0) :
    Function.Injective (suffixVector counts hybrid) := by
  sorry

theorem integer_multiplicity_increment (m target : ℕ) :
    |((m + 1 : ℕ) : ℚ) - target| - |(m : ℚ) - target| =
      if m < target then -1 else 1 := by
  sorry

theorem additive_profile_loss {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]
    (w : I → ℚ) (input : I → K → ℕ) (background : K → ℕ) (selected : Finset K) :
    profileLoss w input (bump background selected) =
      profileLoss w input background + ∑ key ∈ selected, increase w input background key := by
  sorry

theorem chain_subset_recurrence {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports : Finset P) (hPorts : ports.Nonempty) :
    (∀ p ∈ ports, value ports ≤ cost ports + value (ports.erase p)) ∧
    ∃ p ∈ ports, value ports = cost ports + value (ports.erase p) := by
  sorry

theorem complementary_paths_optimal {P : Type*} [DecidableEq P]
    (cost : Finset P → ℚ) (value : Finset P → ℚ)
    (hOpt : ∀ ports, optimalChain cost ports (value ports))
    (ports bestSide : Finset P) (hSide : bestSide ⊆ ports)
    (hBest : ∀ side ⊆ ports, value bestSide + value (ports \ bestSide) ≤
      value side + value (ports \ side)) :
    ∃ a b : List P,
      realizes bestSide a ∧ realizes (ports \ bestSide) b ∧
      ∀ side ⊆ ports, ∀ left right,
        realizes side left → realizes (ports \ side) right →
          chainCost cost a + chainCost cost b ≤
            chainCost cost left + chainCost cost right := by
  sorry

theorem variable_hybrid_loss_not_separable :
    ¬ ∃ outer inner : Fin 2 → ℚ,
      ∀ a b, nestedLoss a b = outer a + inner b := by
  sorry

end EdgeMuConsensusDraft
