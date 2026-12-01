module

public import SandwichUniqueness.Main

@[expose] public section

namespace SandwichUniquenessChallenge

open SandwichUniqueness

variable {α : Type*} [DecidableEq α]

/-- Lemma 2.1; source-reviewed, uncompiled draft. -/
theorem minimal_below (P : Finset α → Prop) (L U S : Finset α)
    (hs : Feasible P L U S) :
    ∃ M, Minimal P L U M ∧ M ⊆ S := by
  exact SandwichUniqueness.minimal_below P L U S hs

/-- Theorem 2.2; source-reviewed, uncompiled draft. -/
theorem core_feasible_iff_unique_minimal (P : Finset α → Prop)
    (L U : Finset α) :
    Feasible P L U (core P L U) ↔ ∃! H, Minimal P L U H := by
  exact SandwichUniqueness.core_feasible_iff_unique_minimal P L U

/-- Corollary 2.3; source-reviewed, uncompiled draft. -/
theorem minimal_unique_iff_forced (P : Finset α → Prop)
    (L U M : Finset α) (hM : Minimal P L U M) :
    (∃! H, Minimal P L U H) ↔ M ⊆ core P L U := by
  exact SandwichUniqueness.minimal_unique_iff_forced P L U M hM

/-- Lemma 3.1; source-reviewed, uncompiled draft. -/
theorem omission_iff (P : Finset α → Prop) (L U : Finset α) (e : α) :
    HasSolution P L (U.erase e) ↔
      ∃ H, Feasible P L U H ∧ e ∉ H := by
  exact SandwichUniqueness.omission_iff P L U e

/-- Lemma 3.1; source-reviewed, uncompiled draft. -/
theorem equal_bounds_iff (P : Finset α → Prop) (K : Finset α) :
    HasSolution P K K ↔ P K := by
  exact SandwichUniqueness.equal_bounds_iff P K

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem oracle_core_eq (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hLU : L ⊆ U) :
    oracleCore oracle L U = core P L U := by
  exact SandwichUniqueness.oracle_core_eq P oracle ho L U hLU

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem core_query_count (L U : Finset α) :
    (coreQueries L U).length = (U \ L).card + 1 := by
  exact SandwichUniqueness.core_query_count L U

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_infeasible_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .infeasible ↔ ¬ HasSolution P L U := by
  exact SandwichUniqueness.classification_infeasible_iff P oracle ho L U

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_unique_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .uniqueMinimal ↔ ∃! H, Minimal P L U H := by
  exact SandwichUniqueness.classification_unique_iff P oracle ho L U

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_ambiguous_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .ambiguous ↔
      HasSolution P L U ∧ ¬ P (core P L U) := by
  exact SandwichUniqueness.classification_ambiguous_iff P oracle ho L U

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem prune_minimal (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (xs : List α) (hs : HasSolution P L U)
    (hcover : ∀ e ∈ U, e ∉ L → e ∈ xs) :
    Minimal P L U (prune oracle L xs U) := by
  exact SandwichUniqueness.prune_minimal P oracle ho L U xs hs hcover

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem minimalOutput_correct (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U) :
    Minimal P L U (minimalOutput oracle L U) := by
  exact SandwichUniqueness.minimalOutput_correct P oracle ho L U hs

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem pruneWithCost_eq (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (xs : List α) :
    pruneWithCost oracle L xs U = (prune oracle L xs U, xs.length) := by
  exact SandwichUniqueness.pruneWithCost_eq oracle L U xs

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem minimalOutput_query_count (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) :
    (pruneWithCost oracle L (U \ L).toList U).2 = (U \ L).card := by
  exact SandwichUniqueness.minimalOutput_query_count oracle L U

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem second_minimal_output (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U)
    (hbad : ¬ P (core P L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core P L U ∧
      Minimal P L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U := by
  exact SandwichUniqueness.second_minimal_output P oracle ho L U hs hbad

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem distinct_minimals_incomparable (P : Finset α → Prop)
    (L U M N : Finset α) (hM : Minimal P L U M) (hN : Minimal P L U N)
    (hne : M ≠ N) : ¬ M ⊆ N ∧ ¬ N ⊆ M := by
  exact SandwichUniqueness.distinct_minimals_incomparable P L U M N hM hN hne

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem witness_query_bound (L U : Finset α) (e : α) :
    (coreQueries L U).length + (U \ L).card + ((U.erase e) \ L).card ≤
      3 * (U \ L).card + 1 := by
  exact SandwichUniqueness.witness_query_bound L U e

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_core_iff_unique_minimal (n : ℕ) (L U : Finset (Edge n))
    (hLU : L ⊆ U) :
    Cograph (core Cograph L U) ↔ ∃! H, Minimal Cograph L U H := by
  exact SandwichUniqueness.cograph_core_iff_unique_minimal n L U hLU

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_classification_unique (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n)) :
    classify Cograph oracle L U = .uniqueMinimal ↔
      ∃! H, Minimal Cograph L U H := by
  exact SandwichUniqueness.cograph_classification_unique n oracle ho L U

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_minimalOutput_correct (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) :
    Minimal Cograph L U (minimalOutput oracle L U) := by
  exact SandwichUniqueness.cograph_minimalOutput_correct n oracle ho L U hs

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_second_minimal_output (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) (hbad : ¬ Cograph (core Cograph L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core Cograph L U ∧
      Minimal Cograph L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U := by
  exact SandwichUniqueness.cograph_second_minimal_output n oracle ho L U hs hbad

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_query_bound (n : ℕ) (L U : Finset (Edge n)) :
    (coreQueries L U).length ≤ n * n + 1 := by
  exact SandwichUniqueness.cograph_query_bound n L U

end SandwichUniquenessChallenge
