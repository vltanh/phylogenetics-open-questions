module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace SandwichUniqueness

variable {α : Type*} [DecidableEq α]

def Feasible (P : Finset α → Prop) (L U H : Finset α) : Prop :=
  L ⊆ H ∧ H ⊆ U ∧ P H

def HasSolution (P : Finset α → Prop) (L U : Finset α) : Prop :=
  ∃ H, Feasible P L U H

def Minimal (P : Finset α → Prop) (L U H : Finset α) : Prop :=
  Feasible P L U H ∧ ∀ K, Feasible P L U K → K ⊆ H → H ⊆ K

noncomputable def core (P : Finset α → Prop) (L U : Finset α) : Finset α :=
  by
    classical
    exact U.filter (fun e => ∀ H, Feasible P L U H → e ∈ H)

def OracleCorrect (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) : Prop :=
  ∀ L U, oracle L U = true ↔ HasSolution P L U

def oracleCore (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) : Finset α :=
  L ∪ (U \ L).filter (fun e => oracle L (U.erase e) = false)

noncomputable def coreQueries (L U : Finset α) : List (Finset α × Finset α) :=
  (L, U) :: (U \ L).toList.map (fun e => (L, U.erase e))

def pruneStep (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (e : α) : Finset α :=
  if oracle L (U.erase e) = true then U.erase e else U

def prune (oracle : Finset α → Finset α → Bool) (L : Finset α) :
    List α → Finset α → Finset α
  | [], U => U
  | e :: rest, U => prune oracle L rest (pruneStep oracle L U e)

noncomputable def minimalOutput (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) : Finset α :=
  prune oracle L (U \ L).toList U

def pruneWithCost (oracle : Finset α → Finset α → Bool) (L : Finset α) :
    List α → Finset α → Finset α × ℕ
  | [], U => (U, 0)
  | e :: rest, U =>
      let answer := pruneWithCost oracle L rest (pruneStep oracle L U e)
      (answer.1, answer.2 + 1)

inductive Classification
  | infeasible
  | uniqueMinimal
  | ambiguous
  deriving DecidableEq

noncomputable def classify (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (L U : Finset α) : Classification :=
  by
    classical
    exact if oracle L U = true then
      if P (oracleCore oracle L U) then .uniqueMinimal else .ambiguous
    else .infeasible

abbrev Edge (n : ℕ) := Fin n × Fin n

def edgeUniverse (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1 < e.2)

def Adj {n : ℕ} (H : Finset (Edge n)) (a b : Fin n) : Prop :=
  (a, b) ∈ H ∨ (b, a) ∈ H

def InducedP4 {n : ℕ} (H : Finset (Edge n)) (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Adj H a b ∧ Adj H b c ∧ Adj H c d ∧
      ¬ Adj H a c ∧ ¬ Adj H a d ∧ ¬ Adj H b d

def Cograph {n : ℕ} (H : Finset (Edge n)) : Prop :=
  H ⊆ edgeUniverse n ∧ ∀ a b c d, ¬ InducedP4 H a b c d

end SandwichUniqueness
-- END SHARED DEFINITIONS

namespace SandwichUniquenessChallenge

open SandwichUniqueness

variable {α : Type*} [DecidableEq α]

/-- Lemma 2.1; source-reviewed, uncompiled draft. -/
theorem minimal_below (P : Finset α → Prop) (L U S : Finset α)
    (hs : Feasible P L U S) :
    ∃ M, Minimal P L U M ∧ M ⊆ S := by
  sorry

/-- Theorem 2.2; source-reviewed, uncompiled draft. -/
theorem core_feasible_iff_unique_minimal (P : Finset α → Prop)
    (L U : Finset α) :
    Feasible P L U (core P L U) ↔ ∃! H, Minimal P L U H := by
  sorry

/-- Corollary 2.3; source-reviewed, uncompiled draft. -/
theorem minimal_unique_iff_forced (P : Finset α → Prop)
    (L U M : Finset α) (hM : Minimal P L U M) :
    (∃! H, Minimal P L U H) ↔ M ⊆ core P L U := by
  sorry

/-- Lemma 3.1; source-reviewed, uncompiled draft. -/
theorem omission_iff (P : Finset α → Prop) (L U : Finset α) (e : α) :
    HasSolution P L (U.erase e) ↔
      ∃ H, Feasible P L U H ∧ e ∉ H := by
  sorry

/-- Lemma 3.1; source-reviewed, uncompiled draft. -/
theorem equal_bounds_iff (P : Finset α → Prop) (K : Finset α) :
    HasSolution P K K ↔ P K := by
  sorry

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem oracle_core_eq (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hLU : L ⊆ U) :
    oracleCore oracle L U = core P L U := by
  sorry

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem core_query_count (L U : Finset α) :
    (coreQueries L U).length = (U \ L).card + 1 := by
  sorry

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_infeasible_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .infeasible ↔ ¬ HasSolution P L U := by
  sorry

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_unique_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .uniqueMinimal ↔ ∃! H, Minimal P L U H := by
  sorry

/-- Theorem 3.2; source-reviewed, uncompiled draft. -/
theorem classification_ambiguous_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .ambiguous ↔
      HasSolution P L U ∧ ¬ P (core P L U) := by
  sorry

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem prune_minimal (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (xs : List α) (hs : HasSolution P L U)
    (hcover : ∀ e ∈ U, e ∉ L → e ∈ xs) :
    Minimal P L U (prune oracle L xs U) := by
  sorry

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem minimalOutput_correct (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U) :
    Minimal P L U (minimalOutput oracle L U) := by
  sorry

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem pruneWithCost_eq (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (xs : List α) :
    pruneWithCost oracle L xs U = (prune oracle L xs U, xs.length) := by
  sorry

/-- Theorem 3.3; source-reviewed, uncompiled draft. -/
theorem minimalOutput_query_count (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) :
    (pruneWithCost oracle L (U \ L).toList U).2 = (U \ L).card := by
  sorry

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem second_minimal_output (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U)
    (hbad : ¬ P (core P L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core P L U ∧
      Minimal P L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U := by
  sorry

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem distinct_minimals_incomparable (P : Finset α → Prop)
    (L U M N : Finset α) (hM : Minimal P L U M) (hN : Minimal P L U N)
    (hne : M ≠ N) : ¬ M ⊆ N ∧ ¬ N ⊆ M := by
  sorry

/-- Theorem 3.4; source-reviewed, uncompiled draft. -/
theorem witness_query_bound (L U : Finset α) (e : α) :
    (coreQueries L U).length + (U \ L).card + ((U.erase e) \ L).card ≤
      3 * (U \ L).card + 1 := by
  sorry

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_core_iff_unique_minimal (n : ℕ) (L U : Finset (Edge n))
    (hLU : L ⊆ U) :
    Cograph (core Cograph L U) ↔ ∃! H, Minimal Cograph L U H := by
  sorry

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_classification_unique (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n)) :
    classify Cograph oracle L U = .uniqueMinimal ↔
      ∃! H, Minimal Cograph L U H := by
  sorry

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_minimalOutput_correct (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) :
    Minimal Cograph L U (minimalOutput oracle L U) := by
  sorry

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_second_minimal_output (n : ℕ)
    (oracle : Finset (Edge n) → Finset (Edge n) → Bool)
    (ho : OracleCorrect Cograph oracle) (L U : Finset (Edge n))
    (hs : HasSolution Cograph L U) (hbad : ¬ Cograph (core Cograph L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core Cograph L U ∧
      Minimal Cograph L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U := by
  sorry

/-- Corollary 4.1; source-reviewed, uncompiled draft. -/
theorem cograph_query_bound (n : ℕ) (L U : Finset (Edge n)) :
    (coreQueries L U).length ≤ n * n + 1 := by
  sorry

end SandwichUniquenessChallenge
