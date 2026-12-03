import BinaryBudgets.Definitions

namespace BinaryBudgets

/-- Reversing the state names makes all-one-rooted (1,2) exactly persistent. -/
theorem root_equivalence {n m : ℕ} (data : Data n m) :
    persistent (fun x j => !(data x j)) ↔
      ∃ v, ∃ tree : TaxonTree n v, ∃ labels : Fin v → Fin m → Bool, ∃ root : Fin v,
        (∀ j, labels root j = true) ∧ fits tree data labels (fun _ => 1) (fun _ => 2) := by
  sorry

/-- The six size-two state sets on four taxa separate the unrooted and rooted models. -/
theorem four_taxon_obstruction :
    (∃ v, ∃ tree : TaxonTree 4 v, ∃ labels : Fin v → Fin 6 → Bool,
      fits tree pairsOnFour labels (fun _ => 1) (fun _ => 2)) ∧
      ¬ persistent (fun x j => !(pairsOnFour x j)) := by
  sorry

/-- The masks on taxon sides exactly encode their four intersections with a quotient split. -/
theorem mask_split_test {α β : Type} (assign : α → β) (source : α → Bool) (target : β → Bool) :
    splitCompatible source (fun x => target (assign x)) ↔
      ∃ a b : Bool, ∀ z, target z = b → ¬ ∃ x, source x = a ∧ assign x = z := by
  sorry

/-- Contraction and compatible-split refinement reduce the witness search to bounded quotients. -/
theorem bounded_quotient {n m : ℕ} (data : Data n m) (exceptional : Finset (Fin m))
    (zero one : Fin m → ℕ) (hn : 2 ≤ n)
    (positive : ∀ j, 0 < zero j ∧ 0 < one j)
    (perfect : ∀ j, j ∉ exceptional → zero j = 1 ∧ one j = 1) :
    (∃ v, ∃ tree : TaxonTree n v, ∃ labels : Fin v → Fin m → Bool,
      fits tree data labels zero one) ↔
    ∃ q, q ≤ quotientBound exceptional zero one ∧
      ∃ g : SimpleGraph (Fin q), g.IsTree ∧
        ∃ labels : Fin q → Fin m → Bool, ∃ assign : Fin n → Fin q,
          commonRefinementData data exceptional g labels assign ∧
          ∀ j, j ∈ exceptional →
            stateBudget g (fun x => labels x j) false (zero j) ∧
            stateBudget g (fun x => labels x j) true (one j) := by
  sorry

end BinaryBudgets
