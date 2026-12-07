module

public import SuccessorPartitions.Basis

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

private theorem sum_flat_map {α β : Type} (entries : List α) (f : α → List β) (g : β → ℝ) :
    ((entries.flatMap f).map g).sum =
      (entries.map fun entry => ((f entry).map g).sum).sum := by
  induction entries with
  | nil => simp
  | cons entry entries ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem group_list_weights {α : Type} [DecidableEq α] (entries : List (α × ℝ))
    (states : Finset α) (covers : ∀ state, state ∈ states) (g : α → ℝ) :
    (entries.map fun entry => entry.2 * g entry.1).sum =
      ∑ a ∈ states, ((entries.map fun entry => if entry.1 = a then entry.2 else 0).sum) * g a := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    rw [← ih]
    congr 1
    have hTerm (a : α) : (if entry.1 = a then entry.2 else 0) * g a =
        if entry.1 = a then entry.2 * g a else 0 := by
      split <;> simp_all
    simp_rw [hTerm]
    simp [covers]

/-- Grouping independent child masks gives the root-component weight recurrence. -/
theorem subtree_recurrence {n : ℕ} (parent child : Rooted n) (u : ℝ)
    (states : Finset (RootState n)) (allStates : ∀ state, state ∈ states)
    (target : RootState n) :
    rootStateMass (.attach parent child u) target =
      ∑ a ∈ states, ∑ b ∈ states,
        rootStateMass parent a * rootStateMass child b *
          ((if join true a b = target then u else 0) +
            (if join false a b = target then 1 - u else 0)) := by
  let factor (a b : RootState n) : ℝ := (if join true a b = target then u else 0) +
    (if join false a b = target then 1 - u else 0)
  have hTransition (a b : RootState n) (x y : ℝ) :
      (if join true a b = target then x * y * u else 0) +
          (if join false a b = target then x * y * (1 - u) else 0) =
        x * (y * factor a b) := by
    unfold factor
    split_ifs <;> ring
  unfold rootStateMass
  rw [weightedStates]
  simp only [sum_flat_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hTransition]
  simp_rw [List.sum_map_mul_left]
  rw [group_list_weights (weightedStates parent) states allStates
    (fun a => ((weightedStates child).map fun b => b.2 * factor a b.1).sum)]
  apply Finset.sum_congr rfl
  intro a _
  rw [group_list_weights (weightedStates child) states allStates (factor a),Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

end SuccessorPartitions
