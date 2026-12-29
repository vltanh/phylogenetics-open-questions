module

public import SparseBirooted.CostDefs
public import SparseBirooted.Recurrence

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- `thm:table` Ordered choices of subset and left part have total size three to the number of labels. -/
theorem split_count (S : Finset α) : splitCount S = 3 ^ S.card := by
  unfold splitCount
  simp only [Finset.card_powerset]
  rw [Finset.sum_powerset_apply_card (fun n => 2 ^ n : Nat → Nat)]
  simpa only [nsmul_eq_mul', one_pow, mul_one] using (add_pow (2 : Nat) 1 S.card).symm

/-- `thm:table` Slack limits the number of candidate splits. -/
theorem kernel_work [DecidableEq α] (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    splitCount (coreTaxa L Q x y).toFinset ≤ 3 ^ (slack L Q x y + 2) := by
  rw [split_count, coreTaxa, List.toFinset_card_of_nodup (g.nodup.filter _)]
  exact Nat.pow_le_pow_right (by decide) (kernel_size L Q x y g).1

end SparseBirooted
