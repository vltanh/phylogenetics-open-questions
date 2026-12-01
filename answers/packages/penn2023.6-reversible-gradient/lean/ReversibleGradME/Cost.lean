import ReversibleGradME.Defs

namespace ReversibleGradME

theorem leaf_count (k : ℕ) : Fintype.card (Ix k) = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change Fintype.card (Option (Ix k)) = k + 1 + 2
      rw [Fintype.card_option, ih]

theorem pair_visits_exact (k : ℕ) : pairVisits k = (k + 2).choose 3 := by
  induction k with
  | zero => norm_num [pairVisits, Nat.choose]
  | succ k ih =>
      rw [pairVisits, ih]
      have h := Nat.choose_succ_succ' (k + 2) 2
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm

theorem row_visits_exact (k : ℕ) : rowVisits k + 1 = (k + 2).choose 2 := by
  induction k with
  | zero => norm_num [rowVisits, Nat.choose]
  | succ k ih =>
      rw [rowVisits]
      have h : (k + 1 + 2).choose 2 = k + 2 + (k + 2).choose 2 := by
        simpa only [Nat.choose_one_right, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using Nat.choose_succ_succ' (k + 2) 1
      omega

theorem dense_storage_bound (n : ℕ) (hn : 2 ≤ n) :
    3 * n ^ 2 + 2 * n ≤ 4 * n ^ 2 := by
  nlinarith

end ReversibleGradME
