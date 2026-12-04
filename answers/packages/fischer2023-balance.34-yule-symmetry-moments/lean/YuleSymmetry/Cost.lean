module

public import YuleSymmetry.Defs
import all YuleSymmetry.Defs

public section
namespace YuleSymmetry

private theorem split_visits (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, (n-1)) ≤ N^2 := by
  calc
    (∑ n ∈ Finset.Icc 1 N, (n-1)) ≤ ∑ _n ∈ Finset.Icc 1 N, N := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (Finset.mem_Icc.mp hn).2
      omega
    _ = N^2 := by simp [Nat.card_Icc, pow_two]

theorem weighted_visits_bound (j N : ℕ) : weightedVisits j N ≤ 2*(j+1)*N^2 := by
  induction N using Nat.strong_induction_on generalizing j with
  | ind N ih =>
      by_cases hN : N = 0
      · simp [weightedVisits, hN]
      · rw [weightedVisits]
        simp only [if_neg hN]
        have hhalf : N/2 < N := by omega
        have hsq : 4*(N/2)^2 ≤ N^2 := by
          have hm : 2*(N/2) ≤ N := by omega
          calc
            4*(N/2)^2 = (2*(N/2))^2 := by ring
            _ ≤ _ := Nat.pow_le_pow_left hm 2
        have htail : weightedVisits (j+1) (N/2) ≤ (j+1)*N^2 := by
          calc
            _ ≤ 2*(j+1+1)*(N/2)^2 := ih _ hhalf _
            _ ≤ (4*(j+1))*(N/2)^2 := Nat.mul_le_mul_right _ (by omega)
            _ = (j+1)*(4*(N/2)^2) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hsq
        have hroot := Nat.mul_le_mul_left (j+1) (split_visits N)
        nlinarith only [hroot, htail]

theorem costs (N : ℕ) : weightedVisits 0 N ≤ 3*N^2 := by
  have h := weighted_visits_bound 0 N
  nlinarith only [h]

end YuleSymmetry
