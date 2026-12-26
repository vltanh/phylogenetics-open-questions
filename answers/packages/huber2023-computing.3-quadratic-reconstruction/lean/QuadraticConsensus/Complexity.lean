import QuadraticConsensus.Completion

open scoped BigOperators
namespace QuadraticConsensus
variable {n m : ℕ}

/-- Exact number of assignment operations last[y] := p in the scan. -/
def pointerWrites (d : Data n m) : ℕ := ∑ p : Fin m, (d.S p).card

/-- The size parameter charged by the phase-by-phase algorithm analysis. -/
def reconstructionBudget (n m : ℕ) : ℕ := m*n + m + n

/-- The original O(t*n^2) encoding/filtering term plus the replacement budget. -/
def consensusBudget (t n m : ℕ) : ℕ := t*n*n + reconstructionBudget n m

theorem pointer_writes_bound (d : Data n m) : pointerWrites d ≤ m*n := by
  unfold pointerWrites
  calc
    ∑ p : Fin m, (d.S p).card ≤ ∑ _p : Fin m, n := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [Fintype.card_fin] using Finset.card_le_univ (d.S p)
    _ = m*n := by simp

/-- The source's Lemma 21 gives m <= 3*n-2; its weaker consequence suffices.
    That credited pre-existing graph-size theorem is not reproved here. -/
theorem quadratic_budget (hn : 1 ≤ n) (hm : m ≤ 3*n) :
    reconstructionBudget n m ≤ 7*n*n := by
  unfold reconstructionBudget
  have hmn : m*n ≤ (3*n)*n := Nat.mul_le_mul_right n hm
  have hn2 : n ≤ n*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hn
  nlinarith

theorem consensus_budget_bound {t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hm : m ≤ 3*n) : consensusBudget t n m ≤ 8*t*n*n := by
  have hq := quadratic_budget hn hm
  have htt : n*n ≤ t*n*n := by
    simpa only [Nat.one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (n*n) ht
  unfold consensusBudget
  nlinarith

end QuadraticConsensus
