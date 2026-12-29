import Solution

namespace CollessCounts
open Finset

private def onesFuel : ℕ → ℕ → ℕ
  | 0,_ => 0
  | f+1,n => onesFuel f (n/2) + n%2

private theorem onesFuel_correct (fuel n : ℕ) (enough : n≤fuel) : onesFuel fuel n = ones n := by
  induction fuel generalizing n with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact ones_zero.symm
  | succ f ih =>
    rw [onesFuel,ih _ (by omega)]
    by_cases z : n=0
    · simp [z]
    · conv_rhs => rw [ones, dif_neg z]

private def evalTotal (n : ℕ) := ∑ i ∈ range n, onesFuel i i

private theorem evalTotal_eq (n : ℕ) : evalTotal n = digitTotal n := by
  simp [evalTotal, digitTotal, onesFuel_correct]

/-- Executable table, independently linked to the cardinality of unordered placements. -/
def countAt : ℕ → ℕ → ℕ
  | 0,s => if s≤1 then 1 else 0
  | h+1,s => (∑ a ∈ range ((s+1)/2),
      if evalTotal a + evalTotal (s-a) + a = evalTotal s then countAt h a * countAt h (s-a) else 0) +
      if s%2=0 then (countAt h (s/2)+1).choose 2 else 0

theorem countAt_correct (h s : ℕ) : countAt h s = slotCount h s := by
  induction h generalizing s with
  | zero => exact (slotCount_base s).symm
  | succ h ih => simp only [countAt,slotCount_step,evalTotal_eq,acceptedSplit,ih]

def integerCoefficient (s j : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), ((-1:ℤ)^(j-i)*j.choose i) * (countAt i s)

theorem integerCoefficient_correct (s j : ℕ) : (integerCoefficient s j : ℚ)=markCoefficient s j := by
  rw [markCoefficient_eq]
  simp [integerCoefficient,coefficient,slotSeq,countAt_correct,zsmul_eq_mul]

def coefficientsAt (s : ℕ) : List ℤ := (List.range s).map (integerCoefficient s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem first_six_coefficients : (List.range 6).map (fun j => coefficientsAt (j+1)) =
    [[1],[0,1],[0,0,1],[0,0,1,1],[0,0,0,3,4],[0,0,0,3,9,7]] := by decide +kernel

end CollessCounts
