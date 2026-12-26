import Mathlib

/-!
The exact arithmetic gap between the 2019 reconstruction threshold and
an explicit linear-excess counterexample. These are unrestricted natural
number inequalities. The independent counterexample is imported in Main.
-/
namespace IntermediateExcess

/-- The 2019 lower-excess bound from Erdős--van Iersel--Jones. -/
def formerThreshold (r : ℕ) : ℕ := 2^(r-1)*(r-1)-2*r

/-- The exact excess of the linear CFI family from upstream PR #466. -/
def linearExcess (r : ℕ) : ℕ := 4*r-10

/-- A simple exponential bound, valid from four leaves onwards. -/
theorem pow_ge_two_mul (r : ℕ) (hr : 4 ≤ r) : 2*r ≤ 2^(r-1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hs : ((n+1)-1) = (n-1)+1 := by omega
      rw [hs,pow_succ]
      omega

/-- The new examples lie strictly *inside* the gap in the 2019 question,
not at either endpoint. This is an all-size statement. -/
theorem strict_excess_window (r : ℕ) (hr : 4 ≤ r) :
    3 < linearExcess r ∧ linearExcess r < formerThreshold r := by
  have hp : 2*r ≤ 2^(r-1) := pow_ge_two_mul r hr
  have hfactor : 3 ≤ r-1 := by omega
  have hprod : (2*r)*(r-1) ≤ 2^(r-1)*(r-1) :=
    Nat.mul_le_mul_right (r-1) hp
  have hbase : (2*r)*3 ≤ (2*r)*(r-1) :=
    Nat.mul_le_mul_left (2*r) hfactor
  unfold linearExcess formerThreshold
  constructor <;> omega

end IntermediateExcess
