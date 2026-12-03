module
public import CherryExtrema.Defs
@[expose] public section
namespace CherryExtrema

/-- Source Proposition 7. Repetitions and equal child sizes use unordered pairs. -/
theorem source_cherry (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    cherryCount a b = if a = b then W a * (W a + 1) / 2 else W a * W b := by
  sorry

/-- Theorem 1. Complete bound and equality classification, including all small sizes. -/
theorem cherry_extremum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    cherryCount a b ≤ W (a+b-1) ∧
    (cherryCount a b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := by
  sorry

/-- Theorem 2. Sharp multiplicative inequality by a recoverable graft. -/
theorem graft_inequality (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    W a * W b ≤ W (a+b-1) ∧
    (W a * W b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := by
  sorry

/-- Theorem 3. Every valid assignment on every fully binary skeleton. -/
theorem skeleton_extremum (p : Skeleton) (hp : valid p) :
    (realizations p).card ≤ W ((counts p).sum - (counts p).length + 1) ∧
    ((realizations p).card = W ((counts p).sum - (counts p).length + 1) ↔ optimalWeights p) := by
  sorry

/-- Theorem 3, attainment on the same unweighted shape for every sample size. -/
theorem attained (p : Skeleton) (n : ℕ) (hn : (counts p).length ≤ n) :
    ∃ q : Skeleton, sameSkeleton p q ∧ valid q ∧ (counts q).sum = n ∧
      (realizations q).card = W (n - (counts p).length + 1) := by
  sorry

end CherryExtrema
