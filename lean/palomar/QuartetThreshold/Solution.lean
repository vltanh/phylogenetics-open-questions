module
public import QuartetThreshold.Model

@[expose] public noncomputable section

namespace QuartetThresholdChallenge
open QuartetThreshold

theorem cap_covers (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ n) :
    budget n k ≤ cap n := by
  unfold budget cap
  omega

theorem exhaustive_correct (n b : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q b (exhaustive q b) := by
  sorry

theorem search_correct (solver : (n : ℕ) → Table n → Option Graph)
    (hWYL : WuYouLin24 solver) (n k : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q (budget n k) (solve solver n k q) := by
  sorry

theorem fpt_envelope (n k : ℕ) :
    branchEnvelope n k ≤ (1+2^(4*k^2)*(k+1)^5)*(n+1)^20 := by
  sorry

end QuartetThresholdChallenge
