import HeightCount.Core

namespace HeightCountChallenge
open HeightCount Polynomial

theorem gen_succ (h : ℕ) (x : P) :
    gen (h+1) x = x + half * gen h x ^ 2 + half * gen h (x^2) := by
  exact HeightCount.gen_succ h x

theorem history_identity (h : ℕ) (ws : List ℕ) (x : P) :
    ((histories h ws).map (finish x)).sum = value h x ws := by
  exact HeightCount.history_identity h ws x

theorem closed_count (h n : ℕ) :
    (gen h X).coeff n =
      ((histories h [1]).map fun t =>
        if n = t.1 + t.2.1.sum then t.2.2 else 0).sum := by
  exact HeightCount.closed_count h n

end HeightCountChallenge
