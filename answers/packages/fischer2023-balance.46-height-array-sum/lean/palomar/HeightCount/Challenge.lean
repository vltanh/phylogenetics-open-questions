import HeightCount.Defs

namespace HeightCountChallenge
open HeightCount Polynomial

theorem gen_succ (h : ℕ) (x : P) :
    gen (h+1) x = x + half * gen h x ^ 2 + half * gen h (x^2) := by
  sorry

theorem history_identity (h : ℕ) (ws : List ℕ) (x : P) :
    ((histories h ws).map (finish x)).sum = value h x ws := by
  sorry

theorem closed_count (h n : ℕ) :
    (gen h X).coeff n =
      ((histories h [1]).map fun t =>
        if n = t.1 + t.2.1.sum then t.2.2 else 0).sum := by
  sorry

end HeightCountChallenge
