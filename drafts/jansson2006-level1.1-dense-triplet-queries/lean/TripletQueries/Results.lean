module
public import TripletQueries.Defs
public section

namespace TripletQueries

theorem five_positive : Positive (five false) := by
  sorry

theorem five_negative : Valid (five true) ∧ ¬ Positive (five true) := by
  sorry

theorem sensitive_family (n : Nat) (hn : 5 ≤ n) :
    ∃ (T : Table n) (U : Finset (Cell n)) (alt : Table n),
      Sensitive T U alt ∧ ((n - 2) / 3)^3 ≤ U.card := by
  sorry

theorem same_transcript {n : Nat} (P : Program n) (T : Table n)
    (q : Cell n) (v : Fin n) (h : q ∉ (run T P).2) :
    run (edit T q v) P = run T P := by
  sorry

theorem promised_query_bound {n m : Nat} (A : Algorithm n m) (T alt : Table n)
    (U : Finset (Cell n)) (hs : Sensitive T U alt) (ε : ℝ)
    (he : 0 ≤ ε ∧ ε < 1/2) (hp : 1-ε ≤ accept A T)
    (hm : ∀ q ∈ U, accept A (edit T q (alt q)) ≤ ε) :
    (1-2*ε) * (U.card : ℝ) ≤ cost A T := by
  sorry

theorem cubic_decision (n : Nat) (hn : 5 ≤ n) :
    ∃ T : Table n, Positive T ∧ ∀ (m : Nat) (A : Algorithm n m) (ε : ℝ),
      (0 ≤ ε ∧ ε < 1/2) →
      (∀ V : Table n, Valid V → ((Positive V → 1-ε ≤ accept A V) ∧ (¬Positive V → accept A V ≤ ε))) →
      (1-2*ε) * ((((n-2)/3)^3 : Nat) : ℝ) ≤ cost A T := by
  sorry

end TripletQueries
