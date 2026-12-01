module
public import TripletQueries.Results
public section

namespace TripletQueriesChallenge
open TripletQueries

theorem five_positive : Positive (five false) :=
  TripletQueries.five_positive

theorem five_negative : Valid (five true) ∧ ¬ Positive (five true) :=
  TripletQueries.five_negative

theorem sensitive_family (n : Nat) (hn : 5 ≤ n) :
    ∃ (T : Table n) (U : Finset (Cell n)) (alt : Table n),
      Sensitive T U alt ∧ ((n - 2) / 3)^3 ≤ U.card :=
  TripletQueries.sensitive_family n hn

theorem same_transcript {n : Nat} (P : Program n) (T : Table n)
    (q : Cell n) (v : Fin n) (h : q ∉ (run T P).2) :
    run (edit T q v) P = run T P :=
  TripletQueries.same_transcript P T q v h

theorem promised_query_bound {n m : Nat} (A : Algorithm n m) (T alt : Table n)
    (U : Finset (Cell n)) (hs : Sensitive T U alt) (ε : ℝ)
    (he : 0 ≤ ε ∧ ε < 1/2) (hp : 1-ε ≤ accept A T)
    (hm : ∀ q ∈ U, accept A (edit T q (alt q)) ≤ ε) :
    (1-2*ε) * (U.card : ℝ) ≤ cost A T :=
  TripletQueries.promised_query_bound A T alt U hs ε he hp hm

theorem cubic_decision (n : Nat) (hn : 5 ≤ n) :
    ∃ T : Table n, Positive T ∧ ∀ (m : Nat) (A : Algorithm n m) (ε : ℝ),
      (0 ≤ ε ∧ ε < 1/2) →
      (∀ V : Table n, Valid V → ((Positive V → 1-ε ≤ accept A V) ∧ (¬Positive V → accept A V ≤ ε))) →
      (1-2*ε) * ((((n-2)/3)^3 : Nat) : ℝ) ≤ cost A T :=
  TripletQueries.cubic_decision n hn

end TripletQueriesChallenge
