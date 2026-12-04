module
public import TripletQueries.Results
public import TripletQueries.Finite
public import TripletQueries.Cells
public section

namespace TripletQueriesChallenge
open TripletQueries

theorem five_positive : Positive (five false) :=
  TripletQueries.five_positive

theorem five_negative : Valid (five true) ∧ ¬ Positive (five true) :=
  TripletQueries.five_negative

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

theorem cross_block_cell_count {n : Nat} (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ U : Finset (Cell n), U.card = A.card * B.card * C.card ∧
      ∀ q ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, q.val = {a,b,c} :=
  TripletQueries.cross_block_cell_count A B C hAB hAC hBC

theorem cubic_decision_from_family (n : Nat)
    (family : ∃ (T : Table n) (U : Finset (Cell n)) (alt : Table n),
      Sensitive T U alt ∧ ((n - 2) / 3)^3 ≤ U.card) :
    ∃ T : Table n, Positive T ∧ ∀ (m : Nat) (A : Algorithm n m) (ε : ℝ),
      (0 ≤ ε ∧ ε < 1/2) →
      (∀ V : Table n, Valid V → ((Positive V → 1-ε ≤ accept A V) ∧ (¬Positive V → accept A V ≤ ε))) →
      (1-2*ε) * ((((n-2)/3)^3 : Nat) : ℝ) ≤ cost A T :=
  TripletQueries.cubic_decision_from_family n family

end TripletQueriesChallenge
