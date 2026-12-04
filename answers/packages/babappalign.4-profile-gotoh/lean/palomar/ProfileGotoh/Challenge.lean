import ProfileGotoh.Defs

open ProfileGotoh

namespace ProfileGotohChallenge

/-- Agreement with the profile–sequence score when the right column is a singleton. -/
theorem singleton_score {V : Type*} (f : V → V → ℝ)
    (count rows : ℕ) (meanA x : V) :
    columnScore f count rows 1 1 meanA x = confidence count rows * f meanA x := by
  sorry

/-- Table entries are exactly the maximal scores of paths with the indicated
prefix lengths and final move. None is equivalent to having no legal path there. -/
theorem affine_table_exact (s : Nat → Nat → ℝ) (g e : ℝ)
    (i j : Nat) (q : Move) :
    match table s g e i j q with
    | none => ¬ Nonempty (Path i j q)
    | some v => (∃ p : Path i j q, pathScore s g e p = v) ∧
        (∀ p : Path i j q, pathScore s g e p ≤ v) := by
  sorry

/-- The score-equality stopping condition certifies a true optimum. -/
theorem upper_path_certificate (s u : Nat → Nat → ℝ) (g e : ℝ)
    (bound : ∀ i j, s i j ≤ u i j) {m n : Nat} {q : Move} (p : Path m n q)
    (optimistic : ∀ (r : Move) (p' : Path m n r), pathScore u g e p' ≤ pathScore u g e p)
    (tight : pathScore s g e p = pathScore u g e p) :
    ∀ (r : Move) (p' : Path m n r), pathScore s g e p' ≤ pathScore s g e p := by
  sorry

/-- At the same state (3,2,diagonal), the two legal prefixes can have
different projected opening and extension charges for the next right move. -/
theorem projected_gap_witness (g e : ℝ) :
    witnessScore g e (pathMoves leftFirst ++ [.right]) -
      witnessScore g e (pathMoves leftFirst) = 2 * e + 2 * g ∧
    witnessScore g e (pathMoves diagFirst ++ [.right]) -
      witnessScore g e (pathMoves diagFirst) = e + 3 * g := by
  sorry

end ProfileGotohChallenge
