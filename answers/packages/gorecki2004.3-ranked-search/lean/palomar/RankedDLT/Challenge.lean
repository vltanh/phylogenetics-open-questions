module
public import RankedDLT.Defs
public section

namespace RankedDLTChallenge
open RankedDLT

variable {Node Candidate Family Scenario : Type*}

theorem vertical_time (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node))
    (ok : ∀ m ∈ moves, legal rank parent m) {u v : Vertex Node}
    (edge : Vertical rank parent moves u v) :
    time rank u < time rank v := by
  sorry

theorem transfer_timestamps (rank : Node → ℕ) (moves : Finset (Move Node))
    (free : distinctSlots moves) :
    (∀ m ∈ moves, m.endpoint true ≠ m.endpoint false ∧
      time rank (m.endpoint true) = time rank (m.endpoint false)) ∧
    (∀ a ∈ moves, ∀ b ∈ moves, a ≠ b →
      (∀ side side', a.endpoint side ≠ b.endpoint side') ∧
      time rank (a.endpoint true) ≠ time rank (b.endpoint true)) := by
  sorry

theorem ranked_acyclic (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node))
    (ok : ∀ m ∈ moves, legal rank parent m) (root : Vertex Node) :
    ¬ Relation.TransGen (SpeciesArc rank parent moves) root root := by
  sorry

theorem best_among (score : Candidate → ℚ) (seed : Candidate) (scored : List Candidate) :
    bestAmong score seed scored ∈ seed :: scored ∧
      ∀ c ∈ seed :: scored, score (bestAmong score seed scored) ≤ score c := by
  sorry

theorem improve_nonworsening (score : Candidate → ℚ) (alternatives : Candidate → List Candidate)
    (rounds : ℕ) (start : Candidate) :
    score (improve score alternatives rounds start) ≤ score start := by
  sorry

theorem per_family_optimal (families : Finset Family) (cost : Family → Scenario → ℚ)
    (allowed : Family → Scenario → Prop) (chosen : Family → Scenario)
    (valid : ∀ g ∈ families, allowed g (chosen g))
    (best : ∀ g ∈ families, ∀ s, allowed g s → cost g (chosen g) ≤ cost g s) :
    (∀ g ∈ families, allowed g (chosen g)) ∧
      ∀ other : Family → Scenario, (∀ g ∈ families, allowed g (other g)) →
        totalCost families cost chosen ≤ totalCost families cost other := by
  sorry

end RankedDLTChallenge
