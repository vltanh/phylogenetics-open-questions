module

public import RankedDLT.Defs
import Mathlib.Tactic

public section

namespace RankedDLT

variable {Node Candidate Family Scenario : Type*}

theorem vertical_time (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node))
    (ok : ∀ m ∈ moves, legal rank parent m) {u v : Vertex Node}
    (edge : Vertical rank parent moves u v) :
    time rank u < time rank v := by
  cases edge with
  | original b growing => simp only [time]; omega
  | enter m side member =>
      have below := (ok m member).2 side |>.1
      simp only [time, Move.endpoint]
      omega
  | leave m side member =>
      have above := (ok m member).2 side |>.2
      simp only [time, Move.endpoint]
      omega
  | between m n side side' hm hn branch order =>
      simp only [time, Move.endpoint]
      omega

theorem transfer_timestamps (rank : Node → ℕ) (moves : Finset (Move Node))
    (free : distinctSlots moves) :
    (∀ m ∈ moves, m.endpoint true ≠ m.endpoint false ∧
      time rank (m.endpoint true) = time rank (m.endpoint false)) ∧
    (∀ a ∈ moves, ∀ b ∈ moves, a ≠ b →
      (∀ side side', a.endpoint side ≠ b.endpoint side') ∧
      time rank (a.endpoint true) ≠ time rank (b.endpoint true)) := by
  refine ⟨fun m hm => ⟨by simp [Move.endpoint], rfl⟩, ?_⟩
  intro a ha b hb hne
  have slots : a.slot ≠ b.slot := fun h => hne (free a ha b hb h)
  refine ⟨?_, ?_⟩
  · intro side side'
    simp only [Move.endpoint, ne_eq, Vertex.endpoint.injEq]
    exact fun h => slots h.1
  · simp only [Move.endpoint, time]
    omega

theorem ranked_acyclic (rank : Node → ℕ) (parent : Node → Node) (moves : Finset (Move Node))
    (ok : ∀ m ∈ moves, legal rank parent m) (root : Vertex Node) :
    ¬ Relation.TransGen (SpeciesArc rank parent moves) root root := by
  have horizontal_time {u v : Vertex Node} (edge : Horizontal moves u v) :
      time rank u = time rank v := by
    rcases edge with ⟨m, hm, rfl, rfl⟩
    rfl
  have no_two_horizontal {a b c : Vertex Node} (first : Horizontal moves a b)
      (second : Horizontal moves b c) : False := by
    rcases first with ⟨m, hm, ha, hb⟩
    rcases second with ⟨n, hn, hb', hc⟩
    simpa [Move.endpoint] using hb.symm.trans hb'
  have path {a b : Vertex Node} (arcs : Relation.TransGen (SpeciesArc rank parent moves) a b) :
      time rank a < time rank b ∨ Horizontal moves a b := by
    induction arcs with
    | single edge =>
        exact edge.imp (vertical_time rank parent moves ok) id
    | tail prev edge ih =>
        rcases ih with strict | equal <;> rcases edge with vertical | horizontal
        · exact Or.inl (strict.trans (vertical_time rank parent moves ok vertical))
        · exact Or.inl (strict.trans_le (horizontal_time horizontal).le)
        · exact Or.inl ((horizontal_time equal).le.trans_lt (vertical_time rank parent moves ok vertical))
        · exact (no_two_horizontal equal horizontal).elim
  intro cycle
  rcases path cycle with strict | horizontal
  · exact (lt_irrefl _ strict)
  · exact no_two_horizontal horizontal horizontal

theorem best_among (score : Candidate → ℚ) (seed : Candidate) (scored : List Candidate) :
    bestAmong score seed scored ∈ seed :: scored ∧
      ∀ c ∈ seed :: scored, score (bestAmong score seed scored) ≤ score c := by
  induction scored generalizing seed with
  | nil => simp [bestAmong]
  | cons next rest ih =>
      simp only [bestAmong]
      split_ifs with step
      · rcases ih next with ⟨member, least⟩
        refine ⟨List.mem_cons_of_mem seed member, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (least _ List.mem_cons_self).trans step.le
        · exact least c hc
      · rcases ih seed with ⟨member, least⟩
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.mp member with hc | hm
          · rw [hc]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem seed (List.mem_cons_of_mem next hm)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact least _ List.mem_cons_self
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact (least _ List.mem_cons_self).trans (le_of_not_gt step)
            · exact least _ (List.mem_cons_of_mem seed hc)

theorem improve_nonworsening (score : Candidate → ℚ) (alternatives : Candidate → List Candidate)
    (rounds : ℕ) (start : Candidate) :
    score (improve score alternatives rounds start) ≤ score start := by
  induction rounds generalizing start with
  | zero => simp [improve]
  | succ rounds ih =>
      simp only [improve]
      split_ifs with step
      · exact (ih _).trans step.le
      · exact le_rfl

theorem per_family_optimal (families : Finset Family) (cost : Family → Scenario → ℚ)
    (allowed : Family → Scenario → Prop) (chosen : Family → Scenario)
    (valid : ∀ g ∈ families, allowed g (chosen g))
    (best : ∀ g ∈ families, ∀ s, allowed g s → cost g (chosen g) ≤ cost g s) :
    (∀ g ∈ families, allowed g (chosen g)) ∧
      ∀ other : Family → Scenario, (∀ g ∈ families, allowed g (other g)) →
        totalCost families cost chosen ≤ totalCost families cost other := by
  refine ⟨valid, fun other admissible => Finset.sum_le_sum ?_⟩
  exact fun g hg => best g hg (other g) (admissible g hg)

end RankedDLT
