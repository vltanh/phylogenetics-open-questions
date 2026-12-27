module

public import VoteWeights.Defs

@[expose] public section

namespace VoteWeights

theorem strict_pair (v : Fin 2 → Vote) :
    (eligibleVotes v < 2 * yesVotes v ↔ 0 < yesVotes v ∧ yesVotes v = eligibleVotes v) := by
  have sub : yesVotes v ≤ eligibleVotes v := by
    apply Finset.card_le_card
    intro i h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    simp [h]
  have le : eligibleVotes v ≤ 2 := by
    simpa [eligibleVotes] using Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i => v i ≠ Vote.abstain)
  omega

theorem strict_mask {m r : ℕ} (fragment : Fin m → Option (Fin r)) (x y : Fin 2 × Fin m) :
    let second := if fragment x.2 = none ∨ fragment y.2 = none then Vote.abstain
      else if x.1 = y.1 ∧ fragment x.2 = fragment y.2 then Vote.yes else Vote.no
    let v := ![Vote.yes, second]
    (eligibleVotes v < 2 * yesVotes v ↔ permitted fragment x y) ∧
      ((0 < yesVotes v ∧ yesVotes v = eligibleVotes v) ↔ permitted fragment x y) := by
  intro second v
  rw [← strict_pair, and_self]
  by_cases h : fragment x.2 = none ∨ fragment y.2 = none
  · have hp : permitted fragment x y := by unfold permitted; tauto
    rw [iff_true_intro hp, iff_true]
    simp only [v, second, ite_eq_left h]
    decide
  by_cases t : x.1 = y.1 ∧ fragment x.2 = fragment y.2
  · have hp : permitted fragment x y := Or.inr (Or.inr t)
    rw [iff_true_intro hp, iff_true]
    simp only [v, second, ite_eq_right h, ite_eq_left t]
    decide
  · have hp : ¬ permitted fragment x y := by unfold permitted; tauto
    rw [iff_false_intro hp, iff_false]
    simp only [v, second, ite_eq_right h, ite_eq_right t]
    decide

end VoteWeights
