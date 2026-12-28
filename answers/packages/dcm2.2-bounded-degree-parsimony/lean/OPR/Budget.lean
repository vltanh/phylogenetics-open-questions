import OPR.Reduction

/-! # The reduction preserves every excess budget

The score identity gives an exact optimization correspondence with the number
of unsatisfied clauses, not just a reduction for satisfiability at zero excess.
-/

namespace OPR

/-- The number of clauses falsified by an ordinary Boolean assignment. -/
def booleanUnsatisfied (vars : List α) (cs : List (Clause α)) (a : α → Bool) : Nat :=
  (cs.map (fun c => if clauseTrue vars c a then 0 else 1)).sum

theorem boolean_unsatisfied_modes (vars : List α) (cs : List (Clause α))
    (a : α → Bool) :
    unsatisfied vars cs (booleanModes a) = booleanUnsatisfied vars cs a := by
  simp only [unsatisfied, booleanUnsatisfied, boolean_satisfies]

/-- Replacing all neutral resolutions by false preserves each already
satisfied clause, so it cannot increase the number of unsatisfied clauses. -/
theorem complete_unsatisfied_le (vars : List α) (cs : List (Clause α))
    (ρ : α → Mode) :
    booleanUnsatisfied vars cs (complete ρ) ≤ unsatisfied vars cs ρ := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
      have hc : (if clauseTrue vars c (complete ρ) then 0 else 1) ≤
          (if satisfies vars c ρ then 0 else 1) := by
        cases hs : satisfies vars c ρ with
        | false => cases clauseTrue vars c (complete ρ) <;> decide
        | true => simp [complete_preserves vars c ρ hs]
      simp only [booleanUnsatisfied, unsatisfied, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Boolean completion never increases the total parsimony score. -/
theorem completion_score_le (vars : List α) (cs : List (Clause α))
    (ρ : α → Mode) :
    profileScore vars cs (booleanModes (complete ρ)) ≤ profileScore vars cs ρ := by
  rw [profile_score, profile_score, boolean_unsatisfied_modes]
  exact Nat.add_le_add_left (complete_unsatisfied_le vars cs ρ) _

/-- Exact preservation of every optimization budget above the explicit
baseline. Both transformations of witnesses are constructive. -/
theorem excess_budget_iff (vars : List α) (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
    (∃ ρ : α → Mode, profileScore vars cs ρ ≤ profileBase vars cs + budget) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨booleanModes a, ?_⟩
    rw [profile_score, boolean_unsatisfied_modes]
    exact Nat.add_le_add_left ha _
  · rintro ⟨ρ, hρ⟩
    refine ⟨complete ρ, ?_⟩
    have h := complete_unsatisfied_le vars cs ρ
    rw [profile_score] at hρ
    omega

end OPR
