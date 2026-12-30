module

public import MigrationCounts.Allocation
public import MigrationCounts.Routing

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

theorem join_tally (xs : List (Tag Bool)) :
    tally (xs.map fun i => (false,i.2)) =
    daughters 0 0 (tally xs (true,false) + tally xs (false,false))
      (tally xs (true,true) + tally xs (false,true)) := by
  induction xs with
  | nil => funext ⟨d,b⟩; cases d <;> cases b <;> simp [tally, daughters]
  | cons i xs ih =>
    rw [List.map_cons, tally_cons, tally_cons, ih]
    rcases i with ⟨s,t⟩
    funext ⟨d,b⟩
    cases d <;> cases b <;> cases s <;> cases t <;> simp [daughters, gain] <;> omega

theorem daughters_send (a b g r : ℕ) :
    send (fun _ => false) (daughters a b g r) = daughters 0 0 (a+g) (b+r) := by
  rw [send, join_tally, tally_items]
  rfl

theorem daughters_multiplicity (a b g r : ℕ) :
    (multiplicity (daughters a b g r) : ℝ) = ways a b * ways g r := by
  simp [multiplicity, daughters, ways]

theorem snapp_join (f : Payoff Bool) (a b g r : ℕ) :
    readout (route (joinParents fun _ => false) f) (daughters a b g r) =
    ways a b * ways g r / ways (a+g) (b+r) * readout f (daughters 0 0 (a+g) (b+r)) := by
  have hp : 0 < ways (a+g) (b+r) := by
    unfold ways
    exact_mod_cast Nat.choose_pos (by omega : b+r ≤ a+g+(b+r))
  have hz : ways 0 0 = 1 := by simp [ways]
  rw [readout, readout, join_exact, daughters_send, daughters_multiplicity,
    daughters_multiplicity, hz, one_mul]
  field_simp

end MigrationCounts
