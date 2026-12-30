module

public import Bicomb.AllocationFair

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

theorem allocated_branching {a x : Labels} {l : List ℕ} (ha : a ⊆ x) (hl : l ∈ orders x) :
    branching x (allocate a l) ↔ 2 ≤ a.card ∧ 2 ≤ x.card - a.card := by
  have hr := allocated_represents hl a
  have hleft : (l.filter fun i => decide (i ∈ a)).toFinset = a := by
    ext i
    have he : i ∈ a → i ∈ l :=
      fun hi => List.mem_toFinset.mp ((mem_orders.mp hl).2.symm ▸ ha hi)
    simp [and_iff_right_of_imp he]
  have hlen : (l.filter fun i => decide (i ∈ a)).length = a.card :=
    (List.toFinset_card_of_nodup hr.1).symm.trans (congrArg Finset.card hleft)
  have hsize := hr.size
  rw [branching_iff hr, hlen]
  omega

theorem allocated_branch_mass {a x : Labels} (hx : x.Nonempty) (ha : a ⊆ x) :
    bMass (allocatedLaw a) x = if 2 ≤ a.card ∧ 2 ≤ x.card - a.card then 1 else 0 := by
  have he : ∀ h, allocatedLaw a x h ≠ 0 →
      (branching x h ↔ 2 ≤ a.card ∧ 2 ≤ x.card - a.card) := by
    intro h hh
    obtain ⟨l, hl, rfl⟩ := uniformMass_mem
      (show uniformMass (orders x) (fun l => allocate a l = h) ≠ 0 from hh)
    exact allocated_branching ha hl
  by_cases hb : 2 ≤ a.card ∧ 2 ≤ x.card - a.card
  · rw [ite_eq_left hb, ← (allocated_probability a x hx).2.2]
    unfold bMass mass
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : allocatedLaw a x h = 0
    · simp [hh]
    · simp [(he h hh).mpr hb]
  · rw [ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hh : allocatedLaw a x h = 0
    · simp [hh]
    · simp [mt (he h hh).mp hb]

theorem comb_branch_mass (x : Labels) : bMass combLaw x = 0 := by
  by_cases hx : x.Nonempty
  · apply Finset.sum_eq_zero
    intro h _
    by_cases hh : combLaw x h = 0
    · simp [hh]
    obtain ⟨l, hl, rfl⟩ := uniformMass_mem
      (show uniformMass (orders x) (fun l => comb l = h) ≠ 0 from hh)
    have hne : l ≠ [] := List.length_pos_iff.mp (by rw [order_length hl]; exact Finset.card_pos.mpr hx)
    have hr := Represents.of_comb (mem_orders.mp hl).1 (mem_orders.mp hl).2 hne
    simp [branching_iff hr]
  · exact small_root _ (by simp [Finset.not_nonempty_iff_eq_empty.mp hx])

/-- Sum the binomial masses of allocations with both arms nonsingleton. -/
theorem fair_branch_mass {x : Labels} (hx : x.Nonempty) :
    bMass fairAllocation x =
      (∑ i ∈ Finset.range (x.card + 1), x.card.choose i •
        (if 2 ≤ i ∧ 2 ≤ x.card - i then (1 : ℝ) else 0)) / 2 ^ x.card := by
  rw [bMass, fair_mass, ← Finset.sum_powerset_apply_card
    (fun i => if 2 ≤ i ∧ 2 ≤ x.card - i then (1 : ℝ) else 0)]
  apply congrArg (· / (2 ^ x.card : ℝ))
  exact Finset.sum_congr rfl (fun _ ha => allocated_branch_mass hx (Finset.mem_powerset.mp ha))

theorem fair_branch_four : bMass fairAllocation (Finset.range 4) = 3/8 := by
  rw [fair_branch_mass (by simp)]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem fair_branch_six : bMass fairAllocation (Finset.range 6) = 25/32 := by
  rw [fair_branch_mass (by simp)]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Bicomb
