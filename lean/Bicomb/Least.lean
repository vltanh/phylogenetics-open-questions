module

public import Bicomb.LeastFactor

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x a c : Labels} {h : Hierarchy}

private theorem singleton_least (hb : Binary x h) (ha : 2 ≤ a.card) (hac : a ⊆ c)
    {i : ℕ} (hi : i ∈ a) (hc : c ∈ h) (he : c.erase i ∈ h) : leastOf a c h := by
  refine ⟨hc, hac, ?_⟩
  intro v hv hav
  rcases Growth.laminar hb he hv with h₁ | h₂ | hd
  · rw [← Finset.insert_erase (hac hi)]
    exact Finset.insert_subset (hav hi) h₁
  · exact (Finset.notMem_erase i c (h₂ (hav hi))).elim
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]; omega : 0 < (a.erase i).card)
    obtain ⟨hji, hja⟩ := Finset.mem_erase.mp hj
    exact (Finset.disjoint_left.mp hd (Finset.mem_erase.mpr ⟨hji, hac hja⟩) (hav hja)).elim

private theorem least_branch_mass (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (ha : 2 ≤ a.card) (hac : a ⊆ c) (hc : 3 ≤ c.card) (f : Hierarchy → Prop) :
    mass p x (fun h => (branchAt c h ∧ leastOf a c h) ∧ f h) =
      mass p x (fun h => leastOf a c h ∧ f h) -
      ∑ i ∈ a, mass p x (fun h => (c ∈ h ∧ c.erase i ∈ h) ∧ f h) := by
  unfold mass
  rw [Finset.sum_comm (s := a), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases he : ∃ i ∈ a, c ∈ h ∧ c.erase i ∈ h
    · obtain ⟨i, hi, hm, hi'⟩ := he
      have hn : ¬ branchAt c h := fun h' => h'.2 i (hac hi) hi'
      have hl := singleton_least hb ha hac hi hm hi'
      rw [Finset.sum_eq_single_of_mem i hi (by
        intro j hj hji
        have hj' : c.erase j ∉ h := fun h' =>
          hji (erase_unique hb hm hc (hac hj) (hac hi) h' hi')
        simp [hj'])]
      simp [hn, hl, hm, hi']
    · rw [Finset.sum_eq_zero (by
        intro i hi
        have hn : ¬ (c ∈ h ∧ c.erase i ∈ h) := fun hm => he ⟨i, hi, hm⟩
        simp [hn])]
      by_cases hl : leastOf a c h
      · have ht : branchAt c h := ⟨hl.1, fun i hi hi' =>
          he ⟨i, leastOf_singleton hl hi hi', hl.1, hi'⟩⟩
        simp [hl, ht]
      · simp [hl]
  · simp [(hp _ hx).2.1 _ hb]

/-- Specifying that the least clade of a group has no singleton child still leaves
the law on the complement unchanged. -/
theorem least_branch_factor (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (ha : 2 ≤ a.card) (hcx : c ⊂ x) (hc : 3 ≤ c.card)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (branchAt c h ∧ leastOf a c h) ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => branchAt c h ∧ leastOf a c h) * mass p (x \ c) f := by
  by_cases hac : a ⊆ c
  · have hn : a.Nonempty := Finset.card_pos.mp (by omega)
    have hx := hn.mono (hac.trans hcx.1)
    have e := least_branch_mass hp hx ha hac hc (fun _ => True)
    simp only [and_true] at e
    rw [least_branch_mass hp hx ha hac hc (fun h => f (restrictTree h (x \ c))),
      least_factor hp hsam hg hn hcx f, e, sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => sister_factor hp hsam hg hcx (hac hi) (by omega) f
  · have hn (h : Hierarchy) : ¬ leastOf a c h := fun he => hac he.2.1
    simp [mass, hn]

theorem leastBranch_factor (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (hcx : c ⊂ x) (f : Hierarchy → Prop) :
    mass p x (fun h => leastBranch x c h ∧ f (restrictTree h (x \ c))) =
      mass p x (leastBranch x c) * mass p (x \ c) f := by
  by_cases hn : 4 ≤ c.card
  · unfold leastBranch
    simpa only [hcx, hn, true_and] using
      least_branch_factor hp hsam hg (a := {0,2}) (by decide) hcx (by omega) f
  · simp [mass, leastBranch, hn]

end Bicomb
