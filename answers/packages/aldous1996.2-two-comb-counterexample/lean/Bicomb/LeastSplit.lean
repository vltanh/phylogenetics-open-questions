module

public import Bicomb.LeastSplitTree
public import Bicomb.Singleton

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x a c : Labels} {p : Law}

/-- For a clade c, either a spans c or there is a unique child of c containing a. -/
theorem least_split_sum (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (ha : a.Nonempty) (hac : a ⊂ c) (f : Hierarchy → Prop) :
    mass p x (fun h => c ∈ h ∧ f h) - mass p x (fun h => leastOf a c h ∧ f h) =
      ∑ u ∈ Finset.Ico a c, mass p x (fun h => (c ∈ h ∧ u ∈ h ∧ c \ u ∈ h) ∧ f h) := by
  unfold mass
  rw [Finset.sum_comm (s := Finset.Ico a c), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases he : c ∈ h ∧ ¬ leastOf a c h
    · obtain ⟨u, hu, _, h₁, h₂⟩ := (LeastSplit.child_iff hb ha hac).mp he
      rw [Finset.sum_eq_single_of_mem u hu (by
        intro d hd hne
        have hn : ¬ (c ∈ h ∧ d ∈ h ∧ c \ d ∈ h) := fun hm =>
          hne (LeastSplit.child_unique hb ha hu hd h₁ h₂ hm.2.1 hm.2.2)
        simp [hn])]
      simp [he.1, he.2, h₁, h₂]
    · rw [Finset.sum_eq_zero (by
        intro u hu
        have hn : ¬ (c ∈ h ∧ u ∈ h ∧ c \ u ∈ h) :=
          fun hm => he ((LeastSplit.child_iff hb ha hac).mpr ⟨u, hu, hm⟩)
        simp [hn])]
      by_cases hc : c ∈ h
      · have hl : leastOf a c h := by_contra fun hn => he ⟨hc, hn⟩
        simp [hc, hl]
      · have hl : ¬ leastOf a c h := fun hl => hc hl.1
        simp [hc, hl]
  · simp [(hp _ hx).2.1 h hb]

/-- Group elimination is preserved when the two child label sets of the deleted clade
are prescribed. No Markov branching property is imposed. -/
theorem split_factor (hp : ProbabilityLaw p) (hg : AllElimination p)
    (hcx : c ⊂ x) (ha : a.Nonempty) (hac : a ⊂ c)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h ∧ a ∈ h ∧ c \ a ∈ h) * mass p (x \ c) f := by
  induction hn : c.card - a.card using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    have hc := ha.mono hac.1
    have hx := hc.mono hcx.1
    have unc := least_split_sum hp hx ha hac (fun _ => True)
    simp only [and_true] at unc
    have eq := least_split_sum hp hx ha hac (fun h => f (restrictTree h (x \ c)))
    rw [eliminate_event (hg _ _ hc hcx) f, least_factor hp (all_sampling hp hg) hg ha hcx f,
      ← sub_mul, unc, Finset.sum_mul] at eq
    have hm : a ∈ Finset.Ico a c := Finset.left_mem_Ico.mpr hac
    rw [← Finset.sum_erase_add _ _ hm,
      ← Finset.sum_erase_add _ (fun u => mass p x
        (fun h => (c ∈ h ∧ u ∈ h ∧ c \ u ∈ h) ∧ f (restrictTree h (x \ c)))) hm] at eq
    have proper : (∑ u ∈ (Finset.Ico a c).erase a, mass p x
        (fun h => (c ∈ h ∧ u ∈ h ∧ c \ u ∈ h) ∧ f (restrictTree h (x \ c)))) =
        ∑ u ∈ (Finset.Ico a c).erase a, mass p x
          (fun h => c ∈ h ∧ u ∈ h ∧ c \ u ∈ h) * mass p (x \ c) f := by
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
      obtain ⟨hau,huc⟩ := Finset.mem_Ico.mp hm
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hau, Ne.symm hne⟩)
      have hlt' := Finset.card_lt_card huc
      exact ih (c.card - u.card) (by omega) (ha.mono hau) huc rfl
    rw [proper] at eq
    exact (add_left_cancel eq).symm

end Bicomb
