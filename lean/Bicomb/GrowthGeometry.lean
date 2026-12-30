module

public import Bicomb.GrowthCherries
public import Bicomb.GrowthQuartet

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

/-- Deleting a branching clade loses a cherry. Of the cherries in its two children,
one can be reserved even when the deletion creates a cherry at the attachment. -/
theorem branch_cherries {x c : Labels} {h : Hierarchy} (hb : Binary x h)
    (hc : branchAt c h) (hn : 4 ≤ c.card) :
    cherries (restrictTree h (x \ c)) + 1 ≤ cherries h := by
  obtain ⟨u, hu, v, hv, huc, hvc, hne⟩ := Growth.branch_pairs hb hc hn
  have lift : ∀ a ∈ h, (a ∩ (x \ c)).card = 2 →
      ∃ w ∈ (Growth.pairs h).erase u, w.Nonempty ∧ w ⊆ a := by
    intro a ha hn'
    by_cases hsub : u ⊆ a
    · have hca : c ⊆ a := by
        rcases Growth.laminar hb hc.1 ha with h₁ | h₂ | hd
        · exact h₁
        · have hdis := Finset.disjoint_of_subset_left h₂ (Finset.disjoint_sdiff (t := x))
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at hn'
          simp at hn'
        · obtain ⟨i, hi⟩ := Growth.pair_nonempty hu
          exact (Finset.disjoint_left.mp hd (huc hi) (hsub hi)).elim
      exact ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, Growth.pair_nonempty hv, hvc.trans hca⟩
    · have ha' : 2 ≤ a.card := hn' ▸ Finset.card_le_card
        (Finset.inter_subset_left (s₂ := x \ c))
      obtain ⟨w, hw, hwa⟩ := Growth.pair_below hb ha ha'
      exact ⟨w, Finset.mem_erase.mpr ⟨fun he => hsub (he ▸ hwa), hw⟩,
        Growth.pair_nonempty hw, hwa⟩
  have bound := Growth.charge hb _ _ lift
  rw [Finset.card_erase_of_mem hu] at bound
  have hpos : 0 < (Growth.pairs h).card := Finset.card_pos.mpr ⟨u, hu⟩
  change _ ≤ (Growth.pairs h).card
  omega

end Bicomb
