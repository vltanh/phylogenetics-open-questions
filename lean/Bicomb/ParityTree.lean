module

public import Bicomb.LeastSplitTree

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x a c u v : Labels} {h : Hierarchy}

private theorem least_across (hb : Binary x h) (hc : u ∪ v ∈ h) (hd : Disjoint u v)
    (hu : u ∈ h) (hv : v ∈ h) (ha : a ⊆ u ∪ v) :
    (a.Nonempty ∧ leastOf a (u ∪ v) h) ↔ (¬a ⊆ u) ∧ (¬a ⊆ v) := by
  constructor
  · rintro ⟨_,hl⟩
    constructor
    · intro hsu
      obtain ⟨_,_,ht⟩ := Growth.subtree hb hv
      obtain ⟨i,hi⟩ := Shape.tips ht
      exact Finset.disjoint_left.mp hd (hl.2.2 u hu hsu (Finset.mem_union_right _ hi)) hi
    · intro hsv
      obtain ⟨_,_,ht⟩ := Growth.subtree hb hu
      obtain ⟨i,hi⟩ := Shape.tips ht
      exact Finset.disjoint_left.mp hd hi (hl.2.2 v hv hsv (Finset.mem_union_left _ hi))
  · rintro ⟨hnu,hnv⟩
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hnv
    have hiu := (Finset.mem_union.mp (ha hi)).resolve_right hni
    refine ⟨⟨i,hi⟩,hc,ha,?_⟩
    intro w hw haw
    by_contra hn
    have hsub : w ⊂ u ∪ v := by
      refine ⟨?_,hn⟩
      rcases Growth.laminar hb hw hc with h₁ | h₂ | h₃
      · exact h₁
      · exact (hn h₂).elim
      · exact (Finset.disjoint_left.mp h₃ (haw hi) (ha hi)).elim
    have hm : (u ∪ v) \ u ∈ h := by rwa [Finset.union_sdiff_cancel_left hd]
    exact hnu (haw.trans (LeastSplit.child_contains hb hu hm Finset.subset_union_left
      hw hsub hiu (haw hi)))

private theorem alternating_zero (hu : u.Nonempty) :
    ∑ a ∈ u.powerset, (-1:ℝ)^a.card = 0 := by
  exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hu

private theorem alternating_below (hu : u.Nonempty) (hc : u ⊆ c) :
    ∑ a ∈ c.powerset, (if a ⊆ u then (-1:ℝ)^a.card else 0) = 0 := by
  have he : c.powerset.filter (· ⊆ u) = u.powerset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun ha => ⟨ha.trans hc,ha⟩⟩
  rw [← Finset.sum_filter, he, alternating_zero hu]

/-- Summing the alternating signs over subsets meeting both children gives one. -/
private theorem alternating_across (hu : u.Nonempty) (hv : v.Nonempty)
    (hd : Disjoint u v) :
    ∑ a ∈ (u ∪ v).powerset, (if (¬a ⊆ u) ∧ (¬a ⊆ v) then (-1:ℝ)^a.card else 0) = 1 := by
  calc
    _ = ∑ a ∈ (u ∪ v).powerset, ((-1:ℝ)^a.card -
        (if a ⊆ u then (-1:ℝ)^a.card else 0) -
        (if a ⊆ v then (-1:ℝ)^a.card else 0) + (if a = ∅ then 1 else 0)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.Nonempty
      · have hn : ¬ (a ⊆ u ∧ a ⊆ v) := by
          obtain ⟨i,hi⟩ := ha
          exact fun h => Finset.disjoint_left.mp hd (h.1 hi) (h.2 hi)
        by_cases h₁ : a ⊆ u <;> by_cases h₂ : a ⊆ v
        · exact (hn ⟨h₁,h₂⟩).elim
        all_goals simp [h₁,h₂,ha.ne_empty]
      · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    _ = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        alternating_zero (Finset.union_nonempty.mpr (.inl hu)),
        alternating_below hu Finset.subset_union_left, alternating_below hv Finset.subset_union_right]
      simp

theorem alternating_least (hb : Binary x h) (hn : 2 ≤ c.card) :
    ∑ a ∈ c.powerset, (if a.Nonempty ∧ leastOf a c h then (-1:ℝ)^a.card else 0) =
      if c ∈ h then 1 else 0 := by
  by_cases hc : c ∈ h
  · rw [ite_eq_left hc]
    obtain ⟨g,hg,ht⟩ := Growth.subtree hb hc
    cases ht with
    | leaf i => simp at hn
    | @node u v t w ht hw hd =>
      have hu : u ∈ h :=
        hg (Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht)))
      have hv : v ∈ h :=
        hg (Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hw)))
      refine Eq.trans ?_ (alternating_across (Shape.tips ht) (Shape.tips hw) hd)
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [least_across hb hc hd hu hv (Finset.mem_powerset.mp ha)]
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun hl => hc hl.2.1

/-- For an odd clade, omitting its full leaf set doubles the signed sum. -/
theorem alternating_proper (hb : Binary x h) (hn : 2 ≤ c.card) (ho : Odd c.card) :
    ∑ a ∈ c.powerset.erase c, (if a.Nonempty ∧ leastOf a c h then (-1:ℝ)^a.card else 0) =
      if c ∈ h then 2 else 0 := by
  have hc : c.Nonempty := Finset.card_pos.mp (by omega)
  have he : leastOf c c h ↔ c ∈ h :=
    ⟨fun hl => hl.1, fun hm => ⟨hm,Finset.Subset.refl _,fun _ _ hsub => hsub⟩⟩
  have eq := alternating_least hb hn
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self c), ho.neg_one_pow] at eq
  by_cases hm : c ∈ h <;> simp only [hc, he, hm, true_and, ite_true, ite_false] at eq ⊢ <;> linarith

end Bicomb
