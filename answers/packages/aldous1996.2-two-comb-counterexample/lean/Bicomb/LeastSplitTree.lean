module

public import Bicomb.LeastFactor

@[expose] public noncomputable section

namespace Bicomb.LeastSplit
open scoped Classical

variable {x a c d u : Labels} {h : Hierarchy}

/-- Any proper subclade meeting a child is contained in it. -/
theorem child_contains (hb : Binary x h) (hu : u ∈ h) (hv : c \ u ∈ h) (huc : u ⊆ c)
    (hd : d ∈ h) (hdc : d ⊂ c) {i : ℕ} (hi : i ∈ u) (hi' : i ∈ d) : d ⊆ u := by
  by_contra hne
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hne
  have hm := Finset.mem_sdiff.mpr ⟨hdc.1 hj, hj'⟩
  have hud : u ⊆ d := by
    rcases Growth.laminar hb hu hd with h₁ | h₂ | h₃
    · exact h₁
    · exact (hne h₂).elim
    · exact (Finset.disjoint_left.mp h₃ hi hi').elim
  have hvd : c \ u ⊆ d := by
    rcases Growth.laminar hb hv hd with h₁ | h₂ | h₃
    · exact h₁
    · exact ((Finset.mem_sdiff.mp (h₂ hi')).2 hi).elim
    · exact (Finset.disjoint_left.mp h₃ hm hj).elim
  exact hdc.2 (by simpa only [Finset.union_sdiff_of_subset huc] using
    Finset.union_subset hud hvd)

private theorem child_of_tip (hb : Binary x h) (hc : c ∈ h) (hn : 2 ≤ c.card)
    {i : ℕ} (hi : i ∈ c) : ∃ u ⊂ c, i ∈ u ∧ u ∈ h ∧ c \ u ∈ h := by
  obtain ⟨g, hg, ht⟩ := Growth.subtree hb hc
  cases ht with
  | leaf i => simp at hn
  | @node u v t w ht hw hd =>
    have hu : u ∈ h :=
      hg (Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht)))
    have hv : v ∈ h :=
      hg (Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hw)))
    rcases Finset.mem_union.mp hi with hi | hi
    · refine ⟨u, ⟨Finset.subset_union_left, Finset.sdiff_nonempty.mp ?_⟩, hi, hu, ?_⟩
      · rw [Finset.union_sdiff_cancel_left hd]
        exact Shape.tips hw
      · rwa [Finset.union_sdiff_cancel_left hd]
    · refine ⟨v, ⟨Finset.subset_union_right, Finset.sdiff_nonempty.mp ?_⟩, hi, hv, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hd]
        exact Shape.tips ht
      · rwa [Finset.union_sdiff_cancel_right hd]

theorem child_iff (hb : Binary x h) (ha : a.Nonempty) (hac : a ⊂ c) :
    (c ∈ h ∧ ¬ leastOf a c h) ↔
      ∃ u ∈ Finset.Ico a c, c ∈ h ∧ u ∈ h ∧ c \ u ∈ h := by
  constructor
  · rintro ⟨hc, hn⟩
    have hother : ¬ ∀ v ∈ h, a ⊆ v → c ⊆ v := fun hl => hn ⟨hc,hac.1,hl⟩
    push Not at hother
    obtain ⟨d, hd, had, hnd⟩ := hother
    have hl := Finset.card_lt_card hac
    have hpos := Finset.card_pos.mpr ha
    obtain ⟨i, hi⟩ := ha
    have hdc : d ⊂ c := by
      refine ⟨?_, hnd⟩
      rcases Growth.laminar hb hd hc with h₁ | h₂ | h₃
      · exact h₁
      · exact (hnd h₂).elim
      · exact (Finset.disjoint_left.mp h₃ (had hi) (hac.1 hi)).elim
    obtain ⟨u,huc,hiu,hu,hv⟩ := child_of_tip hb hc (by omega) (hac.1 hi)
    have hdu := child_contains hb hu hv huc.1 hd hdc hiu (had hi)
    exact ⟨u, Finset.mem_Ico.mpr ⟨had.trans hdu,huc⟩, hc, hu, hv⟩
  · rintro ⟨u, hm, hc, hu, _⟩
    obtain ⟨hau,huc⟩ := Finset.mem_Ico.mp hm
    exact ⟨hc, fun hl => huc.2 (hl.2.2 u hu hau)⟩

theorem child_unique (hb : Binary x h) (ha : a.Nonempty) (hu : u ∈ Finset.Ico a c)
    (hd : d ∈ Finset.Ico a c) (h₁ : u ∈ h) (h₂ : c \ u ∈ h)
    (h₃ : d ∈ h) (h₄ : c \ d ∈ h) : d = u := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨hau,huc⟩ := Finset.mem_Ico.mp hu
  obtain ⟨had,hdc⟩ := Finset.mem_Ico.mp hd
  exact Finset.Subset.antisymm
    (child_contains hb h₁ h₂ huc.1 h₃ hdc (hau hi) (had hi))
    (child_contains hb h₃ h₄ hdc.1 h₁ huc (had hi) (hau hi))

end Bicomb.LeastSplit
