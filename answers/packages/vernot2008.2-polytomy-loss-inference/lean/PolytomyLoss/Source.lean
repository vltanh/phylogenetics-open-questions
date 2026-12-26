import PolytomyLoss.Main

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α]

private theorem disjoint_restrict {f n x y : Finset α}
    (h : Disjoint f n) (hx : x ⊆ f) (hy : y ⊆ n) : Disjoint x y := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (Finset.disjoint_left.mp h) (hx ha) (hy hb)

private theorem difference_disjoint (f n : Finset α) : Disjoint (f \ n) n := by
  apply Finset.disjoint_left.mpr
  intro a ha hn
  exact (Finset.mem_sdiff.mp ha).2 hn

/-- The source's union/difference child state is exactly the program's incoming
set plus its compulsory sibling loss set. The missing-species invariant is
essential; no arbitrary deletion of present species is hidden in compilation. -/
theorem child_state_eq (kept parentSupport childSupport : Finset α)
    (h : Disjoint kept childSupport) :
    (kept ∪ parentSupport) \ childSupport =
      kept ∪ (parentSupport \ childSupport) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨ha | ha, hn⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, hn⟩
  · rintro (ha | ⟨ha, hn⟩)
    · exact ⟨Or.inl ha, fun hn => (Finset.disjoint_left.mp h) ha hn⟩
    · exact ⟨Or.inr ha, hn⟩

/-- Compiling a literal PCC preserves every feasible history cost in both
directions. The theorem compares full inductive assignment semantics, not an
assumed equality between two minimum values. -/
theorem source_history_iff (component : Component α)
    {incoming : Finset α} {cost : ℕ}
    (hf : Disjoint incoming component.support) :
    SourceHistory component incoming cost ↔
      History component.asProgram incoming cost := by
  induction component generalizing incoming cost with
  | leaf a =>
      change SourceHistory (.leaf a) incoming cost ↔ History .terminal incoming cost
      constructor
      · intro h
        cases h
        exact History.terminal incoming
      · intro h
        cases h
        exact SourceHistory.leaf a incoming
  | node left right ihl ihr =>
      have hfl : Disjoint incoming left.support :=
        disjoint_restrict hf (Finset.Subset.refl _) Finset.subset_union_left
      have hfr : Disjoint incoming right.support :=
        disjoint_restrict hf (Finset.Subset.refl _) Finset.subset_union_right
      by_cases hn : Disjoint left.support right.support
      · change SourceHistory (.node left right) incoming cost ↔
          History (if Disjoint left.support right.support then
            Program.split left.asProgram right.asProgram else
            Program.duplicate ((left.support ∪ right.support) \ left.support)
              ((left.support ∪ right.support) \ right.support)
              left.asProgram right.asProgram) incoming cost
        rw [if_pos hn]
        constructor
        · intro h
          cases h with
          | @split _ _ _ kept toLeft cl cr _ hk ht hleft hright =>
              have hvl : Disjoint toLeft left.support :=
                disjoint_restrict hfl (ht.trans hk) (Finset.Subset.refl _)
              have hvr : Disjoint (kept \ toLeft) right.support :=
                disjoint_restrict hfr (Finset.sdiff_subset.trans hk) (Finset.Subset.refl _)
              exact History.split hk ht ((ihl hvl).mp hleft) ((ihr hvr).mp hright)
          | duplicate hd _ _ _ => exact False.elim (hd hn)
        · intro h
          cases h with
          | @split _ _ _ kept toLeft cl cr hk ht hleft hright =>
              have hvl : Disjoint toLeft left.support :=
                disjoint_restrict hfl (ht.trans hk) (Finset.Subset.refl _)
              have hvr : Disjoint (kept \ toLeft) right.support :=
                disjoint_restrict hfr (Finset.sdiff_subset.trans hk) (Finset.Subset.refl _)
              exact SourceHistory.split hn hk ht ((ihl hvl).mpr hleft) ((ihr hvr).mpr hright)
      · change SourceHistory (.node left right) incoming cost ↔
          History (if Disjoint left.support right.support then
            Program.split left.asProgram right.asProgram else
            Program.duplicate ((left.support ∪ right.support) \ left.support)
              ((left.support ∪ right.support) \ right.support)
              left.asProgram right.asProgram) incoming cost
        rw [if_neg hn]
        constructor
        · intro h
          cases h with
          | split hd _ _ _ _ => exact False.elim (hn hd)
          | @duplicate _ _ _ kept cl cr _ hk hleft hright =>
              have hkl : Disjoint kept left.support :=
                disjoint_restrict hfl hk (Finset.Subset.refl _)
              have hkr : Disjoint kept right.support :=
                disjoint_restrict hfr hk (Finset.Subset.refl _)
              have hel := child_state_eq kept (left.support ∪ right.support) left.support hkl
              have her := child_state_eq kept (left.support ∪ right.support) right.support hkr
              have hpl := (ihl (difference_disjoint _ _)).mp hleft
              have hpr := (ihr (difference_disjoint _ _)).mp hright
              rw [hel] at hpl
              rw [her] at hpr
              exact History.duplicate hk hpl hpr
        · intro h
          cases h with
          | @duplicate _ _ _ _ _ kept cl cr hk hleft hright =>
              have hkl : Disjoint kept left.support :=
                disjoint_restrict hfl hk (Finset.Subset.refl _)
              have hkr : Disjoint kept right.support :=
                disjoint_restrict hfr hk (Finset.Subset.refl _)
              have hel := child_state_eq kept (left.support ∪ right.support) left.support hkl
              have her := child_state_eq kept (left.support ∪ right.support) right.support hkr
              rw [← hel] at hleft
              rw [← her] at hright
              exact SourceHistory.duplicate hn hk
                ((ihl (difference_disjoint _ _)).mpr hleft)
                ((ihr (difference_disjoint _ _)).mpr hright)

variable [Fintype α]

/-- Polynomial summary gives the exact source-model PCC minimum. -/
theorem source_summary_isLeast (component : Component α) (incoming : Finset α)
    (hf : Disjoint incoming component.support) :
    IsLeast {cost : ℕ | SourceHistory component incoming cost}
      (component.asProgram.summary.value incoming) := by
  constructor
  · exact (source_history_iff component hf).mpr (history_attains _ _)
  · intro cost h
    exact history_lower_bound ((source_history_iff component hf).mp h)

/-- A complete polytomy component starts with all unrepresented species. -/
theorem component_optimum (component : Component α) :
    IsLeast {cost : ℕ | SourceHistory component
        (Finset.univ \ component.support) cost}
      (component.asProgram.summary.value (Finset.univ \ component.support)) := by
  exact source_summary_isLeast component _ (difference_disjoint _ _)

end PolytomyLoss
