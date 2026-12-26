import PolytomyLoss.Defs

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α]

@[simp] theorem edgeCharge_self (f : Finset α) : edgeCharge f f = 0 := by
  simp [edgeCharge]

@[simp] theorem surcharge_empty (a : Finset α) : surcharge a ∅ = 0 := by
  simp [surcharge]

@[simp] theorem value_empty (s : Summary α) : s.value ∅ = s.base := by
  simp [Summary.value]

theorem surcharge_le_one (a f : Finset α) : surcharge a f ≤ 1 := by
  unfold surcharge
  split_ifs <;> omega

theorem surcharge_eq_zero_iff (a f : Finset α) :
    surcharge a f = 0 ↔ f ⊆ a := by
  by_cases h : f ⊆ a <;> simp [surcharge, h]

theorem surcharge_mono {a f x : Finset α} (hx : x ⊆ f) :
    surcharge a x ≤ surcharge a f := by
  by_cases hf : f ⊆ a
  · have hxa : x ⊆ a := hx.trans hf
    simp [surcharge, hf, hxa]
  · simpa [surcharge, hf] using surcharge_le_one a x

theorem value_mono (s : Summary α) {f x : Finset α} (hx : x ⊆ f) :
    s.value x ≤ s.value f := by
  exact Nat.add_le_add_left (surcharge_mono hx) s.base

theorem base_le_value (s : Summary α) (f : Finset α) : s.base ≤ s.value f := by
  unfold Summary.value
  omega

theorem value_le_base_add_one (s : Summary α) (f : Finset α) :
    s.value f ≤ s.base + 1 := by
  exact Nat.add_le_add_left (surcharge_le_one s.free f) s.base

theorem empty_edge_charge (f : Finset α) :
    edgeCharge f ∅ = surcharge ∅ f := by
  by_cases h : f = ∅
  · subst f
    simp [edgeCharge, surcharge]
  · have hn : ¬ f ⊆ (∅ : Finset α) := by
      intro hf
      exact h (Finset.subset_empty.mp hf)
    simp [edgeCharge, surcharge, h, Ne.symm h, hn]

section Finite
variable [Fintype α]

/-- A paid mandatory group makes every additional missing species free. -/
theorem chargedFree_absorb (s : Summary α) (required incoming : Finset α) :
    s.value (incoming ∪ required) = s.value required ↔
      incoming ⊆ chargedFree s required := by
  by_cases hd : required ⊆ s.free
  · by_cases hf : incoming ⊆ s.free
    · have hu : incoming ∪ required ⊆ s.free := Finset.union_subset hf hd
      simp [Summary.value, surcharge, chargedFree, hd, hf, hu]
    · have hu : ¬ incoming ∪ required ⊆ s.free := by
        intro h
        exact hf (Finset.subset_union_left.trans h)
      simp [Summary.value, surcharge, chargedFree, hd, hf, hu]
  · have hu : ¬ incoming ∪ required ⊆ s.free := by
      intro h
      exact hd (Finset.subset_union_right.trans h)
    simp [Summary.value, surcharge, chargedFree, hd, hu]

/-- With no loss above a split, at least one child pays whenever the incoming
set cannot be divided between the two free sets. -/
theorem split_no_loss_lower (left right : Summary α) (incoming toLeft : Finset α) :
    (splitSummary left right).value incoming ≤
      left.value toLeft + right.value (incoming \ toLeft) := by
  by_cases hf : incoming ⊆ left.free ∪ right.free
  · have hl := base_le_value left toLeft
    have hr := base_le_value right (incoming \ toLeft)
    simpa [splitSummary, Summary.value, surcharge, hf] using Nat.add_le_add hl hr
  · have hnot : ¬ (toLeft ⊆ left.free ∧ incoming \ toLeft ⊆ right.free) := by
      rintro ⟨hl, hr⟩
      apply hf
      intro a ha
      by_cases hal : a ∈ toLeft
      · exact Finset.mem_union_left _ (hl hal)
      · exact Finset.mem_union_right _ (hr (Finset.mem_sdiff.mpr ⟨ha, hal⟩))
    by_cases hl : toLeft ⊆ left.free <;>
      by_cases hr : incoming \ toLeft ⊆ right.free <;>
      simp [splitSummary, Summary.value, surcharge, hf, hl, hr] at * <;> omega

/-- Losing a nonempty set above the split costs one and cannot beat the
summary; keeping all losses uses the previous lemma. -/
theorem split_transition_lower (left right : Summary α)
    (incoming kept toLeft : Finset α) :
    (splitSummary left right).value incoming ≤
      edgeCharge incoming kept + left.value toLeft + right.value (kept \ toLeft) := by
  by_cases hk : kept = incoming
  · subst kept
    simpa using split_no_loss_lower left right incoming toLeft
  · have h := value_le_base_add_one (splitSummary left right) incoming
    have hl := base_le_value left toLeft
    have hr := base_le_value right (kept \ toLeft)
    change (splitSummary left right).value incoming ≤ left.base + right.base + 1 at h
    simp only [edgeCharge, if_neg hk]
    omega

/-- At a duplication the incoming losses are copied. Every child which already
paid for a required group has zero additional charge; the others must absorb
the entire incoming set. -/
theorem dup_no_loss_lower (left right : Summary α) (dl dr incoming : Finset α) :
    (dupSummary dl dr left right).value incoming ≤
      left.value (incoming ∪ dl) + right.value (incoming ∪ dr) := by
  have hl : left.value dl ≤ left.value (incoming ∪ dl) :=
    value_mono left Finset.subset_union_right
  have hr : right.value dr ≤ right.value (incoming ∪ dr) :=
    value_mono right Finset.subset_union_right
  by_cases hf : incoming ⊆ chargedFree left dl ∩ chargedFree right dr
  · simpa [dupSummary, Summary.value, surcharge, hf] using Nat.add_le_add hl hr
  · have hne : ¬ (left.value (incoming ∪ dl) = left.value dl ∧
        right.value (incoming ∪ dr) = right.value dr) := by
      rintro ⟨hel, her⟩
      have hal := (chargedFree_absorb left dl incoming).mp hel
      have har := (chargedFree_absorb right dr incoming).mp her
      exact hf (Finset.subset_inter_iff.mpr ⟨hal, har⟩)
    change left.value dl + right.value dr +
      surcharge (chargedFree left dl ∩ chargedFree right dr) incoming ≤ _
    rw [surcharge, if_neg hf]
    omega

theorem dup_transition_lower (left right : Summary α)
    (dl dr incoming kept : Finset α) :
    (dupSummary dl dr left right).value incoming ≤
      edgeCharge incoming kept + left.value (kept ∪ dl) + right.value (kept ∪ dr) := by
  by_cases hk : kept = incoming
  · subst kept
    simpa using dup_no_loss_lower left right dl dr incoming
  · have h := value_le_base_add_one (dupSummary dl dr left right) incoming
    have hl : left.value dl ≤ left.value (kept ∪ dl) :=
      value_mono left Finset.subset_union_right
    have hr : right.value dr ≤ right.value (kept ∪ dr) :=
      value_mono right Finset.subset_union_right
    change (dupSummary dl dr left right).value incoming ≤
      left.value dl + right.value dr + 1 at h
    simp only [edgeCharge, if_neg hk]
    omega

end Finite
end PolytomyLoss
