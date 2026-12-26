import FrontierHistories.Defs

namespace FrontierHistories

open scoped BigOperators

variable {α : Type*} [PartialOrder α] [DecidableEq α]
variable {events completed : Finset α}

theorem history_length {order : List α} (h : IsHistory events order) :
    order.length = events.card := by
  have hset : order.toFinset = events := by
    ext x
    exact List.mem_toFinset.trans (h.2.1 x)
  rw [← hset, List.toFinset_card_of_nodup h.1]

omit [DecidableEq α] in
theorem completed_of_visit (h : Through events completed) :
    IsCompleted events completed := by
  let order := h.val.val
  let pre := order.take completed.card
  let post := order.drop completed.card
  have hcat : pre ++ post = order := List.take_append_drop _ _
  have hlist (x : α) : x ∈ pre ++ post ↔ x ∈ events := by
    rw [hcat]
    exact h.val.property.2.1 x
  have hpair : (pre ++ post).Pairwise (fun earlier later => ¬ later < earlier) := by
    rw [hcat]
    exact h.val.property.2.2
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (hlist x).mp (List.mem_append.mpr (Or.inl ((h.property x).mpr hx)))
  · intro a b ha hb hab
    rcases List.mem_append.mp ((hlist a).mpr ha) with he | he
    · exact (h.property a).mp he
    · exact False.elim ((List.pairwise_append.mp hpair).2.2 b ((h.property b).mpr hb) a he hab)

def split (h : Through events completed) :
    History completed × History (events \ completed) := by
  let order := h.val.val
  let pre := order.take completed.card
  let post := order.drop completed.card
  have hcat : pre ++ post = order := List.take_append_drop _ _
  have hn : (pre ++ post).Nodup := hcat ▸ h.val.property.1
  have hp : (pre ++ post).Pairwise (fun earlier later => ¬ later < earlier) :=
    hcat ▸ h.val.property.2.2
  obtain ⟨hpre, hpost, hdisj⟩ := List.nodup_append'.mp hn
  obtain ⟨hp1, hp2, _⟩ := List.pairwise_append.mp hp
  refine ⟨⟨pre, hpre, h.property, hp1⟩, ⟨post, hpost, ?_, hp2⟩⟩
  intro x
  rw [Finset.mem_sdiff]
  have hmem : x ∈ pre ++ post ↔ x ∈ events := by
    rw [hcat]
    exact h.val.property.2.1 x
  constructor
  · intro hx
    refine ⟨hmem.mp (List.mem_append.mpr (Or.inr hx)), ?_⟩
    exact fun hc => hdisj ((h.property x).mpr hc) hx
  · rintro ⟨he, hc⟩
    rcases List.mem_append.mp (hmem.mpr he) with hx | hx
    · exact False.elim (hc ((h.property x).mp hx))
    · exact hx

def combine (ideal : IsCompleted events completed)
    (orders : History completed × History (events \ completed)) : Through events completed := by
  let pre := orders.1.val
  let post := orders.2.val
  have hpre (x : α) : x ∈ pre ↔ x ∈ completed := orders.1.property.2.1 x
  have hpost (x : α) : x ∈ post ↔ x ∈ events \ completed := orders.2.property.2.1 x
  refine ⟨⟨pre ++ post, ?_, ?_, ?_⟩, ?_⟩
  · apply List.nodup_append'.mpr
    refine ⟨orders.1.property.1, orders.2.property.1, ?_⟩
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp ((hpost x).mp hx2)).2 ((hpre x).mp hx1)
  · intro x
    rw [List.mem_append, hpre, hpost, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact ideal.1 hx
      · exact hx.1
    · intro hx
      by_cases hm : x ∈ completed
      · exact Or.inl hm
      · exact Or.inr ⟨hx, hm⟩
  · apply List.pairwise_append.mpr
    refine ⟨orders.1.property.2.2, orders.2.property.2.2, ?_⟩
    intro a ha b hb hba
    obtain ⟨hbE, hbNot⟩ := Finset.mem_sdiff.mp ((hpost b).mp hb)
    exact hbNot (ideal.2 hbE ((hpre a).mp ha) hba)
  · have hp := history_length orders.1.property
    unfold Visits
    intro x
    change x ∈ (pre ++ post).take completed.card ↔ x ∈ completed
    rw [← hp, List.take_left]
    exact hpre x

/-- The split is uniquely located at the number of completed events. -/
def splitEquiv (ideal : IsCompleted events completed) :
    Through events completed ≃ History completed × History (events \ completed) where
  toFun := split
  invFun := combine ideal
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    exact List.take_append_drop _ _
  right_inv orders := by
    apply Prod.ext <;> apply Subtype.ext
    · change (orders.1.val ++ orders.2.val).take completed.card = orders.1.val
      rw [← history_length orders.1.property, List.take_left]
    · change (orders.1.val ++ orders.2.val).drop completed.card = orders.2.val
      rw [← history_length orders.1.property, List.drop_left]

theorem count_through (ideal : IsCompleted events completed) :
    Nat.card (Through events completed) =
      Nat.card (History completed) * Nat.card (History (events \ completed)) := by
  rw [Nat.card_congr (splitEquiv ideal), Nat.card_prod]

omit [DecidableEq α] in
theorem hooks_pos (s : Finset α) : 0 < hooks s := by
  classical
  unfold hooks
  apply Finset.prod_pos
  intro v hv
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩

theorem through_hook_formula (ideal : IsCompleted events completed)
    (prefixCount : HasHookCount completed)
    (suffixCount : HasHookCount (events \ completed)) :
    Nat.card (Through events completed) =
      (completed.card.factorial / hooks completed) *
      ((events \ completed).card.factorial / hooks (events \ completed)) := by
  unfold HasHookCount at prefixCount suffixCount
  rw [count_through ideal, ← prefixCount, ← suffixCount,
      Nat.mul_div_cancel _ (hooks_pos _), Nat.mul_div_cancel _ (hooks_pos _)]

end FrontierHistories
