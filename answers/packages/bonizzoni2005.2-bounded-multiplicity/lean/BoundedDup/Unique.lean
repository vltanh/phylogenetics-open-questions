import BoundedDup.Reduction

namespace BoundedDup

theorem copies_pos_iff {α : Type*} [DecidableEq α] (a : α) (t : Tree α) :
    0 < copies a t ↔ a ∈ leaves t := by
  induction t with
  | leaf b => by_cases h : b = a <;> simp [copies, leaves, h, eq_comm] <;> exact Ne.symm h
  | fork l r il ir =>
    simp only [copies, leaves, List.mem_append, ← il, ← ir]
    omega

theorem unique_children {α : Type*} [DecidableEq α] (l r : Tree α)
    (h : Unique (.fork l r)) : Unique l ∧ Unique r ∧
      ∀ a, a ∈ leaves l → a ∉ leaves r := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hh := h a
    simp only [copies] at hh
    omega
  · intro a
    have hh := h a
    simp only [copies] at hh
    omega
  · intro a hl hr
    have hcl := (copies_pos_iff a l).mpr hl
    have hcr := (copies_pos_iff a r).mpr hr
    have hh := h a
    simp only [copies] at hh
    omega

theorem ownLoc_on_left {α : Type*} [DecidableEq α] (l r : Tree α) (a : α)
    (ha : a ∈ leaves l) : ownLoc (.fork l r) a = false :: ownLoc l a := by
  simp only [ownLoc, if_pos ha]

theorem ownLoc_on_right {α : Type*} [DecidableEq α] (l r : Tree α)
    (h : Unique (.fork l r)) (a : α) (ha : a ∈ leaves r) :
    ownLoc (.fork l r) a = true :: ownLoc r a := by
  have hn : a ∉ leaves l := fun hl => (unique_children l r h).2.2 a hl ha
  simp only [ownLoc, if_neg hn]

theorem ownLoc_is_leafPath {α : Type*} [DecidableEq α] (t : Tree α) (h : Unique t)
    (a : α) (ha : a ∈ leaves t) : (a, ownLoc t a) ∈ leafPaths t := by
  induction t with
  | leaf b =>
    have hab : a = b := by simpa only [leaves, List.mem_singleton] using ha
    subst a
    simp [ownLoc, leafPaths]
  | fork l r il ir =>
    rcases List.mem_append.mp ha with hal | har
    · rw [ownLoc_on_left l r a hal]
      apply List.mem_append.mpr
      apply Or.inl
      exact List.mem_map.mpr ⟨(a, ownLoc l a), il (unique_children l r h).1 hal, rfl⟩
    · rw [ownLoc_on_right l r h a har]
      apply List.mem_append.mpr
      apply Or.inr
      exact List.mem_map.mpr ⟨(a, ownLoc r a), ir (unique_children l r h).2.1 har, rfl⟩

theorem unique_self_cost_zero {α : Type*} [DecidableEq α] (t : Tree α)
    (h : Unique t) : cost (ownLoc t) t = 0 := by
  induction t with
  | leaf a => rfl
  | fork l r il ir =>
    obtain ⟨hl, hr, hdisj⟩ := unique_children l r h
    have hleft : ∀ a ∈ leaves l, ownLoc (.fork l r) a = false :: ownLoc l a :=
      fun a ha => ownLoc_on_left l r a ha
    have hright : ∀ a ∈ leaves r, ownLoc (.fork l r) a = true :: ownLoc r a :=
      fun a ha => ownLoc_on_right l r h a ha
    have hcl : cost (ownLoc (.fork l r)) l = 0 := by
      rw [cost_congr l _ _ hleft, cost_prepend, il hl]
    have hcr : cost (ownLoc (.fork l r)) r = 0 := by
      rw [cost_congr r _ _ hright, cost_prepend, ir hr]
    have hil : rootImage (ownLoc (.fork l r)) l = false :: rootImage (ownLoc l) l := by
      rw [rootImage_congr l _ _ hleft, rootImage_prepend]
    have hir : rootImage (ownLoc (.fork l r)) r = true :: rootImage (ownLoc r) r := by
      rw [rootImage_congr r _ _ hright, rootImage_prepend]
    simp [cost, hcl, hcr, event, hil, hir, lcp]

theorem unique_minimum_zero {α : Type*} [DecidableEq α] (t : Tree α) (h : Unique t) :
    MinimumValue (SpeciesCodes (leaves t).toFinset) (fun loc => cost loc t) 0 := by
  refine ⟨⟨ownLoc t, ?_, unique_self_cost_zero t h⟩, fun loc hd => Nat.zero_le _⟩
  exact ⟨t, h, rfl, rfl⟩

end BoundedDup
