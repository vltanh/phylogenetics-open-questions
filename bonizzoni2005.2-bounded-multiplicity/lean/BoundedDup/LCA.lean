import BoundedDup.Prefix

namespace BoundedDup

theorem rootImage_greatest_prefix {α : Type*} (loc : α → Path) (g : Tree α) (p : Path) :
    Prefix p (rootImage loc g) ↔ ∀ a ∈ leaves g, Prefix p (loc a) := by
  induction g with
  | leaf a => simp [rootImage, leaves]
  | fork l r il ir =>
    rw [rootImage, prefix_lcp_iff, il, ir]
    constructor
    · rintro ⟨hl, hr⟩ a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hl a ha
      · exact hr a ha
    · intro h
      exact ⟨fun a ha => h a (List.mem_append.mpr (Or.inl ha)),
        fun a ha => h a (List.mem_append.mpr (Or.inr ha))⟩

theorem rootImage_prefix_of_mem {α : Type*} (loc : α → Path) (g : Tree α)
    {a : α} (ha : a ∈ leaves g) : Prefix (rootImage loc g) (loc a) :=
  (rootImage_greatest_prefix loc g (rootImage loc g)).mp
    (prefix_refl (rootImage loc g)) a ha

/-- The key biological/combinatorial fact, derived from actual LCA addresses. -/
theorem shared_label_forces_duplication {α : Type*} (loc : α → Path)
    (l r : Tree α) (a : α) (hl : a ∈ leaves l) (hr : a ∈ leaves r) :
    event loc l r = 1 := by
  have h := prefix_comparable
    (rootImage_prefix_of_mem loc l hl) (rootImage_prefix_of_mem loc r hr)
  have he := lcp_of_comparable h
  simp only [event, if_pos he]

theorem rootImage_congr {α : Type*} (g : Tree α) (loc loc' : α → Path)
    (h : ∀ a ∈ leaves g, loc a = loc' a) : rootImage loc g = rootImage loc' g := by
  induction g with
  | leaf a => exact h a (by simp [leaves])
  | fork l r il ir =>
    have hl := il (fun a ha => h a (List.mem_append.mpr (Or.inl ha)))
    have hr := ir (fun a ha => h a (List.mem_append.mpr (Or.inr ha)))
    simp only [rootImage, hl, hr]

theorem cost_congr {α : Type*} (g : Tree α) (loc loc' : α → Path)
    (h : ∀ a ∈ leaves g, loc a = loc' a) : cost loc g = cost loc' g := by
  induction g with
  | leaf a => rfl
  | fork l r il ir =>
    have hl : ∀ a ∈ leaves l, loc a = loc' a :=
      fun a ha => h a (List.mem_append.mpr (Or.inl ha))
    have hr : ∀ a ∈ leaves r, loc a = loc' a :=
      fun a ha => h a (List.mem_append.mpr (Or.inr ha))
    simp only [cost, il hl, ir hr, event,
      rootImage_congr l loc loc' hl, rootImage_congr r loc loc' hr]

theorem rootImage_prepend {α : Type*} (g : Tree α) (loc : α → Path) (b : Bool) :
    rootImage (fun a => b :: loc a) g = b :: rootImage loc g := by
  induction g with
  | leaf a => rfl
  | fork l r il ir => simp only [rootImage, il, ir, lcp, if_pos rfl]

theorem cost_prepend {α : Type*} (g : Tree α) (loc : α → Path) (b : Bool) :
    cost (fun a => b :: loc a) g = cost loc g := by
  induction g with
  | leaf a => rfl
  | fork l r il ir =>
    simp only [cost, il, ir, event, rootImage_prepend, lcp, if_pos rfl,
      List.cons.injEq, true_and]

end BoundedDup
