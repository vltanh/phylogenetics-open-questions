module
public import QuartetApprox.Routing
@[expose] public section
namespace QuartetApprox

/-- An entirely unselected subtree contributes the empty fragment. -/
theorem summarize_all_empty (t : Tree α) (f : α → Fragment)
    (h : ∀ x∈labels t, f x=.empty) : summarize f t=.empty := by
  induction t with
  | tip x => simpa [summarize] using h x (by simp [labels])
  | fork a b ha hb =>
    have hla := ha (fun x hx => h x (List.mem_append_left _ hx))
    have hlb := hb (fun x hx => h x (List.mem_append_right _ hx))
    simp [summarize, hla, hlb]

/-- The unique selected leaf determines the subtree summary. -/
theorem summarize_unique_label {α} (t : Tree α) (f : α → Fragment)
    (unique : (labels t).Nodup) (x : α) (hx : x∈labels t)
    (others : ∀ y∈labels t, y≠x → f y=.empty) : summarize f t=f x := by
  induction t generalizing x with
  | tip y =>
    have hxy : x=y := by simpa [labels] using hx
    subst x
    rfl
  | fork a b ha hb =>
    have hda : (labels a).Nodup := unique.of_append_left
    have hdb : (labels b).Nodup := unique.of_append_right
    have hd := List.disjoint_of_nodup_append unique
    rcases List.mem_append.mp hx with hxa | hxb
    · have hn : x∉labels b := by
        intro hxb
        exact (List.disjoint_iff_ne.mp hd x hxa x hxb) rfl
      have hla := ha hda x hxa (fun y hy hne => others y (List.mem_append_left _ hy) hne)
      have hlb : summarize f b=.empty := by
        apply summarize_all_empty
        intro y hy
        apply others y (List.mem_append_right _ hy)
        intro hyx
        subst y
        exact hn hy
      simp [summarize, hla, hlb]
    · have hn : x∉labels a := by
        intro hxa
        exact (List.disjoint_iff_ne.mp hd x hxa x hxb) rfl
      have hlb := hb hdb x hxb (fun y hy hne => others y (List.mem_append_right _ hy) hne)
      have hla : summarize f a=.empty := by
        apply summarize_all_empty
        intro y hy
        apply others y (List.mem_append_left _ hy)
        intro hyx
        subst y
        exact hn hy
      simp [summarize, hla, hlb]

/-- A summary depends only on the colors of labels that occur in the tree. -/
theorem summarize_congr_on_labels (t : Tree α) (f g : α → Fragment)
    (h : ∀ x∈labels t, f x=g x) : summarize f t=summarize g t := by
  induction t with
  | tip x => exact h x (by simp [labels])
  | fork a b ha hb =>
    have hla := ha (fun x hx => h x (List.mem_append_left _ hx))
    have hlb := hb (fun x hx => h x (List.mem_append_right _ hx))
    simp only [summarize, hla, hlb]

end QuartetApprox
