module
public import BNNICertificates.Weights
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem edge_point (h : binary n F) (hs : s ∈ F) (ht : t ∈ F)
    {r : ℕ} (hr : r ∈ s) (hi : i ∈ s) (hj : j ∈ «universe» n \ s) :
    (if ¬ (i ∈ t ↔ j ∈ t) then 1 else 0) + (if t = s then 1 else 0) =
      (if t ⊆ s ∧ i ∈ t then 1 else 0) +
      (if turn n r t ⊆ «universe» n \ s ∧ j ∈ turn n r t then 1 else 0) := by
  obtain ⟨jn,js⟩ := mem_sdiff.mp hj
  have tn := (h.2.2.1 _ ht).1
  have fit : turn n r t ⊆ «universe» n \ s ↔ s ⊆ t ∨ Disjoint s t := by
    by_cases u : r ∈ t
    · rw [turn,ite_eq_left u]
      constructor
      · intro e
        left
        intro x hx
        by_contra no
        exact (mem_sdiff.mp (e (mem_sdiff.mpr ⟨(h.2.2.1 _ hs).1 hx,no⟩))).2 hx
      rintro (m|m)
      · exact sdiff_subset_sdiff (Subset.refl _) m
      exact False.elim (disjoint_left.mp m hr u)
    rw [turn,ite_eq_right u]
    constructor
    · intro e
      exact .inr (disjoint_right.mpr fun _ hx => (mem_sdiff.mp (e hx)).2)
    rintro (m|m)
    · exact False.elim (u (m hr))
    exact fun _ hx => mem_sdiff.mpr ⟨tn hx,disjoint_right.mp m hx⟩
  simp only [fit,mem_turn jn]
  by_cases e : t = s
  · subst t
    simp [hi,hr,js]
  rcases h.2.2.2 t ht s hs with u|u|u
  · have st : ¬ s ⊆ t := fun w => e (Subset.antisymm u w)
    have d : ¬ Disjoint s t := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by have := (h.2.2.1 _ ht).2.2.1; omega)
      exact fun m => disjoint_right.mp m hx (u hx)
    simp [st,d,e,u,mt (@u j) js]
  · have ts : ¬ t ⊆ s := fun w => e (Subset.antisymm w u)
    simp [ts,e,u,u hi,u hr]
  have ir := disjoint_right.mp u hi
  have rr := disjoint_right.mp u hr
  simp [e,ir,rr,u.symm]

theorem factor (h : binary n F) (hs : s ∈ F)
    {r : ℕ} (hr : r ∈ s) (hi : i ∈ s) (hj : j ∈ «universe» n \ s) :
    weight F i j = mass (below F s) i *
      mass (below (reroot n r F) («universe» n \ s)) j := by
  have eq := sum_congr (s₁ := F) rfl fun t ht => edge_point h hs ht hr hi hj
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,filter_eq',hs,ite_true,card_singleton] at eq
  unfold weight mass below reroot
  rw [filter_filter,filter_filter,filter_image,card_image_iff.mpr ((h.inject r).mono (filter_subset _ _)),
    ← pow_add,one_div,one_div,inv_pow,add_comm 1]
  rw [eq]

end BNNICertificates
