module

public import TomCompletion.Triple

@[expose] public section
namespace TomCompletion

noncomputable section

variable {V : Type*} [SemilatticeInf V] {X : Set V}

theorem parent_label [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {p v : V} (hp : p ⋖ v) : ∃ c : X, v ⊓ c.val = p := by
  by_cases hm : p ∈ X
  · exact ⟨⟨p, hm⟩, inf_eq_right.mpr hp.le⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hX.2 p hm
  obtain ⟨w, hw, hne⟩ : ∃ w, p ⋖ w ∧ v ≠ w := by
    by_cases he : v = x
    · exact ⟨y, hy, he.symm ▸ hxy⟩
    · exact ⟨x, hx, he⟩
  obtain ⟨⟨c, d⟩, hcd⟩ := pair_coverage hb hX w
  change c.val ⊓ d.val = w at hcd
  have he : (v ⊓ c.val) ⊓ d.val = p := by
    rw [inf_assoc, hcd, inf_upper_covers hp hw hne]
  rcases hb v c.val d.val with h | h | h
  · exact ⟨c, h.symm.trans he⟩
  · exact ⟨d, h.symm.trans he⟩
  · exact False.elim (hw.ne (he.symm.trans (h.trans hcd)))

theorem parent_on_list [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {p : V} {a b : X} (hp : p ⋖ a.val ⊓ b.val) :
    onList a b p := by
  obtain ⟨c, hc⟩ := parent_label hb hX hp
  refine ⟨hp.lt, ?_⟩
  rcases hb a.val b.val c.val with h | h | h
  · exact False.elim (hp.ne (hc.symm.trans h))
  · exact ⟨a, c, .inl rfl, h.symm.trans hc⟩
  · exact ⟨b, c, .inr rfl, h.symm.trans hc⟩

theorem list_maximum [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {a b : X} {p : V} (hp : onList a b p)
    (hmax : ∀ u, onList a b u → Hhat u ≤ Hhat p) : p ⋖ a.val ⊓ b.val := by
  apply maximal_height_parent hstrict hp.1
  intro u hu
  obtain ⟨w, huw, hw⟩ := exists_le_covBy_of_lt hu
  exact (hstrict.monotone huw).trans (hmax w (parent_on_list hb hX hw))

theorem list_second [Fintype V] [OrderBot V] (hb : BreadthTwo (V := V))
    (hX : Base X) {Hhat : V → ℝ} (hstrict : StrictMono Hhat)
    {a b : X} {p q t : V} (hpq : TwoParents p q (a.val ⊓ b.val))
    (ht : onList a b t) (htp : ¬ t ≤ p)
    (hmax : ∀ u, onList a b u → ¬ u ≤ p → Hhat u ≤ Hhat t) : t = q := by
  apply second_parent_selection hstrict hpq ht.1 htp
  intro u hu hup
  obtain ⟨w, huw, hw⟩ := exists_le_covBy_of_lt hu
  exact (hstrict.monotone huw).trans
    (hmax w (parent_on_list hb hX hw) fun h => hup (huw.trans h))

theorem witness_meet {a b x c : X} (hx : x = a ∨ x = b)
    (hp : x.val ⊓ c.val ≤ a.val ⊓ b.val) :
    (a.val ⊓ b.val) ⊓ c.val = x.val ⊓ c.val := by
  apply le_antisymm _ (le_inf hp inf_le_right)
  have hv : a.val ⊓ b.val ≤ x.val := by
    rcases hx with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  exact inf_le_inf_right _ hv

theorem witness_intersection (hb : BreadthTwo (V := V))
    {a b x y c d : X} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hpq : TwoParents (x.val ⊓ c.val) (y.val ⊓ d.val) (a.val ⊓ b.val)) :
    (x.val ⊓ c.val) ⊓ (y.val ⊓ d.val) = c.val ⊓ d.val := by
  let p := x.val ⊓ c.val
  let q := y.val ⊓ d.val
  have hpl := hpq.2.1
  have hql := hpq.2.2.1
  have hc := witness_meet hx hpl.le
  have hd := witness_meet hy hql.le
  have h : (a.val ⊓ b.val ⊓ c.val) ⊓ d.val = p ⊓ q := by
    dsimp [p, q]
    rw [hc, ← hd, ← inf_assoc _ (a.val ⊓ b.val) d.val, inf_eq_left.mpr hpl.le]
  rcases hb (a.val ⊓ b.val) c.val d.val with he | he | he
  · have hp : p ≤ q := inf_eq_left.mp (h.symm.trans (he.trans hc))
    exact False.elim (hpq.1 ((hpl.eq_or_eq hp hql.le).resolve_right hql.ne).symm)
  · have hq : q ≤ p := inf_eq_right.mp (h.symm.trans (he.trans hd))
    exact False.elim (hpq.1 ((hql.eq_or_eq hq hpl.le).resolve_right hpl.ne))
  · exact h.symm.trans he

end

end TomCompletion
