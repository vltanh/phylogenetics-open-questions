module

public import Bicomb.OrderSampling

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

/-- Removing an initial block of distinct symbols leaves the complementary alphabet. -/
theorem block_append_iff {α : Type} [DecidableEq α] {u v : List α} {x c : Finset α}
    (hu : u.Nodup) (he : u.toFinset = c) (hsub : c ⊆ x) :
    ((u ++ v).Nodup ∧ (u ++ v).toFinset = x) ↔ v.Nodup ∧ v.toFinset = x \ c := by
  rw [List.nodup_append, List.toFinset_append]
  constructor
  · rintro ⟨⟨_, hv, hd⟩, rfl⟩
    refine ⟨hv, ?_⟩
    rw [← he]
    ext a
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => ⟨Or.inr h, fun h' => hd _ h' _ h rfl⟩, fun h => h.1.resolve_left h.2⟩
  · rintro ⟨hv, hv'⟩
    refine ⟨⟨hu, hv, ?_⟩, by rw [he, hv', Finset.union_sdiff_of_subset hsub]⟩
    rintro a ha b hb rfl
    have ha' := List.mem_toFinset.mpr ha
    have hb' := List.mem_toFinset.mpr hb
    rw [he] at ha'
    rw [hv'] at hb'
    exact (Finset.mem_sdiff.mp hb').2 ha'

theorem append_order_iff {u v : List ℕ} {x c : Labels} (hu : u ∈ orders c) (hsub : c ⊆ x) :
    u ++ v ∈ orders x ↔ v ∈ orders (x \ c) := by
  rw [mem_orders, mem_orders]
  exact block_append_iff (mem_orders.mp hu).1 (mem_orders.mp hu).2 hsub

theorem erase_append_order {u v : List ℕ} {x c : Labels}
    (hu : u ∈ orders c) (hv : v ∈ orders (x \ c)) :
    ((u ++ v).filter fun i => decide (i ∈ x \ c)) = v := by
  rw [List.filter_append]
  have hu' : (u.filter fun i => decide (i ∈ x \ c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have h : i ∈ c := (mem_orders.mp hu).2 ▸ List.mem_toFinset.mpr hi
    simp [h]
  rw [hu', List.nil_append, List.filter_eq_self]
  intro i hi
  exact decide_eq_true ((mem_orders.mp hv).2 ▸ List.mem_toFinset.mpr hi)

theorem comb_block {u v : List ℕ} {c : Labels} (hu : u ∈ orders c) (hc : 2 ≤ c.card) :
    c ∈ comb (u ++ v) := by
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨u.length, Finset.mem_Icc.mpr ⟨by rw [order_length hu]; exact hc,
    by simp⟩, ?_⟩
  rw [List.take_append_of_le_length (le_refl _), List.take_length, (mem_orders.mp hu).2]

theorem comb_has_block {l : List ℕ} {x c : Labels} (hl : l ∈ orders x) (hc : 2 ≤ c.card)
    (hsub : c ⊆ x) (h : c ∈ comb l) :
    ∃ u ∈ orders c, ∃ v ∈ orders (x \ c), u ++ v = l := by
  obtain ⟨hn, _⟩ := mem_orders.mp hl
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    simp at hc
  · obtain ⟨k, _, he⟩ := Finset.mem_image.mp h
    have hu : l.take k ∈ orders c := mem_orders.mpr ⟨hn.sublist (List.take_sublist _ _), he⟩
    refine ⟨l.take k, hu, l.drop k, (append_order_iff hu hsub).mp ?_, List.take_append_drop _ _⟩
    rwa [List.take_append_drop]

theorem comb_block_count {x c : Labels} (hc : 2 ≤ c.card) (hsub : c ⊆ x)
    (q : List ℕ → Prop) [DecidablePred q] :
    ((orders x).toFinset.filter (fun l => c ∈ comb l ∧
      q (l.filter fun i => decide (i ∈ x \ c)))).card =
      c.card.factorial * (((orders (x \ c)).toFinset.filter q).card) := by
  rw [← orders_length, ← List.toFinset_card_of_nodup (orders_nodup c), ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => p.1 ++ p.2)
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h ⊢
    exact ⟨(append_order_iff h.1 hsub).mpr h.2.1, comb_block h.1 hc, by
      rw [erase_append_order h.1 h.2.1]
      exact h.2.2⟩
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' he
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h h'
    exact Prod.ext_iff.mpr (List.append_inj he ((order_length h.1).trans (order_length h'.1).symm))
  · intro l hl
    simp only [Finset.mem_filter, List.mem_toFinset] at hl
    obtain ⟨u, hu, v, hv, rfl⟩ := comb_has_block hl.1 hc hsub hl.2.1
    have hq := hl.2.2
    rw [erase_append_order hu hv] at hq
    exact ⟨(u, v), by simp [hu, hv, hq], rfl⟩

end Bicomb
