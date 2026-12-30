module

public import Bicomb.OrderBlock

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

/-- Insert a group in bottom-first order at the left or right end. -/
def insertEnd (b : Bool) (u : List ℕ) (v : Word) : Word :=
  if b then u.map some ++ v else v ++ u.reverse.map some

theorem insertEnd_left (u l r : List ℕ) :
    insertEnd true u (markedWord l r) = markedWord (u ++ l) r := by
  simp [insertEnd, markedWord]

theorem insertEnd_right (u l r : List ℕ) :
    insertEnd false u (markedWord l r) = markedWord l (u ++ r) := by
  simp [insertEnd, markedWord]

private theorem insertEnd_perm (b : Bool) (u : List ℕ) (v : Word) :
    (insertEnd b u v).Perm (u.map some ++ v) := by
  cases b
  · exact List.perm_append_comm.trans (((List.reverse_perm u).map some).append_right v)
  · exact List.Perm.refl _

private theorem alphabet_sdiff (x c : Labels) :
    alphabet (x \ c) = alphabet x \ c.image some := by
  ext a
  cases a <;> simp [alphabet]

theorem insertEnd_history_iff {u : List ℕ} {v : Word} {x c : Labels} {b : Bool}
    (hu : u ∈ orders c) (hsub : c ⊆ x) :
    insertEnd b u v ∈ histories x ↔ v ∈ histories (x \ c) := by
  have hm : insertEnd b u v ∈ histories x ↔ u.map some ++ v ∈ histories x := by
    rw [histories, List.mem_permutations, List.mem_permutations]
    exact ⟨(insertEnd_perm b u v).symm.trans, (insertEnd_perm b u v).trans⟩
  rw [hm, mem_histories, mem_histories, alphabet_sdiff]
  refine block_append_iff ((mem_orders.mp hu).1.map (Option.some_injective _)) ?_ ?_
  · rw [List.toFinset_map, (mem_orders.mp hu).2]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp [alphabet, hsub hi]

private theorem erase_block {u : List ℕ} {x c : Labels} (hu : u ∈ orders c) :
    eraseTo (u.map some) (x \ c) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have h : i ∈ c := (mem_orders.mp hu).2 ▸ List.mem_toFinset.mpr hi
  simp [h]

private theorem erase_self {v : Word} {s : Labels} (hv : v ∈ histories s) :
    eraseTo v s = v := by
  apply List.filter_eq_self.mpr
  intro a ha
  have hm : a ∈ alphabet s := (mem_histories.mp hv).2 ▸ List.mem_toFinset.mpr ha
  cases a <;> simp_all [alphabet]

theorem erase_insertEnd {u : List ℕ} {v : Word} {x c : Labels} {b : Bool}
    (hu : u ∈ orders c) (hv : v ∈ histories (x \ c)) :
    eraseTo (insertEnd b u v) (x \ c) = v := by
  have hur : u.reverse ∈ orders c := by simpa [mem_orders] using hu
  have he (w z : Word) (s : Labels) : eraseTo (w ++ z) s = eraseTo w s ++ eraseTo z s :=
    List.filter_append w z
  cases b
  · change eraseTo (v ++ u.reverse.map some) (x \ c) = v
    rw [he, erase_block hur, erase_self hv, List.append_nil]
  · change eraseTo (u.map some ++ v) (x \ c) = v
    rw [he, erase_block hu, erase_self hv, List.nil_append]

private theorem ends_ne {u : List ℕ} {v : Word} {x c : Labels} (hc : c.Nonempty)
    (hu : u ∈ orders c) (hv : v ∈ histories (x \ c)) (z : Word) :
    u.map some ++ v ≠ v ++ z := by
  cases u with
  | nil => simp [mem_orders] at hu; simp [← hu] at hc
  | cons i u =>
    have hi : i ∈ c := (mem_orders.mp hu).2 ▸ List.mem_toFinset.mpr (by simp)
    cases v with
    | nil => simp [histories, List.mem_permutations] at hv
    | cons a v =>
      intro h
      have he : some i = a := (List.cons.inj h).1
      have ha : a ∈ alphabet (x \ c) := (mem_histories.mp hv).2 ▸ List.mem_toFinset.mpr (by simp)
      simp [← he, alphabet, hi] at ha

theorem insertEnd_inj {u u' : List ℕ} {v v' : Word} {b b' : Bool} {x c : Labels}
    (hc : c.Nonempty) (hu : u ∈ orders c) (hv : v ∈ histories (x \ c))
    (hu' : u' ∈ orders c) (hv' : v' ∈ histories (x \ c))
    (he : insertEnd b u v = insertEnd b' u' v') : b = b' ∧ u = u' ∧ v = v' := by
  have he' := congrArg (fun w => eraseTo w (x \ c)) he
  rw [erase_insertEnd hu hv, erase_insertEnd hu' hv'] at he'
  subst v'
  cases b <;> cases b'
  · refine ⟨rfl, List.reverse_injective ((Option.some_injective ℕ).list_map ?_), rfl⟩
    exact List.append_cancel_left he
  · exact False.elim (ends_ne hc hu' hv _ he.symm)
  · exact False.elim (ends_ne hc hu hv _ he)
  · exact ⟨rfl, (Option.some_injective ℕ).list_map (List.append_cancel_right he), rfl⟩

theorem insertEnd_clade {u : List ℕ} {v : Word} {s c : Labels} (b : Bool)
    (hc : 2 ≤ c.card) (hu : u ∈ orders c) (hv : v ∈ histories s) :
    c ∈ tree (insertEnd b u v) := by
  obtain ⟨l, r, rfl, _⟩ := history_arms hv
  cases b
  · rw [insertEnd_right, tree_markedWord]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (comb_block hu hc))
  · rw [insertEnd_left, tree_markedWord]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (comb_block hu hc))

theorem clade_has_end {w : Word} {x c : Labels} (hw : w ∈ histories x) (hc : 2 ≤ c.card)
    (hp : c ⊂ x) (h : c ∈ tree w) :
    ∃ b, ∃ u ∈ orders c, ∃ v ∈ histories (x \ c), insertEnd b u v = w := by
  obtain ⟨l, r, rfl, hn, hm, _, hx⟩ := history_arms hw
  have hne : c ≠ l.toFinset ∪ r.toFinset := hx.symm ▸ (Finset.ssubset_iff_subset_ne.mp hp).2
  rcases (clade_at_ends l r c hc hne hn hm).mp h with ⟨_, he⟩ | ⟨_, he⟩
  · have hu : l.take c.card ∈ orders c :=
      mem_orders.mpr ⟨hn.sublist (List.take_sublist _ _), he⟩
    have hi : insertEnd true (l.take c.card) (markedWord (l.drop c.card) r) = markedWord l r :=
      by rw [insertEnd_left, List.take_append_drop]
    exact ⟨true, _, hu, _, (insertEnd_history_iff (b := true) hu hp.1).mp (hi.symm ▸ hw), hi⟩
  · have hu : r.take c.card ∈ orders c :=
      mem_orders.mpr ⟨hm.sublist (List.take_sublist _ _), he⟩
    have hi : insertEnd false (r.take c.card) (markedWord l (r.drop c.card)) = markedWord l r :=
      by rw [insertEnd_right, List.take_append_drop]
    exact ⟨false, _, hu, _, (insertEnd_history_iff (b := false) hu hp.1).mp (hi.symm ▸ hw), hi⟩

/-- Each survivor word admits a free choice of end and a free order of the group. -/
theorem marked_block_count {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (q : Word → Prop) [DecidablePred q] :
    ((histories x).toFinset.filter (fun w => c ∈ tree w ∧ q (eraseTo w (x \ c)))).card =
      2 * c.card.factorial * (((histories (x \ c)).toFinset.filter q).card) := by
  have hb : (Finset.univ : Finset Bool).card = 2 := by simp
  rw [← orders_length, ← List.toFinset_card_of_nodup (orders_nodup c), ← hb,
    ← Finset.card_product, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => insertEnd p.1.1 p.1.2 p.2)
  · rintro ⟨⟨b, u⟩, v⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h ⊢
    exact ⟨(insertEnd_history_iff h.1.2 hp.1).mpr h.2.1, insertEnd_clade b hc h.1.2 h.2.1, by
      rw [erase_insertEnd h.1.2 h.2.1]
      exact h.2.2⟩
  · rintro ⟨⟨b, u⟩, v⟩ h ⟨⟨b', u'⟩, v'⟩ h' he
    simp only [Finset.mem_product, Finset.mem_filter, List.mem_toFinset] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := insertEnd_inj (b := b) (b' := b') (Finset.card_pos.mp (by omega))
      h.1.2 h.2.1 h'.1.2 h'.2.1 he
    rfl
  · intro w hw
    simp only [Finset.mem_filter, List.mem_toFinset] at hw
    obtain ⟨b, u, hu, v, hv, rfl⟩ := clade_has_end hw.1 hc hp hw.2.1
    have hq := hw.2.2
    rw [erase_insertEnd hu hv] at hq
    exact ⟨((b, u), v), by simp [hu, hv, hq], rfl⟩

end Bicomb
