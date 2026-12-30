module

public import LocusQuartets.RootNodes

@[expose] public noncomputable section

namespace LocusQuartets.Root

open scoped Classical

/-- Number of mergers remaining in a proposed completion. An extant
subtree needs no further internal mergers. -/
def pending (F : Finset Tree) : Tree → ℕ
  | .leaf _ => 0
  | .join l r => if l.join r ∈ F then 0 else pending F l + pending F r + 1

/-- Number of interleavings above the current forest inside one subtree. -/
def ways (F : Finset Tree) : Tree → ℕ
  | .leaf i => if Tree.leaf i ∈ F then 1 else 0
  | .join l r => if l.join r ∈ F then 1 else
      (pending F l + pending F r).choose (pending F l) * ways F l * ways F r

/-- Every extant tree must occur as a subtree of the proposed history. -/
def completions (F : Finset Tree) (t : Tree) : ℕ :=
  if F ⊆ t.nodes then ways F t else 0

theorem pending_done {F : Finset Tree} {t : Tree} (h : t ∈ F) : pending F t = 0 := by
  cases t <;> simp [pending, h]

theorem ways_done {F : Finset Tree} {t : Tree} (h : t ∈ F) : ways F t = 1 := by
  cases t <;> simp [ways, h]

theorem ways_zero {F : Finset Tree} {t : Tree} (h : pending F t = 0) :
    ways F t = if t ∈ F then 1 else 0 := by
  cases t with
  | leaf => rfl
  | join l r =>
    by_cases ht : l.join r ∈ F
    · simp [ways, ht]
    · simp [pending, ht] at h

theorem pending_initial (m : ℕ) (t : Tree) : pending (initial m) t = t.mergers := by
  induction t with
  | leaf => rfl
  | join l r il ir =>
    have hn : l.join r ∉ initial m := by simp [initial]
    rw [pending, ite_eq_right hn, il, ir, Tree.mergers]

theorem ways_initial {m : ℕ} {t : Tree}
    (h : ∀ i, Tree.leaf i ∈ t.nodes → Tree.leaf i ∈ initial m) :
    ways (initial m) t = Fintype.card t.Ranking := by
  induction t with
  | leaf i =>
    rw [ways, ite_eq_left (h _ (Tree.root_mem _))]
    exact Fintype.card_unit.symm
  | join l r il ir =>
    have hn : l.join r ∉ initial m := by simp [initial]
    rw [ways, ite_eq_right hn, Tree.card_ranking, pending_initial, pending_initial, il, ir,
      Nat.mul_assoc]
    · intro i hi
      exact h i (by rw [Tree.nodes]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
    · intro i hi
      exact h i (by rw [Tree.nodes]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))

theorem Tree.On.initial_mem {m : ℕ} {t : Tree} (h : t.On m) {i : ℕ}
    (hi : Tree.leaf i ∈ t.nodes) : Tree.leaf i ∈ initial m := by
  obtain ⟨hl,hs⟩ := h.node hi
  have hh := hl.merger_count.symm
  change size i = 1 at hh
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ((lineages_card i).trans hh)
  have he : 2^j = i := by
    apply lineages.injective
    rw [hj]
    simp [lineages]
  exact Finset.mem_image.mpr ⟨j, hs (by change j ∈ lineages i; simp [hj]), by rw [he]⟩

theorem completions_initial {m d : ℕ} {t : History} (h : t ∈ histories d m) :
    completions (initial m) t.2 = t.1 := by
  have ht := shape_on (m := m) (d := d) (t := t.2) (List.mem_map.mpr ⟨t,h,rfl⟩)
  rw [completions, ite_eq_left ht.initial_subset, ways_initial, (history_rank h).2]
  exact fun _ hi => ht.initial_mem hi

theorem step_subset {F : Finset Tree} {x y t : Tree} :
    step F x y ⊆ t.nodes ↔ F ⊆ t.nodes ∧ orderedJoin x y ∈ t.nodes := by
  constructor
  · intro h
    have hj := h (Finset.mem_insert_self (orderedJoin x y) _)
    refine ⟨?_, hj⟩
    intro u hu
    by_cases hx : u = x
    · rw [hx]
      exact Tree.node_trans hj (ordered_children x y).1
    by_cases hy : u = y
    · rw [hy]
      exact Tree.node_trans hj (ordered_children x y).2
    exact h (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hy,Finset.mem_erase.mpr ⟨hx,hu⟩⟩))
  · rintro ⟨h,hj⟩ u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hj
    exact h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))

theorem local_eq {F G : Finset Tree} {t : Tree}
    (h : ∀ u ∈ t.nodes, u ∈ F ↔ u ∈ G) :
    pending F t = pending G t ∧ ways F t = ways G t := by
  induction t with
  | leaf i => simp only [pending, ways, h _ (Tree.root_mem _), and_self]
  | join l r il ir =>
    have hl := il fun u hu => h u (by
      rw [Tree.nodes]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
    have hr := ir fun u hu => h u (by
      rw [Tree.nodes]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))
    simp only [pending, ways, h _ (Tree.root_mem _), hl.1, hl.2, hr.1, hr.2, and_self]

theorem untouched {F : Finset Tree} {l r x y : Tree}
    (hs : Disjoint l.nodes r.nodes) (h : orderedJoin x y ∈ l.nodes) :
    pending (step F x y) r = pending F r ∧ ways (step F x y) r = ways F r := by
  apply local_eq
  intro u hu
  have ne : ∀ z ∈ l.nodes, u ≠ z :=
    fun z hz e => Finset.disjoint_left.mp hs hz (e ▸ hu)
  simp [step, ne _ h, ne _ (Tree.node_trans h (ordered_children x y).1),
    ne _ (Tree.node_trans h (ordered_children x y).2)]

theorem children_of_merge {F : Finset Tree} {x y l r : Tree}
    (hp : (x,y) ∈ F.offDiag) (h : orderedJoin x y = l.join r) : l ∈ F ∧ r ∈ F := by
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
  unfold orderedJoin at h
  split at h <;> cases h <;> exact ⟨by assumption, by assumption⟩

theorem pending_step {F : Finset Tree} {x y t : Tree} {m : ℕ}
    (hf : Forest F) (hp : (x,y) ∈ F.offDiag) (ht : t.On m)
    (h : orderedJoin x y ∈ t.nodes) : pending F t = pending (step F x y) t + 1 := by
  induction ht with
  | leaf i =>
    rw [Tree.nodes, Finset.mem_singleton] at h
    unfold orderedJoin at h
    split at h <;> contradiction
  | @join m a b l r _ hd _ hl hr il ir =>
    have hn := hf.unfinished hp h
    rw [pending, ite_eq_right hn]
    by_cases he : orderedJoin x y = l.join r
    · obtain ⟨h₁,h₂⟩ := children_of_merge hp he
      rw [pending_done h₁, pending_done h₂, pending_done (show l.join r ∈ step F x y from
        Finset.mem_insert.mpr (Or.inl he.symm))]
    have hn' : l.join r ∉ step F x y := by simp [step, Ne.symm he, hn]
    rw [pending, ite_eq_right hn']
    have hs := Tree.nodes_disjoint hl hr hd
    rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at h
    rcases h with eq|h|h
    · contradiction
    · rw [(untouched hs h).1, il h]
      omega
    · rw [(untouched hs.symm h).1, ir h]
      omega

end LocusQuartets.Root
