module

public import Bicomb.Stats

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

namespace Represents

variable {x : Labels} {h : Hierarchy} {l r : List ℕ}

theorem size (hr : Represents x h l r) : x.card = l.length + r.length := by
  rw [← hr.2.2.2.1, Finset.card_union_of_disjoint hr.2.2.1,
    List.toFinset_card_of_nodup hr.1, List.toFinset_card_of_nodup hr.2.1]

theorem swap (hr : Represents x h l r) : Represents x h r l := by
  refine ⟨hr.2.1, hr.1, hr.2.2.1.symm, (Finset.union_comm _ _).trans hr.2.2.2.1, ?_⟩
  rw [← hr.2.2.2.2]
  simp only [arms, fork, Finset.union_comm]

theorem append_nodup (hr : Represents x h l r) : (l ++ r).Nodup := by
  refine List.nodup_append.mpr ⟨hr.1, hr.2.1, ?_⟩
  rintro i hi _ hj rfl
  exact Finset.disjoint_left.mp hr.2.2.1 (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

theorem comb_subset {xs : List ℕ} {a : Labels} (ha : a ∈ comb xs) : a ⊆ xs.toFinset := by
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.singleton_subset_iff.mpr hi
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ h => List.mem_toFinset.mpr (List.take_subset k xs (List.mem_toFinset.mp h))

theorem subset (hr : Represents x h l r) : h ∈ x.powerset.powerset := by
  apply Finset.mem_powerset.mpr
  rw [← hr.2.2.2.2, ← hr.2.2.2.1]
  intro a ha
  apply Finset.mem_powerset.mpr
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Finset.Subset.refl _
  rcases Finset.mem_union.mp ha with hl | hr
  · exact (comb_subset hl).trans Finset.subset_union_left
  · exact (comb_subset hr).trans Finset.subset_union_right

theorem root_mem {xs : List ℕ} (hx : 2 ≤ xs.length) : xs.toFinset ∈ comb xs :=
  Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr
    ⟨xs.length, Finset.mem_Icc.mpr ⟨hx, le_rfl⟩, by rw [List.take_length]⟩

private theorem same_side_impossible {a b : Labels} {xs : List ℕ}
    (ha : a ∈ comb xs) (hb : b ∈ comb xs) (hca : 2 ≤ a.card) (hcb : 2 ≤ b.card)
    (hd : Disjoint a b) : False := by
  have pref {u : Labels} (hu : u ∈ comb xs) (hc : 2 ≤ u.card) :
      ∃ k, 2 ≤ k ∧ k ≤ xs.length ∧ (xs.take k).toFinset = u := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.card_singleton] at hc
      omega
    obtain ⟨k, hk, ek⟩ := Finset.mem_image.mp hu
    exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, ek⟩
  obtain ⟨i, hi, hil, rfl⟩ := pref ha hca
  obtain ⟨j, hj, _, rfl⟩ := pref hb hcb
  cases xs with
  | nil => simp at hil; omega
  | cons z xs =>
    have first (k : ℕ) (hk : 2 ≤ k) : z ∈ ((z :: xs).take k).toFinset := by
      cases k with
      | zero => omega
      | succ k => simp
    exact Finset.disjoint_left.mp hd (first i hi) (first j hj)

private theorem other_side {a b : Labels} (ha : a ∈ comb l) (hb : b ∈ comb r)
    (hd : Disjoint l.toFinset r.toFinset) (hu : a ∪ b = l.toFinset ∪ r.toFinset) :
    a = l.toFinset := by
  refine Finset.Subset.antisymm (comb_subset ha) ?_
  intro i hi
  have hx : i ∈ a ∪ b := hu.symm ▸ Finset.mem_union_left _ hi
  exact (Finset.mem_union.mp hx).resolve_right (fun h =>
    Finset.disjoint_left.mp hd hi (comb_subset hb h))

theorem split_iff (hr : Represents x h l r) (a : Labels) :
    a ∈ h ∧ (x \ a) ∈ h ∧ 2 ≤ a.card ∧ 2 ≤ (x \ a).card ↔
      (2 ≤ l.length ∧ 2 ≤ r.length) ∧ (a = l.toFinset ∨ a = r.toFinset) := by
  have left : x \ l.toFinset = r.toFinset := by
    rw [← hr.2.2.2.1, Finset.union_sdiff_cancel_left hr.2.2.1]
  have right : x \ r.toFinset = l.toFinset := by
    rw [← hr.2.2.2.1, Finset.union_sdiff_cancel_right hr.2.2.1]
  have hcl := List.toFinset_card_of_nodup hr.1
  have hcr := List.toFinset_card_of_nodup hr.2.1
  constructor
  · rintro ⟨ha, hb, hca, hcb⟩
    have has := Finset.mem_powerset.mp (Finset.mem_powerset.mp hr.subset ha)
    have hdis : Disjoint a (x \ a) := Finset.disjoint_sdiff
    have hne : a ≠ x := by
      rintro rfl
      simp at hcb
    have hne' : x \ a ≠ x := by
      intro he
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < a.card)
      exact Finset.disjoint_left.mp hdis hi (he.symm ▸ has hi)
    have sub {u : Labels} (hu : u ∈ h) (hne : u ≠ x) : u ∈ comb l ∨ u ∈ comb r := by
      rw [← hr.2.2.2.2, arms, fork, hr.2.2.2.1, Finset.mem_insert, Finset.mem_union] at hu
      exact hu.resolve_left hne
    have hu : a ∪ (x \ a) = l.toFinset ∪ r.toFinset := by
      rw [Finset.union_comm, Finset.sdiff_union_of_subset has, hr.2.2.2.1]
    have hm : a = l.toFinset ∨ a = r.toFinset := by
      rcases sub ha hne with h | h <;> rcases sub hb hne' with h' | h'
      · exact (same_side_impossible h h' hca hcb hdis).elim
      · exact Or.inl (other_side h h' hr.2.2.1 hu)
      · exact Or.inr (other_side h h' hr.2.2.1.symm (hu.trans (Finset.union_comm _ _)))
      · exact (same_side_impossible h h' hca hcb hdis).elim
    refine ⟨?_, hm⟩
    rcases hm with rfl | rfl
    · rw [left] at hcb
      omega
    · rw [right] at hcb
      omega
  · rintro ⟨⟨hl, hr'⟩, rfl | rfl⟩
    · rw [left, hcl, hcr, ← hr.2.2.2.2]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_mem hl)),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (root_mem hr')), hl, hr'⟩
    · rw [right, hcl, hcr, ← hr.2.2.2.2]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (root_mem hr')),
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_mem hl)), hr', hl⟩

end Represents

theorem branching_iff {x h l r} (hr : Represents x h l r) :
    branching x h ↔ 2 ≤ l.length ∧ 2 ≤ r.length := by
  constructor
  · rintro ⟨a, ha⟩
    exact ((hr.split_iff a).mp ha).1
  · intro hab
    exact ⟨_, (hr.split_iff l.toFinset).mpr ⟨hab, Or.inl rfl⟩⟩

theorem sides_eq {x h l r} (hr : Represents x h l r) (i : ℕ) :
    sides i x h = if 2 ≤ l.length ∧ 2 ≤ r.length then
      (if l.length = i then (1 : ℝ) else 0) + (if r.length = i then 1 else 0) else 0 := by
  let chosen := h.filter fun a => (x \ a) ∈ h ∧ 2 ≤ a.card ∧ 2 ≤ (x \ a).card ∧ a.card = i
  change (chosen.card : ℝ) = _
  have mem (a : Labels) : a ∈ chosen ↔ ((2 ≤ l.length ∧ 2 ≤ r.length) ∧
      (a = l.toFinset ∨ a = r.toFinset)) ∧ a.card = i := by
    rw [← hr.split_iff]
    simp only [chosen, Finset.mem_filter, and_assoc]
  split
  next hLR =>
    have eq : chosen = ({l.toFinset, r.toFinset} : Hierarchy).filter (fun a => a.card = i) := by
      ext a
      simp only [mem, hLR, true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hne : l.toFinset ≠ r.toFinset := by
      have hc := List.toFinset_card_of_nodup hr.1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < l.toFinset.card)
      intro he
      exact Finset.disjoint_left.mp hr.2.2.1 ha (he ▸ ha)
    rw [eq]
    by_cases hl : l.length = i <;> by_cases hr' : r.length = i <;>
      norm_num [Finset.filter_insert, Finset.filter_singleton, List.toFinset_card_of_nodup hr.1,
        List.toFinset_card_of_nodup hr.2.1, hl, hr', hne]
  next hLR =>
    have eq : chosen = ∅ := by ext a; simp [mem, hLR]
    simp [eq]

end Bicomb
