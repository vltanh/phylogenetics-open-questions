import MultistateParsimony.Defs

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

@[simp] theorem erase_toggle (A : Finset α) (x : α) :
    (toggle A x).erase x = A.erase x := by
  by_cases hx : x ∈ A <;> simp [toggle, hx]

/-- An erasure fiber consists of a set without x and the same set with x. -/
theorem erase_fiber (A : Finset α) (x : α) :
    A = A.erase x ∨ A = insert x (A.erase x) := by
  by_cases hx : x ∈ A
  · exact Or.inr (Finset.insert_erase hx).symm
  · exact Or.inl (Finset.erase_eq_of_notMem hx).symm

theorem erase_eq_cases {A B : Finset α} {x : α}
    (h : A.erase x = B.erase x) : B = A ∨ B = toggle A x := by
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
  · left
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x (A.erase x) := by rw [h]
      _ = A := insert_erase hx
  · right
    simpa [toggle, hx, erase_eq_of_notMem hy] using h.symm
  · right
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x A := by rw [← h, erase_eq_of_notMem hx]
      _ = toggle A x := by simp [toggle, hx]
  · left
    simpa [erase_eq_of_notMem hx, erase_eq_of_notMem hy] using h.symm

theorem mem_deck_iff (S : SplitSystem α) (x : α) (A : Finset α) :
    (x,A) ∈ deck S ↔ ∃ B ∈ S, B.erase x = A := by
  constructor
  · intro h
    obtain ⟨⟨y,B⟩,hmem,heq⟩ := mem_image.mp h
    have hy : y = x := congrArg Prod.fst heq
    subst y
    exact ⟨B,(mem_product.mp hmem).2,congrArg Prod.snd heq⟩
  · rintro ⟨B,hB,h⟩
    apply mem_image.mpr
    exact ⟨(x,B),mem_product.mpr ⟨mem_univ _,hB⟩,Prod.ext rfl h⟩

/-- A missing oriented split can reappear after deleting x only by toggling x. -/
theorem repaired_iff {S : SplitSystem α} {A : Finset α} (hA : A ∉ S) (x : α) :
    (x,A.erase x) ∈ deck S ↔ toggle A x ∈ S := by
  rw [mem_deck_iff]
  constructor
  · rintro ⟨B,hB,h⟩
    rcases erase_eq_cases h.symm with hBA | hBA
    · exact False.elim (hA (hBA ▸ hB))
    · exact hBA ▸ hB
  · intro h
    exact ⟨toggle A x,h,erase_toggle A x⟩

private theorem third_point {A : Finset α} (hA : 3 ≤ A.card)
    (x y : α) : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  have h1 : A.card ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · have hh := card_erase_add_one hx
      omega
    · rw [erase_eq_of_notMem hx]
      omega
  have h2 : (A.erase x).card ≤ ((A.erase x).erase y).card + 1 := by
    by_cases hy : y ∈ A.erase x
    · have hh := card_erase_add_one hy
      omega
    · rw [erase_eq_of_notMem hy]
      omega
  have hpos : 0 < ((A.erase x).erase y).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  exact ⟨z,mem_of_mem_erase (mem_of_mem_erase hz),
    (mem_erase.mp (mem_of_mem_erase hz)).1,(mem_erase.mp hz).1⟩

/-- Erasing different members from a side of size at least three gives
incompatible splits.  This is the entire repair-count mechanism. -/
theorem incompatible_erases {A : Finset α} (hA : 3 ≤ A.card)
    (hproper : A ≠ univ) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : ¬Compatible (A.erase x) (A.erase y) := by
  obtain ⟨z,hz,hzx,hzy⟩ := third_point hA x y
  intro h
  rcases h with h | h | h | h
  · have hyx : y ∈ A.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
    have := h hyx
    simpa using this
  · have hxy' : x ∈ A.erase y := mem_erase.mpr ⟨hxy,hx⟩
    have := h hxy'
    simpa using this
  · exact (Finset.disjoint_left.mp h)
      (mem_erase.mpr ⟨hzx,hz⟩) (mem_erase.mpr ⟨hzy,hz⟩)
  · apply hproper
    apply Finset.eq_univ_iff_forall.mpr
    intro w
    have hw : w ∈ A.erase x ∪ A.erase y := by rw [h]; simp
    rcases mem_union.mp hw with hw | hw
    · exact mem_of_mem_erase hw
    · exact mem_of_mem_erase hw

/-- Inserting different members of a complementary side of size at least
three also gives incompatible splits. -/
theorem incompatible_inserts {A : Finset α} (hA : A.Nonempty)
    (hC : 3 ≤ (complement A).card) {x y : α}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    ¬Compatible (insert x A) (insert y A) := by
  obtain ⟨z,hz,hzx,hzy⟩ := third_point hC x y
  have hzA : z ∉ A := (mem_sdiff.mp hz).2
  obtain ⟨a,ha⟩ := hA
  intro h
  rcases h with h | h | h | h
  · have hh := h (mem_insert_self x A)
    exact (mem_insert.mp hh).elim hxy hx
  · have hh := h (mem_insert_self y A)
    exact (mem_insert.mp hh).elim (Ne.symm hxy) hy
  · exact (Finset.disjoint_left.mp h) (mem_insert_of_mem ha) (mem_insert_of_mem ha)
  · have hh : z ∈ insert x A ∪ insert y A := by rw [h]; simp
    simp only [mem_union,mem_insert] at hh
    exact hh.elim (fun hh => hh.elim hzx hzA) (fun hh => hh.elim hzy hzA)

theorem inside_repairs_le_one (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : 3 ≤ A.card) (hproper : A ≠ univ) :
    ((repairs S A).filter (fun x => x ∈ A)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxA := (mem_filter.mp hx).2
  have hyA := (mem_filter.mp hy).2
  have hxS : A.erase x ∈ S := by
    simpa [repairs,toggle,hxA] using (mem_filter.mp (mem_filter.mp hx).1).2
  have hyS : A.erase y ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp (mem_filter.mp hy).1).2
  by_contra hxy
  exact incompatible_erases hA hproper hxA hyA hxy (hS _ hxS _ hyS)

theorem outside_repairs_le_one (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : A.Nonempty) (hC : 3 ≤ (complement A).card) :
    ((repairs S A).filter (fun x => x ∉ A)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxA := (mem_filter.mp hx).2
  have hyA := (mem_filter.mp hy).2
  have hxS : insert x A ∈ S := by
    simpa [repairs,toggle,hxA] using (mem_filter.mp (mem_filter.mp hx).1).2
  have hyS : insert y A ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp (mem_filter.mp hy).1).2
  by_contra hxy
  exact incompatible_inserts hA hC hxA hyA hxy (hS _ hxS _ hyS)

/-- At least five taxa is sharp: a missing quartet split has four repairs. -/
theorem at_most_three_repairs (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : Internal A) (hn : 5 ≤ Fintype.card α) :
    (repairs S A).card ≤ 3 := by
  have hsum : A.card + (complement A).card = Fintype.card α := by
    rw [complement, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have ha := Finset.card_le_univ A
    omega
  have hproper : A ≠ univ := by
    intro h
    simpa [h,complement] using hA.2
  have ha := hA.1
  have hc := hA.2
  have hnon : A.Nonempty := card_pos.mp (by omega)
  have split : ((repairs S A).filter (fun x => x ∈ A)).card +
      ((repairs S A).filter (fun x => x ∉ A)).card = (repairs S A).card := by
    simpa using Finset.card_filter_add_card_filter_not (s := repairs S A)
      (fun x => x ∈ A)
  have inbd : ((repairs S A).filter (fun x => x ∈ A)).card ≤ A.card :=
    card_le_card (fun x hx => (mem_filter.mp hx).2)
  have outbd : ((repairs S A).filter (fun x => x ∉ A)).card ≤ (complement A).card :=
    card_le_card (fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  by_cases ha3 : 3 ≤ A.card
  · have hi := inside_repairs_le_one S hS A ha3 hproper
    by_cases hc3 : 3 ≤ (complement A).card
    · have ho := outside_repairs_le_one S hS A hnon hc3
      omega
    · omega
  · have hc3 : 3 ≤ (complement A).card := by omega
    have ho := outside_repairs_le_one S hS A hnon hc3
    omega

end MultistateParsimony
