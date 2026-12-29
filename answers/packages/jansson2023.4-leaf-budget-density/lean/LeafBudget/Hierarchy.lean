module

public import LeafBudget.Defs

@[expose] public section
namespace LeafBudget

theorem restriction_tree {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hH : TreeOn U H) (hS : S.Nonempty) (hSU : S ⊆ U) :
    TreeOn S (restrict H S) := by
  classical
  rcases hH with ⟨hU, hroot, hsing, hsub, hlam⟩
  have hUS : U ∩ S = S := Finset.inter_eq_right.mpr hSU
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨?_, hS⟩
    exact Finset.mem_image.mpr ⟨U, hroot, hUS⟩
  · intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨?_, Finset.singleton_nonempty x⟩
    apply Finset.mem_image.mpr
    refine ⟨{x}, hsing x (hSU hx), ?_⟩
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hy
      subst y
      exact ⟨rfl, hx⟩
  · intro C hC
    obtain ⟨himage, hne⟩ := Finset.mem_filter.mp hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp himage
    exact ⟨hne, Finset.inter_subset_right⟩
  · intro A hA B hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hA).1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    rcases hlam a ha b hb with hab | hba | hd
    · exact Or.inl (fun x hx => Finset.mem_inter.mpr
        ⟨hab (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
    · exact Or.inr (Or.inl (fun x hx => Finset.mem_inter.mpr
        ⟨hba (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩))
    · right; right
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp hy).1

theorem restriction_display {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hSU : S ⊆ U) (t : Triplet) :
    Displays S (restrict H S) t ↔ support t ⊆ S ∧ Displays U H t := by
  classical
  constructor
  · rintro ⟨htS, C, hC, hl, hr, ho⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
    refine ⟨htS, Finset.Subset.trans htS hSU, A, hA,
      (Finset.mem_inter.mp hl).1, (Finset.mem_inter.mp hr).1, ?_⟩
    intro hout
    apply ho
    exact Finset.mem_inter.mpr ⟨hout, htS (by simp [support])⟩
  · rintro ⟨htS, htU, A, hA, hl, hr, ho⟩
    have hlS : t.left ∈ S := htS (by simp [support])
    have hrS : t.right ∈ S := htS (by simp [support])
    refine ⟨htS, A ∩ S, ?_, Finset.mem_inter.mpr ⟨hl, hlS⟩,
      Finset.mem_inter.mpr ⟨hr, hrS⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, hA, rfl⟩,
        ⟨t.left, Finset.mem_inter.mpr ⟨hl, hlS⟩⟩⟩
    · exact fun h => ho (Finset.mem_inter.mp h).1

theorem complete_tree {S : Finset ℕ} {F : Finset (Finset ℕ)}
    (hS : S.Nonempty) (hF : ∀ C ∈ F, C.Nonempty ∧ C ⊆ S)
    (hlam : Laminar F) : TreeOn S (complete S F) := by
  classical
  have member : ∀ C ∈ complete S F, C = S ∨ C ∈ F ∨ ∃ x ∈ S, C = {x} := by
    intro C hC
    rcases Finset.mem_insert.mp hC with h | h
    · exact Or.inl h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inr (Or.inl h)
      · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        exact Or.inr (Or.inr ⟨x, hx, heq.symm⟩)
  have sub : ∀ C ∈ complete S F, C.Nonempty ∧ C ⊆ S := by
    intro C hC
    rcases member C hC with rfl | h | ⟨x, hx, rfl⟩
    · exact ⟨hS, Finset.Subset.refl _⟩
    · exact hF C h
    · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
  have single : ∀ (x : ℕ) (B : Finset ℕ),
      {x} ⊆ B ∨ B ⊆ {x} ∨ Disjoint ({x} : Finset ℕ) B := by
    intro x B
    by_cases hx : x ∈ B
    · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))
  refine ⟨hS, by simp [complete], ?_, sub, ?_⟩
  · intro x hx
    simp only [complete, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  · intro A hA B hB
    rcases member A hA with rfl | ha | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl (sub B hB).2)
    · rcases member B hB with rfl | hb | ⟨y, hy, rfl⟩
      · exact Or.inl (hF A ha).2
      · exact hlam A ha B hb
      · rcases single y A with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
    · exact single x B

theorem caterpillar_tree {S : Finset ℕ} (hS : S.Nonempty) :
    TreeOn S (caterpillar S) := by
  classical
  apply complete_tree hS
  · intro C hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl⟩⟩, Finset.filter_subset _ _⟩
  · intro A hA B hB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    rcases le_total i j with hij | hji
    · right; left
      intro x hx
      obtain ⟨hxS, hjx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, le_trans hij hjx⟩
    · left
      intro x hx
      obtain ⟨hxS, hix⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxS, le_trans hji hix⟩

theorem caterpillar_display {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    Displays S (caterpillar S) ⟨b, c, a⟩ := by
  classical
  refine ⟨?_, S.filter (fun x => b ≤ x), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · apply Finset.mem_insert.mpr
    right
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
  · exact Finset.mem_filter.mpr ⟨hc, le_of_lt hbc⟩
  · intro h
    exact (not_le_of_gt hab) (Finset.mem_filter.mp h).2

end LeafBudget
