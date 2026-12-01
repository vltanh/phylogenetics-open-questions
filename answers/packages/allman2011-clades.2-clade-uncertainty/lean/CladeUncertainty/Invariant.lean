import CladeUncertainty.Defs

namespace CladeUncertainty
open Finset

variable {α : Type*} [DecidableEq α]

private theorem subset_hits_image (H : Finset (Finset α)) (A C : Finset α)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (dis : Disjoint A C) :
    hits H (outsideSelector A C) a b =
      ((A \ {a, b}).powerset.filter fun S => insert a S ∪ C ∈ H).image
        (fun S => insert a S ∪ C) := by
  ext D
  constructor
  · intro hd
    obtain ⟨dh, keep, da, db⟩ := mem_filter.mp hd
    have outside : D \ A = C := by simpa [outsideSelector] using keep
    let S := (D ∩ A).erase a
    have sub : S ⊆ A \ {a, b} := by
      intro x hx
      obtain ⟨xa, hI⟩ := mem_erase.mp hx
      obtain ⟨xD, xA⟩ := mem_inter.mp hI
      refine mem_sdiff.mpr ⟨xA, ?_⟩
      intro bad
      rcases mem_insert.mp bad with eq | eq
      · exact xa eq
      · have xb : x = b := mem_singleton.mp eq
        exact db (xb ▸ xD)
    have recover : insert a S ∪ C = D := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · rcases mem_insert.mp hx with eq | hs
          · exact eq.symm ▸ da
          · exact (mem_inter.mp (mem_erase.mp hs).2).1
        · exact (mem_sdiff.mp (outside.symm ▸ hx)).1
      · intro hx
        by_cases eq : x = a
        · exact mem_union_left _ (mem_insert.mpr (Or.inl eq))
        by_cases xA : x ∈ A
        · exact mem_union_left _ (mem_insert_of_mem
            (mem_erase.mpr ⟨eq, mem_inter.mpr ⟨hx, xA⟩⟩))
        · exact mem_union_right _ (outside ▸ mem_sdiff.mpr ⟨hx, xA⟩)
    exact mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr sub, recover.symm ▸ dh⟩, recover⟩
  · intro hd
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hd
    obtain ⟨sub, hH⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp sub
    have inside : S ⊆ A := fun x hx => (mem_sdiff.mp (sub hx)).1
    have outside : (insert a S ∪ C) \ A = C := by
      ext x
      constructor
      · intro hx
        obtain ⟨hU, hA⟩ := mem_sdiff.mp hx
        rcases mem_union.mp hU with hS | hC
        · rcases mem_insert.mp hS with eq | hS
          · exact False.elim (hA (eq.symm ▸ ha))
          · exact False.elim (hA (inside hS))
        · exact hC
      · intro hx
        exact mem_sdiff.mpr ⟨mem_union_right _ hx, fun hA => disjoint_left.mp dis hA hx⟩
    refine mem_filter.mpr ⟨hH, ?_, mem_union_left _ (mem_insert_self a S), ?_⟩
    · simpa only [outsideSelector, decide_eq_true_eq] using outside
    · intro hB
      rcases mem_union.mp hB with hB | hB
      · rcases mem_insert.mp hB with eq | hB
        · exact hab eq.symm
        · exact (mem_sdiff.mp (sub hB)).2 (by simp)
      · exact disjoint_left.mp dis hb hB

private theorem inserted_union_injOn (A C : Finset α) (a b : α) (dis : Disjoint A C) :
    Set.InjOn (fun S : Finset α => insert a S ∪ C)
      (↑((A \ {a, b}).powerset) : Set (Finset α)) := by
  have recover (S : Finset α) (sub : S ⊆ A \ {a, b}) :
      ((insert a S ∪ C) \ C).erase a = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨xa, hD⟩ := mem_erase.mp hx
      obtain ⟨hU, hC⟩ := mem_sdiff.mp hD
      rcases mem_union.mp hU with hS | hC'
      · rcases mem_insert.mp hS with eq | hS
        · exact False.elim (xa eq)
        · exact hS
      · exact False.elim (hC hC')
    · intro hx
      have h := mem_sdiff.mp (sub hx)
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨mem_union_left _ (mem_insert_of_mem hx), ?_⟩⟩
      · intro eq
        exact h.2 (eq.symm ▸ (mem_insert_self a {b}))
      · intro hC
        exact disjoint_left.mp dis h.1 hC
  intro S hs T ht same
  have h := congrArg (fun D : Finset α => (D \ C).erase a) same
  simpa only [recover S (mem_powerset.mp hs), recover T (mem_powerset.mp ht)] using h

theorem hit_count_as_subset_sum (H : Finset (Finset α)) (A C : Finset α)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (dis : Disjoint A C) :
    ((hits H (outsideSelector A C) a b).card : ℤ) =
      ∑ S ∈ (A \ {a, b}).powerset, if insert a S ∪ C ∈ H then (1 : ℤ) else 0 := by
  rw [subset_hits_image H A C a b ha hb hab dis]
  rw [card_image_of_injOn (fun S hs T ht eq =>
    inserted_union_injOn A C a b dis (mem_filter.mp hs).1 (mem_filter.mp ht).1 eq)]
  exact natCast_card_filter _ _

/-- The finite score is exactly the original clade invariant on the gene
tree's indicator vector, including its full exponential subset indexing. -/
theorem invariant_eq_clade_score (H : Finset (Finset α)) (A C : Finset α)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (dis : Disjoint A C) :
    invariantScore H A C a b = cladeScore H A C a b := by
  have hp := hit_count_as_subset_sum H A C a b ha hb hab dis
  have hm := hit_count_as_subset_sum H A C b a hb ha hab.symm dis
  have pair : ({b, a} : Finset α) = {a, b} := pair_comm b a
  rw [pair] at hm
  unfold invariantScore cladeScore contrast
  rw [hp, hm, sum_sub_distrib]

end CladeUncertainty
