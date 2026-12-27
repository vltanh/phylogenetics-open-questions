module

public import IntervalRF.Defs

@[expose] public section

namespace IntervalRF

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Representative checks imply collision-freeness on the actual input support. -/
theorem certified_representatives_injective (key : α → β) (rep : β → α)
    (support : Set α) (h : RepresentativesCertified key rep support) :
    CollisionFreeOn key support := by
  intro x hx y hy hxy
  exact (h x hx).trans ((congrArg rep hxy).trans (h y hy).symm)

/-- Count preservation needs injectivity only on the supplied finite support. -/
theorem count_map_on_support (key : α → β) (S : Finset α) (s : Multiset α)
    (hs : ∀ a ∈ s, a ∈ S) (hi : Set.InjOn key (S : Set α)) (x : α) (hx : x ∈ S) :
    (s.map key).count (key x) = s.count x := by
  by_cases hxs : x ∈ s
  · apply Multiset.count_map_eq_count
    · intro a ha b hb hab
      exact hi (hs a ha) (hs b hb) hab
    · exact hxs
  · rw [Multiset.count_eq_zero_of_notMem hxs]
    apply Multiset.count_eq_zero_of_notMem
    intro hmem
    obtain ⟨y, hy, hkey⟩ := Multiset.mem_map.mp hmem
    have heq : y = x := hi (hs y hy) hx hkey
    exact hxs (heq ▸ hy)

/-- A collision-free encoding preserves the exact cardinality of multiset subtraction. -/
theorem card_sub_map (key : α → β) (A B : Multiset α)
    (hi : Set.InjOn key {x | x ∈ A + B}) :
    ((A.map key) - (B.map key)).card = (A - B).card := by
  let S := (A + B).toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ A + B := fun x => Multiset.mem_toFinset
  have hA : ∀ x ∈ A, x ∈ S := by intro x hx; exact (hS x).2 (Multiset.mem_add.mpr (Or.inl hx))
  have hB : ∀ x ∈ B, x ∈ S := by intro x hx; exact (hS x).2 (Multiset.mem_add.mpr (Or.inr hx))
  have hiS : Set.InjOn key (S : Set α) := by
    intro x hx y hy hxy
    exact hi ((hS x).1 hx) ((hS y).1 hy) hxy
  have hsub : ∀ x ∈ A - B, x ∈ S := by
    intro x hx
    exact hA x (Multiset.mem_of_le (Multiset.sub_le_self A B) hx)
  have hmapSub : ∀ y ∈ A.map key - B.map key, y ∈ S.image key := by
    intro y hy
    have hym : y ∈ A.map key := Multiset.mem_of_le (Multiset.sub_le_self _ _) hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hym
    exact Finset.mem_image.mpr ⟨x, hA x hx, rfl⟩
  rw [← Multiset.sum_count_eq_card hmapSub, Finset.sum_image]
  · simp_rw [Multiset.count_sub]
    calc
      ∑ x ∈ S, ((A.map key).count (key x) - (B.map key).count (key x))
          = ∑ x ∈ S, (A.count x - B.count x) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [count_map_on_support key S A hA hiS x hx,
                count_map_on_support key S B hB hiS x hx]
      _ = (A - B).card := by
        simpa only [Multiset.count_sub] using Multiset.sum_count_eq_card hsub
  · exact hiS

/-- The entire multiset RF distance is preserved by a certified key representation. -/
theorem rfTwice_map_of_injOn (key : α → β) (A B : Multiset α)
    (hi : Set.InjOn key {x | x ∈ A + B}) :
    rfTwice (A.map key) (B.map key) = rfTwice A B := by
  unfold rfTwice
  rw [card_sub_map key A B hi, card_sub_map key B A]
  simpa [add_comm] using hi

/-- A returned answer is exact after one representative check per input cluster. -/
theorem certified_rfTwice (key : α → β) (rep : β → α) (A B : Multiset α)
    (h : RepresentativesCertified key rep {x | x ∈ A + B}) :
    rfTwice (A.map key) (B.map key) = rfTwice A B :=
  rfTwice_map_of_injOn key A B (certified_representatives_injective key rep _ h)

end IntervalRF
