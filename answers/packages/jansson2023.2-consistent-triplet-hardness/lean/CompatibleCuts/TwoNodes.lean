module

public import CompatibleCuts.Hierarchy
public import CompatibleCuts.ColorRefinement

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem twoTree_valid (c : V → Fin 2) (hc : Function.Surjective c) :
    IsTree (twoTree c) ∧ (twoTree c).card = 2 := by
  classical
  have hne : block c 0 ≠ (univ : Finset (Taxon V)) :=
    block_ne_root c hc (by simp) 0
  constructor
  · refine ⟨by simp [twoTree], ?_, ?_⟩
    · intro A hA
      simp only [twoTree, mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact (block_large c hc 0).trans (card_le_card (subset_univ _))
      · exact block_large c hc 0
    · intro A hA B hB
      simp only [twoTree, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact Or.inl Subset.rfl
      · exact Or.inr (Or.inl (subset_univ _))
      · exact Or.inl (subset_univ _)
      · exact Or.inl Subset.rfl
  · simp [twoTree, Ne.symm hne]

theorem twoTree_private_display (c : V → Fin 2) (u v : V) :
    PrivateDisplay (twoTree c) u v ↔ c u = 0 ∧ c v ≠ 0 := by
  simp [PrivateDisplay, Displays, twoTree, mem_block]

theorem twoTree_score (c : V → Fin 2) (E : Finset (V × V)) :
    score (twoTree c) E = cutScore E c := by
  classical
  apply sum_congr rfl
  intro uv _
  simp only [twoTree_private_display]
  generalize hu : c uv.1 = a
  generalize hv : c uv.2 = b
  fin_cases a <;> fin_cases b <;> simp [indicator]

/-- Every tree with two internal nodes has one proper internal cluster. -/
theorem two_node_form (H : Hierarchy V) (hH : IsTree H) (hcard : H.card = 2) :
    ∃ A : Finset (Taxon V), A ≠ univ ∧ H = {univ, A} := by
  classical
  have hc : (H.erase univ).card = 1 := by
    rw [card_erase_of_mem hH.1, hcard]
  obtain ⟨A, hA⟩ := card_eq_one.mp hc
  have hm : A ∈ H.erase univ := hA.symm ▸ mem_singleton_self A
  refine ⟨A, (mem_erase.mp hm).1, ?_⟩
  calc
    H = insert univ (H.erase univ) := (insert_erase hH.1).symm
    _ = {univ, A} := by rw [hA]

theorem two_node_extract (H : Hierarchy V) (hH : IsTree H) (hcard : H.card = 2)
    (E : Finset (V × V)) :
    ∃ c : V → Fin 2, score H E ≤ cutScore E c := by
  classical
  obtain ⟨A, _, rfl⟩ := two_node_form H hH hcard
  let c : V → Fin 2 := fun v => if (v, false) ∈ A then 0 else 1
  refine ⟨c, sum_le_sum (fun uv _ => ?_)⟩
  simp only [PrivateDisplay, Displays, mem_insert, mem_singleton]
  by_cases hua : (uv.1, false) ∈ A <;>
    by_cases hub : (uv.1, true) ∈ A <;>
    by_cases hva : (uv.2, false) ∈ A <;>
    by_cases hvb : (uv.2, true) ∈ A <;>
    simp [indicator, c, hua, hub, hva, hvb]

theorem two_node_construct (E : Finset (V × V)) (c : V → Fin 2)
    (hn : 2 ≤ Fintype.card V) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = 2 ∧ cutScore E c ≤ score H E := by
  obtain ⟨d, hd, hscore⟩ := exists_surjective_cut E c (by simpa using hn)
  exact ⟨twoTree d, (twoTree_valid d hd).1, (twoTree_valid d hd).2,
    by simpa only [twoTree_score] using hscore⟩

end CompatibleCuts
