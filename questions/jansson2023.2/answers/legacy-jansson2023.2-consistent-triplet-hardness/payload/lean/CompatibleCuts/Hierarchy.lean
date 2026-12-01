import CompatibleCuts.Defs

namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp] theorem mem_block {C : Type*} [DecidableEq C]
    (c : V → C) (i : C) (v : V) (b : Bool) :
    (v, b) ∈ block c i ↔ c v = i := by simp [block]

theorem block_large {C : Type*} [DecidableEq C] (c : V → C)
    (hc : Function.Surjective c) (i : C) : 2 ≤ (block c i).card := by
  obtain ⟨v, hv⟩ := hc i
  have hpair : ({(v, false), (v, true)} : Finset (Taxon V)) ⊆ block c i := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa using hv
  have h := card_le_card hpair
  simpa using h

theorem blocks_injective {C : Type*} [DecidableEq C] (c : V → C)
    (hc : Function.Surjective c) : Function.Injective (block c) := by
  intro i j hij
  obtain ⟨v, hv⟩ := hc i
  have hm : (v, false) ∈ block c j := hij ▸ (mem_block c i v false).2 hv
  exact hv.symm.trans ((mem_block c j v false).1 hm)

theorem block_ne_root {C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) (hc : Function.Surjective c) (hC : 2 ≤ Fintype.card C) (i : C) :
    block c i ≠ (univ : Finset (Taxon V)) := by
  have htwo : 1 < (univ : Finset C).card := by
    rw [card_univ]
    omega
  obtain ⟨j, _, hji⟩ := exists_mem_ne htwo i
  obtain ⟨v, hv⟩ := hc j
  intro heq
  have hm : (v, false) ∈ block c i := heq.symm ▸ mem_univ (v, false)
  exact hji (hv.symm.trans ((mem_block c i v false).1 hm))

theorem starTree_valid {C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) (hc : Function.Surjective c) (hC : 2 ≤ Fintype.card C) :
    IsTree (starTree c) := by
  classical
  refine ⟨mem_insert_self .., ?_, ?_⟩
  · intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · obtain ⟨i⟩ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
      exact (block_large c hc i).trans (card_le_card (subset_univ _))
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact block_large c hc i
  · intro A hA B hB
    rcases mem_insert.mp hA with rfl | hA
    · exact Or.inr (Or.inl (subset_univ _))
    rcases mem_insert.mp hB with rfl | hB
    · exact Or.inl (subset_univ _)
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    by_cases hij : i = j
    · exact Or.inl (hij ▸ Subset.rfl)
    · right; right
      apply disjoint_left.mpr
      intro x hx hy
      have hi : c x.1 = i := by simpa [block] using hx
      have hj : c x.1 = j := by simpa [block] using hy
      exact hij (hi.symm.trans hj)

theorem starTree_card {C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) (hc : Function.Surjective c) (hC : 2 ≤ Fintype.card C) :
    (starTree c).card = Fintype.card C + 1 := by
  classical
  have hroot : (univ : Finset (Taxon V)) ∉ univ.image (block c) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun i => block_ne_root c hc hC i
  rw [starTree, card_insert_of_notMem hroot,
    card_image_of_injective _ (blocks_injective c hc), card_univ]

theorem starTree_private_display {C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) (u v : V) :
    PrivateDisplay (starTree c) u v ↔ c u ≠ c v := by
  classical
  constructor
  · rintro ⟨A, hA, hu, _, hv⟩
    rcases mem_insert.mp hA with rfl | hA
    · exact False.elim (hv (mem_univ _))
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      have hui := (mem_block c i u false).1 hu
      intro heq
      exact hv ((mem_block c i v false).2 (heq.symm.trans hui))
  · intro huv
    refine ⟨block c (c u), mem_insert_of_mem (mem_image.mpr ⟨c u, mem_univ _, rfl⟩),
      by simp, by simp, ?_⟩
    simpa [ne_comm] using huv

theorem starTree_score {C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) (E : Finset (V × V)) :
    score (starTree c) E = 2 * cutScore E c := by
  classical
  unfold score cutScore
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [starTree_private_display, indicator]
  by_cases h : c e.1 = c e.2 <;> simp [h, eq_comm, two_mul]

theorem pair_minimum_exists (H : Hierarchy V) (hH : IsTree H) (v : V) :
    ∃ A ∈ H, (v, false) ∈ A ∧ (v, true) ∈ A ∧
      ∀ B ∈ H, (v, false) ∈ B → (v, true) ∈ B → A ⊆ B := by
  classical
  let candidates := H.filter (fun A => (v, false) ∈ A ∧ (v, true) ∈ A)
  have root : (univ : Finset (Taxon V)) ∈ candidates := by simp [candidates, hH.1]
  obtain ⟨A, hA, hmin⟩ := candidates.exists_min_image Finset.card ⟨univ, root⟩
  obtain ⟨hAH, ha, hb⟩ := mem_filter.mp hA
  refine ⟨A, hAH, ha, hb, ?_⟩
  intro B hB hba hbb
  rcases hH.2.2 A hAH B hB with hAB | hBA | hdis
  · exact hAB
  · have hmin' := hmin B (mem_filter.mpr ⟨hB, hba, hbb⟩)
    have heq : B = A := eq_of_subset_of_card_le hBA hmin'
    exact heq ▸ Subset.rfl
  · exact False.elim (disjoint_left.mp hdis ha hba)

noncomputable def pairClade (H : Hierarchy V) (hH : IsTree H) (v : V) : Finset (Taxon V) :=
  Classical.choose (pair_minimum_exists H hH v)

theorem pairClade_spec (H : Hierarchy V) (hH : IsTree H) (v : V) :
    pairClade H hH v ∈ H ∧
    (v, false) ∈ pairClade H hH v ∧ (v, true) ∈ pairClade H hH v ∧
    ∀ B ∈ H, (v, false) ∈ B → (v, true) ∈ B → pairClade H hH v ⊆ B :=
  Classical.choose_spec (pair_minimum_exists H hH v)

theorem displayed_pair_separates (H : Hierarchy V) (hH : IsTree H) {u v : V}
    (h : PrivateDisplay H u v) :
    pairClade H hH u ≠ univ ∧ pairClade H hH u ≠ pairClade H hH v := by
  obtain ⟨B, hB, hu, hub, hv⟩ := h
  have hsub := (pairClade_spec H hH u).2.2.2 B hB hu hub
  constructor
  · intro heq
    exact hv (hsub (heq.symm ▸ mem_univ (v, false)))
  · intro heq
    exact hv (hsub (heq.symm ▸ (pairClade_spec H hH v).2.1))

end CompatibleCuts
