module

public import ExchangeableClades.Defs
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

@[simp] theorem blockEquiv_mem (e : α ≃ β) (B : Block α) (a : α) :
    e a ∈ blockEquiv e B ↔ a ∈ B := by
  simp [blockEquiv]

@[simp] theorem forestEquiv_card (e : α ≃ β) (F : Forest α) :
    (forestEquiv e F).card = F.card := by
  simp [forestEquiv]

@[simp] theorem blockEquiv_subset (e : α ≃ β) (A B : Block α) :
    blockEquiv e A ⊆ blockEquiv e B ↔ A ⊆ B := by
  simp [blockEquiv]

@[simp] theorem forestEquiv_subset (e : α ≃ β) (F G : Forest α) :
    forestEquiv e F ⊆ forestEquiv e G ↔ F ⊆ G := by
  simp [forestEquiv]

@[simp] theorem forestEquiv_empty (e : α ≃ β) : forestEquiv e ∅ = ∅ := by
  simp [forestEquiv]

theorem unionBlocks_equivariant (e : α ≃ β) (I : Forest α) :
    unionBlocks (forestEquiv e I) = blockEquiv e (unionBlocks I) := by
  induction I using Finset.induction_on with
  | empty => simp [unionBlocks, forestEquiv, blockEquiv]
  | @insert B I hB ih =>
      simpa [unionBlocks, forestEquiv, blockEquiv, Finset.map_union] using
        congrArg (fun C => blockEquiv e B ∪ C) ih

theorem merge_equivariant (e : α ≃ β) (F I : Forest α) :
    merge (forestEquiv e F) (forestEquiv e I) = forestEquiv e (merge F I) := by
  classical
  by_cases hI : I = ∅
  · simp [merge, hI]
  · have hIe : forestEquiv e I ≠ ∅ := by
      intro he
      apply hI
      exact (forestEquiv e).injective (he.trans (forestEquiv_empty e).symm)
    rw [merge, if_neg hIe, merge, if_neg hI, unionBlocks_equivariant]
    simp only [forestEquiv, blockEquiv, Equiv.finsetCongr_apply,
      Finset.map_insert, Finset.map_sdiff, Equiv.toEmbedding_apply]

theorem eligible_equivariant (e : α ≃ β) (F : Forest α) (A : Block α) :
    eligible (forestEquiv e F) (blockEquiv e A) = forestEquiv e (eligible F A) := by
  change (F.map e.finsetCongr.toEmbedding).filter (fun B => B ⊆ A.map e.toEmbedding) =
    (F.filter (fun B => B ⊆ A)).map e.finsetCongr.toEmbedding
  rw [Finset.filter_map]
  congr 1
  ext B
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply,
    Equiv.finsetCongr_apply, Finset.map_subset_map]

theorem isForest_map (e : α ≃ β) (F : Forest α) (hF : IsForest F) :
    IsForest (forestEquiv e F) := by
  constructor
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB
    obtain ⟨a, ha⟩ := hF.1 C hC
    exact ⟨e a, by simpa using ha⟩
  · intro A hA B hB hne
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hB
    have hCD : C ≠ D := fun he => hne (congrArg _ he)
    exact (Finset.disjoint_map e.toEmbedding).mpr (hF.2 C hC D hD hCD)

@[simp] theorem isForest_equivariant (e : α ≃ β) (F : Forest α) :
    IsForest (forestEquiv e F) ↔ IsForest F := by
  constructor
  · intro h
    have hi := isForest_map e.symm (forestEquiv e F) h
    change IsForest ((forestEquiv e).symm (forestEquiv e F)) at hi
    simpa only [Equiv.symm_apply_apply] using hi
  · exact isForest_map e F

@[simp] theorem singletons_equivariant [Fintype α] [Fintype β] (e : α ≃ β) :
    forestEquiv e (singletons : Forest α) = (singletons : Forest β) := by
  ext B
  simp only [forestEquiv, Equiv.finsetCongr_apply, Finset.mem_map,
    singletons, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, ⟨a, rfl⟩, hC⟩
    exact ⟨e a, by simpa using hC⟩
  · rintro ⟨b, rfl⟩
    exact ⟨{e.symm b}, ⟨e.symm b, rfl⟩, by simp⟩

@[simp] theorem historyEquiv_states {r : ℕ} (e : α ≃ β) (h : History α r)
    (i : Fin (r + 1)) : (historyEquiv e h).1 i = forestEquiv e (h.1 i) := rfl

@[simp] theorem historyEquiv_selections {r : ℕ} (e : α ≃ β) (h : History α r)
    (i : Fin r) : (historyEquiv e h).2 i = forestEquiv e (h.2 i) := rfl

theorem legal_equivariant [Fintype α] [Fintype β] {r : ℕ}
    (e : α ≃ β) (s : Schedule α r) (h : History α r) :
    Legal (renameSchedule e s) (historyEquiv e h) ↔ Legal s h := by
  simp only [Legal, historyEquiv_states, historyEquiv_selections,
    renameSchedule, isForest_equivariant, eligible_equivariant,
    forestEquiv_subset, forestEquiv_card, merge_equivariant,
    ← singletons_equivariant e]
  simp only [Equiv.apply_eq_iff_eq, ← forestEquiv_empty e]

/-- Uniform choices of a subset of the current eligible blocks commute with any relabeling. -/
theorem historyWeight_equivariant [Fintype α] [Fintype β] {r : ℕ}
    (e : α ≃ β) (s : Schedule α r) (h : History α r) :
    historyWeight (renameSchedule e s) (historyEquiv e h) = historyWeight s h := by
  classical
  simp only [historyWeight, legal_equivariant]
  split_ifs
  · apply Finset.prod_congr rfl
    intro i _
    change s.rate i
      (eligible (forestEquiv e (h.1 i.castSucc)) (blockEquiv e (s.active i))).card
      (forestEquiv e (h.2 i)).card = _
    rw [eligible_equivariant, forestEquiv_card, forestEquiv_card]
  · rfl

/-- The reward counts membership in the actual union of the selected lineage blocks. -/
theorem eventScore_equivariant {r : ℕ} (e : α ≃ β) (h : History α r) (a b : α) :
    eventScore (historyEquiv e h) (e a) (e b) = eventScore h a b := by
  simp [eventScore, unionBlocks_equivariant]

/-- Finite legal path sums, including arbitrary later activation schedules, are equivariant. -/
theorem weightedScore_equivariant [Fintype α] [Fintype β] {r : ℕ}
    (e : α ≃ β) (s : Schedule α r) (a b : α) :
    weightedScore (renameSchedule e s) (e a) (e b) = weightedScore s a b := by
  unfold weightedScore
  rw [← (historyEquiv e).sum_comp]
  apply Finset.sum_congr rfl
  intro h _
  rw [historyWeight_equivariant, eventScore_equivariant]

theorem active_swap_fixed (A : Block α) {b c : α} (hb : b ∈ A) (hc : c ∈ A) :
    blockEquiv (Equiv.swap b c) A = A := by
  ext x
  by_cases hxb : x = b
  · subst x
    simp [blockEquiv, hb, hc]
  · by_cases hxc : x = c
    · subst x
      simp [blockEquiv, hb, hc]
    · simp [blockEquiv, Equiv.swap_apply_of_ne_of_ne hxb hxc]

theorem schedule_swap_fixed {r : ℕ} (s : Schedule α r) {b c : α}
    (hb : ∀ i, b ∈ s.active i) (hc : ∀ i, c ∈ s.active i) :
    renameSchedule (Equiv.swap b c) s = s := by
  cases s with
  | mk active rate =>
      change Schedule.mk (fun i => blockEquiv (Equiv.swap b c) (active i)) rate =
        Schedule.mk active rate
      apply congrArg (fun f => Schedule.mk f rate)
      funext i
      exact active_swap_fixed (active i) (hb i) (hc i)

/-- Initially active distinct lineage tokens have equal expected shared-clade counts.
Their underlying descendant leaf blocks may have different sizes. -/
theorem unresolved_pair_equal [Fintype α] {r : ℕ} (s : Schedule α r)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hb : ∀ i, b ∈ s.active i) (hc : ∀ i, c ∈ s.active i) :
    weightedScore s a b = weightedScore s a c := by
  have he := weightedScore_equivariant (Equiv.swap b c) s a b
  rw [schedule_swap_fixed s hb hc] at he
  simpa [Equiv.swap_apply_of_ne_of_ne hab hac] using he.symm

theorem unresolved_cross_equal [Fintype α] {r : ℕ} (s : Schedule α r)
    {a b c : α} (hca : c ≠ a) (hcb : c ≠ b)
    (ha : ∀ i, a ∈ s.active i) (hb : ∀ i, b ∈ s.active i) :
    weightedScore s a c = weightedScore s b c := by
  have he := weightedScore_equivariant (Equiv.swap a b) s a c
  rw [schedule_swap_fixed s ha hb] at he
  simpa [Equiv.swap_apply_of_ne_of_ne hca hcb] using he.symm

end ExchangeableClades
