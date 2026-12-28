module

public import ExchangeableClades.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

variable {α : Type*} [DecidableEq α]

theorem resolved_cross_membership {H : Forest α} {a b c : α}
    (hH : Laminar H) (hr : Resolves H a b c) {D : Block α}
    (hD : D ∈ H) (hcD : c ∈ D) : a ∈ D ↔ b ∈ D := by
  obtain ⟨C, hC, haC, hbC, hcC⟩ := hr
  rcases hH C hC D hD with hCD | hDC | hdis
  · exact ⟨fun _ => hCD hbC, fun _ => hCD haC⟩
  · exact False.elim (hcC (hDC hcD))
  · constructor
    · intro haD
      exact False.elim (Finset.disjoint_left.mp hdis haC haD)
    · intro hbD
      exact False.elim (Finset.disjoint_left.mp hdis hbC hbD)

/-- A resolved merger gives identical cross-pair clade counts, even at multifurcations. -/
theorem resolved_cross_equal {H : Forest α} {a b c : α}
    (hH : Laminar H) (hr : Resolves H a b c) :
    sharedClades H a c = sharedClades H b c := by
  unfold sharedClades
  congr 1
  ext D
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hD, haD, hcD⟩
    exact ⟨hD, (resolved_cross_membership hH hr hD hcD).mp haD, hcD⟩
  · rintro ⟨hD, hbD, hcD⟩
    exact ⟨hD, (resolved_cross_membership hH hr hD hcD).mpr hbD, hcD⟩

/-- One actual pre-cut clade supplies a unit advantage; no probabilistic assumption is used. -/
theorem resolved_advantage {H : Forest α} {a b c : α}
    (hH : Laminar H) (hr : Resolves H a b c) :
    sharedClades H a c + 1 ≤ sharedClades H a b := by
  obtain ⟨C, hC, haC, hbC, hcC⟩ := hr
  have hw : Resolves H a b c := ⟨C, hC, haC, hbC, hcC⟩
  have hnot : C ∉ H.filter (fun D => a ∈ D ∧ c ∈ D) := by
    simp only [Finset.mem_filter]
    exact fun h => hcC h.2.2
  have hsub : insert C (H.filter (fun D => a ∈ D ∧ c ∈ D)) ⊆
      H.filter (fun D => a ∈ D ∧ b ∈ D) := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact Finset.mem_filter.mpr ⟨hC, haC, hbC⟩
    · obtain ⟨hDH, haD, hcD⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr
        ⟨hDH, haD, (resolved_cross_membership hH hw hDH hcD).mp haD⟩
  simpa only [Finset.card_insert_of_notMem hnot, sharedClades] using
    Finset.card_le_card hsub

theorem refines_refl (F : Forest α) : Refines F F := by
  exact fun B hB => ⟨B, hB, Finset.Subset.refl _⟩

theorem refines_trans {F G K : Forest α} (hFG : Refines F G) (hGK : Refines G K) :
    Refines F K := by
  intro B hB
  obtain ⟨C, hC, hBC⟩ := hFG B hB
  obtain ⟨D, hD, hCD⟩ := hGK C hC
  exact ⟨D, hD, Finset.Subset.trans hBC hCD⟩

theorem subset_unionBlocks {I : Forest α} {B : Block α} (hB : B ∈ I) :
    B ⊆ unionBlocks I := by
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨B, hB, ha⟩

theorem merger_refines (F I : Forest α) : Refines F (merge F I) := by
  classical
  by_cases hi : I = ∅
  · simpa [merge, hi] using refines_refl F
  · intro B hB
    by_cases hb : B ∈ I
    · exact ⟨unionBlocks I, by simp [merge, hi], subset_unionBlocks hb⟩
    · exact ⟨B, by simp [merge, hi, hB, hb], Finset.Subset.refl _⟩

/-- Two blocks in a forest that intersect must be the same block. -/
theorem forest_eq_of_mem {F : Forest α} (hF : IsForest F)
    {A B : Block α} (hA : A ∈ F) (hB : B ∈ F)
    {a : α} (ha : a ∈ A) (hb : a ∈ B) : A = B := by
  by_contra hne
  exact Finset.disjoint_left.mp (hF.2 A hA B hB hne) ha hb

/-- A merger of at least two blocks cannot be contained in one of the old blocks. -/
theorem merged_not_subset_old {F I : Forest α} (hF : IsForest F)
    (hI : I ⊆ F) (hcard : 2 ≤ I.card) {B : Block α} (hB : B ∈ F) :
    ¬ unionBlocks I ⊆ B := by
  intro hsub
  have hIone : I ⊆ {B} := by
    intro C hC
    obtain ⟨a, ha⟩ := hF.1 C (hI hC)
    have hCB : C = B :=
      forest_eq_of_mem hF (hI hC) hB ha (hsub (subset_unionBlocks hC ha))
    simpa [hCB]
  have hle := Finset.card_le_card hIone
  simp only [Finset.card_singleton] at hle
  omega

/-- Every subset merger of a partition is again a partition. Thus the legality
filter in the path law does not discard any valid uniform-subset choice. -/
theorem merger_isForest {F I : Forest α} (hF : IsForest F) (hI : I ⊆ F) :
    IsForest (merge F I) := by
  classical
  by_cases hi : I = ∅
  · simpa [merge, hi] using hF
  · have hu : (unionBlocks I).Nonempty := by
      obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hi
      obtain ⟨a, ha⟩ := hF.1 B (hI hB)
      exact ⟨a, subset_unionBlocks hB ha⟩
    have hdis {B : Block α} (hB : B ∈ F \ I) : Disjoint (unionBlocks I) B := by
      obtain ⟨hBF, hBI⟩ := Finset.mem_sdiff.mp hB
      apply (Finset.disjoint_biUnion_left I id B).mpr
      intro C hC
      exact hF.2 C (hI hC) B hBF (by intro he; exact hBI (he ▸ hC))
    unfold merge
    rw [if_neg hi]
    constructor
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hu
      · exact hF.1 B (Finset.mem_sdiff.mp hB).1
    · intro A hA B hB hne
      rcases Finset.mem_insert.mp hA with rfl | hA
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · exact False.elim (hne rfl)
        · exact hdis hB
      · rcases Finset.mem_insert.mp hB with rfl | hB
        · exact (hdis hA).symm
        · exact hF.2 A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1 hne

/-- Any linearly refining sequence of forests yields a laminar clade family. -/
theorem refining_family_laminar {ι : Type*} [LinearOrder ι] [Fintype ι]
    (F : ι → Forest α) (hforest : ∀ i, IsForest (F i))
    (hrefine : ∀ i j, i ≤ j → Refines (F i) (F j)) :
    Laminar (Finset.univ.biUnion F) := by
  intro A hA B hB
  obtain ⟨i, _, hAi⟩ := Finset.mem_biUnion.mp hA
  obtain ⟨j, _, hBj⟩ := Finset.mem_biUnion.mp hB
  rcases le_total i j with hij | hji
  · obtain ⟨C, hC, hAC⟩ := hrefine i j hij A hAi
    by_cases hCB : C = B
    · exact Or.inl (hCB ▸ hAC)
    · exact Or.inr (Or.inr ((hforest j).2 C hC B hBj hCB |>.mono_left hAC))
  · obtain ⟨C, hC, hBC⟩ := hrefine j i hji B hBj
    by_cases hCA : C = A
    · exact Or.inr (Or.inl (hCA ▸ hBC))
    · exact Or.inr (Or.inr
        (((hforest i).2 C hC A hAi hCA).mono_left hBC).symm)

end ExchangeableClades
