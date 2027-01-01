module

public import EditRadius.Explore

@[expose] public noncomputable section

namespace EditRadius

open Finset

def packed {I K : Type} [DecidableEq K] (L : I → Finset K) (P : Finset I) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (L i) (L j)

theorem choose_pack {I K : Type} [DecidableEq K] (F : Finset I)
    (L : I → Finset K) (d : ℕ) (ne : ∀ i ∈ F, (L i).Nonempty) :
    ∃ P ⊆ F, packed L P ∧ (P.card = d+1 ∨
      P.card ≤ d ∧ ∀ i ∈ F, ∃ a ∈ P.biUnion L, a ∈ L i) := by
  classical
  suffices build : ∀ n : ℕ, ∃ P ⊆ F, packed L P ∧ (P.card = n ∨
      P.card < n ∧ ∀ i ∈ F, ∃ a ∈ P.biUnion L, a ∈ L i) by
    simpa only [Nat.lt_succ_iff] using build (d+1)
  intro n
  induction n with
  | zero => exact ⟨∅, empty_subset _, by simp [packed], .inl rfl⟩
  | succ n ih =>
    obtain ⟨P, sub, ok, full | ⟨small, cover⟩⟩ := ih
    · by_cases cover : ∀ i ∈ F, ∃ a ∈ P.biUnion L, a ∈ L i
      · exact ⟨P, sub, ok, .inr ⟨by omega, cover⟩⟩
      push Not at cover
      obtain ⟨i, hi, miss⟩ := cover
      have sep (j : I) (hj : j ∈ P) : Disjoint (L j) (L i) :=
        disjoint_left.mpr fun a ha => miss a (mem_biUnion.mpr ⟨j, hj, ha⟩)
      have fresh : i ∉ P := by
        obtain ⟨a, ha⟩ := ne i hi
        exact fun h => disjoint_left.mp (sep i h) ha ha
      refine ⟨insert i P, insert_subset hi sub, ?_, .inl (by rw [card_insert_of_notMem fresh, full])⟩
      intro a ha b hb diff
      rcases mem_insert.mp ha with rfl | aP
      · exact (sep b ((mem_insert.mp hb).resolve_left diff.symm)).symm
      rcases mem_insert.mp hb with rfl | bP
      · exact sep a aP
      exact ok a aP b bP diff
    · exact ⟨P, sub, ok, .inr ⟨Nat.lt_succ_of_lt small, cover⟩⟩

theorem many_packed {I K : Type} [DecidableEq K] (L : I → Finset K)
    {P : Finset I} (h : packed L P) (Q : Finset K) (sz : Q.card < P.card) :
    ∃ i ∈ P, Disjoint (L i) Q := by
  by_contra no
  have hit (i : P) : ∃ a : Q, a.val ∈ L i.val := by
    have bad : ¬ Disjoint (L i.val) Q := fun h => no ⟨i.val, i.property, h⟩
    obtain ⟨a, ha, hq⟩ := not_disjoint_iff.mp bad
    exact ⟨⟨a, hq⟩, ha⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra diff
    exact disjoint_left.mp (h _ i.property _ j.property diff) (hf i) (by rw [eq]; exact hf j)
  exact sz.not_ge (by simpa using Fintype.card_le_of_injective f inj)

end EditRadius
