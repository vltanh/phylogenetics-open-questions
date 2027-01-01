module

public import EditRadius.Represent

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem typed_reps {I K α : Type} [DecidableEq K] [DecidableEq α] (F : Finset I)
    (L : I → Finset K) (p : I → α) (P : Finset α) (b d : ℕ)
    (size : ∀ i ∈ F, (L i).card ≤ b) (types : ∀ i ∈ F, p i ∈ P) :
    ∃ S ⊆ F, S.card ≤ P.card*(1+b*d)^b ∧ ∀ i ∈ F, ∀ Q : Finset K, Q.card ≤ d →
      ∃ j ∈ S, p j = p i ∧ L j ∩ Q ⊆ L i := by
  classical
  choose S sub bound avoids using fun a : α =>
    disjoint_reps (F.filter fun i => p i = a) L b d
      (fun i hi => size i (mem_filter.mp hi).1)
  refine ⟨P.biUnion S, ?_, card_biUnion_le_card_mul _ _ _ (fun a _ => bound a), ?_⟩
  · intro j hj
    obtain ⟨a, _, h⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp (sub a h)).1
  intro i hi Q hQ
  have own : Disjoint (L i) (Q \ L i) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  obtain ⟨j, hj, miss⟩ := avoids (p i) (Q \ L i) ((card_le_card sdiff_subset).trans hQ)
    ⟨i, mem_filter.mpr ⟨hi, rfl⟩, own⟩
  refine ⟨j, mem_biUnion.mpr ⟨p i, types i hi, hj⟩, (mem_filter.mp (sub _ hj)).2, ?_⟩
  intro a ha
  obtain ⟨h, g⟩ := mem_inter.mp ha
  by_contra missing
  exact disjoint_left.mp miss h (mem_sdiff.mpr ⟨g, missing⟩)

end EditRadius
