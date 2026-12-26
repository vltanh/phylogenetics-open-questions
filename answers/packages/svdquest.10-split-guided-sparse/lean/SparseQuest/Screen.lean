module
public import SparseQuest.Total
public import SparseQuest.Witness

@[expose] public noncomputable section
namespace SparseQuest
open Finset

theorem filterEquivalent {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T X : Finset (Split α)) (inV : r ∈ V) (tree : BinarySystem V r T)
    (q : Finset α) (sub : q ⊆ V) (four : q.card = 4) (possible : Finset (Resolution α)) :
    T ⊆ updateSets X q possible ↔ T ⊆ X ∧ ∃ u ∈ possible, Displays T (q, u) := by
  classical
  constructor
  · intro h
    obtain ⟨u, A, ha, hu⟩ := totalResolution V r T inV tree q sub four
    exact ⟨fun B hb => (mem_filter.mp (h hb)).1,
      u, (mem_filter.mp (h ha)).2 u hu, A, ha, hu⟩
  · rintro ⟨subT, u, hu, B, hb, ub⟩ A ha
    refine mem_filter.mpr ⟨subT ha, ?_⟩
    intro v hv
    have eq := compatible_restrictions A B q v u (tree.2.1 A ha B hb) hv ub
    exact eq.symm ▸ hu

theorem mandatoryCertified {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T X : Finset (Split α)) (inV : r ∈ V) (tree : BinarySystem V r T)
    (subT : T ⊆ X) (S : Finset (Finset α)) (possible : Finset α → Finset (Resolution α))
    (valid : ∀ q ∈ S, q ⊆ V ∧ q.card = 4)
    (covers : ∀ q ∈ S, ∃ u ∈ possible q, Displays T (q, u)) (A : Split α)
    (mandatory : ∀ U, BinarySystem V r U → U ⊆ X →
      (∀ q ∈ S, U ⊆ updateSets X q (possible q)) → A ∈ U) :
    A ∈ T := by
  apply mandatory T tree subT
  intro q h
  exact (filterEquivalent V r T X inV tree q (valid q h).1 (valid q h).2 (possible q)).mpr
    ⟨subT, covers q h⟩

end SparseQuest
