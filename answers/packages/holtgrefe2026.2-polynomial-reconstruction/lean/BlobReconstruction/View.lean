module

public import BlobReconstruction.Search

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof

/-- Atoms at a centre either resolve to one outcome, pass into one
incident branch, or survive on one strict side of a selected median. -/
theorem guarded_search {V C Q O I : Type*} [Fintype V] [DecidableEq I]
    (T : SimpleGraph V) (ht : T.IsTree) (place : C → V)
    (side : V → C → I) (key : V → C → ℕ)
    (S : Finset C) (hs : S.Nonempty)
    (allows : C → Q → O → Prop) [∀ q o, DecidablePred (fun c => allows c q o)]
    (probe : ∀ A ⊆ S, 1 < A.card → ∀ v (cut : I → ℕ),
      ∃ q, ∀ o, let F := A.filter fun c => allows c q o
        F.card ≤ 1 ∨
        (∃ w, T.Adj v w ∧ ∀ c ∈ F, T.dist (place c) w < T.dist (place c) v) ∨
        (∃ i, (∀ c ∈ F, side v c = i ∧ key v c < cut i) ∨
          (∀ c ∈ F, side v c = i ∧ cut i < key v c))) :
    ∃ t : Strategy C Q O, t.within (Nat.clog 2 S.card) ∧
      ∀ c ∈ S, ∀ oracle : Q → O, (∀ q, allows c q (oracle q)) → t.output oracle = c := by
  apply adaptive_halving S hs allows
  intro A sub many
  obtain ⟨v,hv⟩ := tree_centroid T ht A place
  let fibre (i : I) := A.filter fun c => side v c = i
  have chooseCut (i : I) : ∃ a : ℕ,
      2 * ((fibre i).filter fun c => key v c < a).card ≤ A.card ∧
      2 * ((fibre i).filter fun c => a < key v c).card ≤ A.card := by
    by_cases h : (fibre i).Nonempty
    · obtain ⟨x, _, hl, hr⟩ := side_median _ h (key v)
      exact ⟨_, hl.trans (card_filter_le ..), hr.trans (card_filter_le ..)⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0, by simp⟩
  choose cut hm using chooseCut
  obtain ⟨q,hq⟩ := probe A sub many v cut
  refine ⟨q, fun o => ?_⟩
  have bound (B : Finset C) (hb : 2 * B.card ≤ A.card)
      (inc : (A.filter fun c => allows c q o) ⊆ B) :
      2 * (A.filter fun c => allows c q o).card ≤ A.card :=
    (Nat.mul_le_mul_left _ (card_le_card inc)).trans hb
  rcases hq o with small | ⟨w, hw, near⟩ | ⟨i, left | right⟩
  · exact (Nat.mul_le_mul_left 2 small).trans (by omega)
  · exact bound _ (hv w hw) fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, near c hc⟩
  · exact bound _ (hm i).1 fun c hc => mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1, (left c hc).1⟩, (left c hc).2⟩
  · exact bound _ (hm i).2 fun c hc => mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1, (right c hc).1⟩, (right c hc).2⟩
end BlobReconstructionProof
