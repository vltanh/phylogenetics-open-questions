module

public import EditRadius.Prune

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 18** (`lem:reps`). Bounded representatives preserve avoidance of every query of bounded size. -/
theorem disjoint_reps {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b) :
    ∃ S ⊆ F, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  classical
  induction b generalizing F L with
  | zero =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅,by simp⟩
    refine ⟨{i},singleton_subset_iff.mpr hi,by simp,fun Q _ _ => ⟨i,mem_singleton_self _,?_⟩⟩
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero (size i hi))]
  | succ b ih =>
    by_cases empty : ∃ i ∈ F, L i = ∅
    · obtain ⟨i,hi,eq⟩ := empty
      refine ⟨{i},singleton_subset_iff.mpr hi,?_,fun _ _ _ => ⟨i,mem_singleton_self _,?_⟩⟩
      · rw [card_singleton]
        exact Nat.one_le_pow _ _ (by omega)
      simp [eq]
    have ne (i) (hi : i ∈ F) : (L i).Nonempty :=
      ne_empty_iff_nonempty.mp fun h => empty ⟨i,hi,h⟩
    obtain ⟨P,sub,pack,sz|⟨sz,hit⟩⟩ := choose_pack F L d ne
    · refine ⟨P,sub,?_,fun Q hQ _ => many_packed L pack Q (by omega)⟩
      rw [sz]
      have u : d ≤ (b+1)*d := Nat.le_mul_of_pos_left _ (by omega)
      exact (show d+1 ≤ 1+(b+1)*d by omega).trans (Nat.le_self_pow (by omega) _)
    exact via_hits F L b d size (P.biUnion L)
      ((card_biUnion_le_card_mul _ _ _ (fun i hi => size i (sub hi))).trans
        (by rw [Nat.mul_comm P.card]; exact Nat.mul_le_mul_left _ sz)) hit ih

end EditRadius
