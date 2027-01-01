module

public import EditRadius.Packing

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem via_hits {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b+1)
    (U : Finset K) (card : U.card ≤ (b+1)*d) (hit : ∀ i ∈ F, ∃ a ∈ U, a ∈ L i)
    (ih : ∀ (T : Finset I) (M : I → Finset K), (∀ i ∈ T, (M i).card ≤ b) →
      ∃ S ⊆ T, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
        (∃ i ∈ T, Disjoint (M i) Q) → ∃ j ∈ S, Disjoint (M j) Q) :
    ∃ S ⊆ F, S.card ≤ (1+(b+1)*d)^(b+1) ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  classical
  let T := fun a : K => F.filter fun i => a ∈ L i
  have smaller (a : K) (i : I) (hi : i ∈ T a) : ((L i).erase a).card ≤ b := by
    obtain ⟨mem, has⟩ := mem_filter.mp hi
    rw [card_erase_of_mem has]
    have := size i mem
    omega
  choose S sub bound query using fun a => ih (T a) (fun i => (L i).erase a) (smaller a)
  refine ⟨U.biUnion S, biUnion_subset.mpr (fun a _ => (sub a).trans (filter_subset ..)), ?_, ?_⟩
  · refine (card_biUnion_le_card_mul U S _ (fun a _ => bound a)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul (card.trans (Nat.le_add_left ..))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_succ b)) 1) b)
  · rintro Q hQ ⟨i,hi,avoid⟩
    obtain ⟨a,ha,mem⟩ := hit i hi
    obtain ⟨j,hj,free⟩ := query a Q hQ
      ⟨i, mem_filter.mpr ⟨hi,mem⟩, disjoint_of_subset_left (erase_subset ..) avoid⟩
    refine ⟨j, mem_biUnion.mpr ⟨a,ha,hj⟩, ?_⟩
    have has : a ∈ L j := (mem_filter.mp (sub a hj)).2
    rw [← insert_erase has, disjoint_insert_left]
    exact ⟨disjoint_left.mp avoid mem, free⟩

end EditRadius
