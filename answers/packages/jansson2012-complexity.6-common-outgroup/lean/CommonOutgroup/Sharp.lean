module

public import CommonOutgroup.Split

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

theorem exact_counts {n m t : ℕ} (hn : 5 ≤ n)
    (hm : m = n / 2) (ht : t = (n - 1) / 2) :
    let I := m * (m - 1) + t * (t - 1)
    let B := m * localWeight n m + t * localWeight n t
    baseWeight n = I + 2 * (m * t) ∧ B = I + (n - 3) * (m * t) ∧
    B = baseWeight n + surplus n := by
  have he : m + t = n - 1 := by omega
  have hn' : n = m + t + 1 := by omega
  dsimp only [baseWeight,localWeight,surplus]
  rw [← hm,← ht]
  zify [show 1 ≤ n by omega,show 2 ≤ n by omega,show 3 ≤ n by omega,
    show 1 ≤ m by omega,show 1 ≤ t by omega,show m ≤ n by omega,show t ≤ n by omega,hn]
  have he' : (n : ℤ) = (m : ℤ) + t + 1 := by exact_mod_cast hn'
  rw [he']
  constructor
  · ring
  · constructor <;> ring

theorem sharp_simultaneous (n : ℕ) (hn : 5 ≤ n) :
    ∃ R : Finset (Triple (Fin (n - 1))),
      let H := canonical (V := Fin (n - 1))
      let B := runBUILD R
      Fintype.card (Taxon (Fin (n - 1))) = n ∧
      IsTree H ∧ IsTree B ∧ shown H ∩ shown B = R ∧
      (∀ K, R ⊆ shown K → (shown H).card ≤ (shown K).card) ∧
      0 < (shown H \ R).card ∧
      2 * (shown B \ R).card = (n - 3) * (shown H \ R).card ∧
      (shown H).card = baseWeight n ∧ (shown B).card = baseWeight n + surplus n := by
  let V := Fin (n - 1)
  have hv : Fintype.card V = n - 1 := Fintype.card_fin _
  have hn' : Fintype.card (Taxon V) = n := by
    rw [Fintype.card_option,hv]
    omega
  have hle : n / 2 ≤ (univ : Finset V).card := by rw [card_univ,hv]; omega
  obtain ⟨M,_,hm⟩ := exists_subset_card_eq hle
  have ht : (univ \ M).card = (n - 1) / 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hv,hm]
    omega
  have hm' : 2 ≤ M.card := by omega
  have ht' : 2 ≤ (univ \ M).card := by omega
  let R := listed (splitGraph M)
  let H := canonical (V := V)
  let B := runBUILD R
  have hg := split_covered hm' ht'
  have hh : IsTree H := canonical_tree (by omega)
  have hf : R ⊆ shown H := listed_iff.mpr (canonical_fits _)
  have hB : R ⊆ shown B := run_fits hh hf
  have hHc : (shown H).card = baseWeight n := by
    rw [shown_card,canonical_oriented_score,hv]
    rfl
  refine ⟨R,hn',hh,run_tree hh _,split_consensus hm' ht',?_,?_,?_,hHc,?_⟩
  · intro K hk
    rw [shown_card,shown_card,canonical_oriented_score]
    exact common_outgroup_oriented_lower_bound _ hg K (listed_iff.mp hk)
  · rw [card_sdiff_of_subset hf,hHc,two_clade_count,(exact_counts hn hm ht).1]
    have hpos : 0 < M.card * (univ \ M).card := Nat.mul_pos (by omega) (by omega)
    omega
  · rw [card_sdiff_of_subset hB,card_sdiff_of_subset hf,hHc,two_clade_count,
      split_score hm' ht',hn',(exact_counts hn hm ht).1,(exact_counts hn hm ht).2.1,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  · rw [split_score hm' ht',hn']
    exact (exact_counts hn hm ht).2.2

end

end CommonOutgroup
