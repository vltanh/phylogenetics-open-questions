module

public import SparseSeptet.BlockDefs

@[expose] public section

namespace SparseSeptet

theorem block_count {α : Type*} [DecidableEq α] (S : Finset α) (p : ℕ)
    (hs : 1 ≤ S.card) :
    (S.powerset.filter (fun J => J.card ≤ p)).card ≤ (p + 1) * S.card ^ p := by
  have hsub : S.powerset.filter (fun J => J.card ≤ p) ⊆
      (Finset.range (p+1)).biUnion (fun i => S.powersetCard i) := by
    intro J hJ
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h1, rfl⟩⟩
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ (Finset.range (p+1)).sum (fun _ => S.card ^ p) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.card_powersetCard]
      apply (Nat.choose_le_pow _ _).trans
      exact Nat.pow_le_pow_right hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = _ := by simp

theorem level_bound (h p q : ℕ) (hp : q < p) :
    (∑ j ∈ Finset.range (h+1), levelCost h j p q) ≤ 2 * (2 ^ h) ^ p := by
  have step (j : ℕ) (hj : j < h) :
      2 * levelCost h (j+1) p q ≤ levelCost h j p q := by
    have h2 : 2 * (2 : ℕ) ^ q ≤ 2 ^ p := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hp
    unfold levelCost
    rw [show h - j = h - (j + 1) + 1 by omega, pow_succ 2 (h - (j+1)),
      pow_succ 2 j, mul_pow, mul_pow]
    calc
      _ = ((2 ^ (h - (j+1))) ^ p * (2 ^ j) ^ q) * (2 * 2 ^ q) := by ring
      _ ≤ ((2 ^ (h - (j+1))) ^ p * (2 ^ j) ^ q) * 2 ^ p :=
        Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have series : ∀ k, k ≤ h →
      (∑ j ∈ Finset.range (k+1), levelCost h j p q) + levelCost h k p q ≤
        2 * (2 ^ h) ^ p := by
    intro k hk
    induction k with
    | zero => simp [levelCost, two_mul]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := step k hk
      omega
  exact (Nat.le_add_right _ _).trans (series h le_rfl)

theorem work_space (h : ℕ) :
    (∑ j ∈ Finset.range (h+1), levelCost h j 8 5) ≤ 2 * (2 ^ h) ^ 8 ∧
    (∑ j ∈ Finset.range (h+1), levelCost h j 7 5) ≤ 2 * (2 ^ h) ^ 7 := by
  exact ⟨level_bound _ _ _ (by decide), level_bound _ _ _ (by decide)⟩

end SparseSeptet
