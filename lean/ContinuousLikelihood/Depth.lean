module

public import ContinuousLikelihood.Branches

@[expose] public noncomputable section

namespace ContinuousLikelihood

private theorem clade_nonempty {n r : ℕ} {p : Law (Pattern n r)} {v l : ℝ}
    {A : Side n} {w : Fin n → ℝ} (hc : Clade p v l A w) : A.Nonempty := by
  induction hc with
  | leaf i _ _ => exact ⟨i, rfl⟩
  | join _ _ _ _ _ _ ih _ => exact ih.mono Set.subset_union_left

/-- Choosing a smaller child at a fork gives a short path to a leaf.  Paper `lem:arms`. -/
theorem representative {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : A.ncard < 2 ^ (d + 1)) :
    ∃ i ∈ A, v * l ^ d ≤ w i := by
  induction hc generalizing d with
  | leaf i w bound =>
    exact ⟨i, rfl, (mul_le_of_le_one_right hv.le (pow_le_one₀ hl.le h1)).trans bound⟩
  | @join A B a b w left right apart edgeA edgeB _ ihA ihB =>
    rw [Set.ncard_union_eq apart, pow_succ] at hd
    cases d with
    | zero =>
      have ha : 0 < A.ncard := (clade_nonempty left).ncard_pos
      have hb : 0 < B.ncard := (clade_nonempty right).ncard_pos
      rw [pow_zero] at hd
      omega
    | succ d =>
      rw [pow_succ', mul_left_comm v l]
      rcases le_total A.ncard B.ncard with h | h
      · obtain ⟨i, hi, hw⟩ := ihA d (by omega)
        exact ⟨i, Or.inl hi, (mul_le_mul_of_nonneg_left hw hl.le).trans (edgeA i hi).1⟩
      · obtain ⟨i, hi, hw⟩ := ihB d (by omega)
        exact ⟨i, Or.inr hi, (mul_le_mul_of_nonneg_left hw hl.le).trans (edgeB i hi).1⟩

end ContinuousLikelihood
