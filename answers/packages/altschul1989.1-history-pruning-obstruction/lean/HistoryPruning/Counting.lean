import HistoryPruning.Main

open scoped BigOperators

namespace HistoryPruning

/-- In a permutation, exactly value(σ i) elements precede i. -/
def belowPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    {j : Fin n // (σ j).val < (σ i).val} ≃ Fin (σ i).val where
  toFun j := ⟨(σ j.val).val, j.property⟩
  invFun k := ⟨σ.symm ⟨k.val, lt_trans k.isLt (σ i).isLt⟩, by simp⟩
  left_inv j := by apply Subtype.ext; simp
  right_inv k := by apply Fin.ext; simp

theorem permutation_history_injective (n : ℕ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => asHistory σ) := by
  intro σ τ h
  have hm : rankMatrix σ = rankMatrix τ := congrArg Subtype.val h
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hp (j : Fin n) : (σ j).val < (σ i).val ↔ (τ j).val < (τ i).val := by
    rw [← cmp_before, ← cmp_before]
    exact Iff.of_eq (congrArg (fun v => v = Order3.before) (congrFun (congrFun hm j) i))
  let e : {j : Fin n // (σ j).val < (σ i).val} ≃
      {j : Fin n // (τ j).val < (τ i).val} :=
    { toFun := fun j => ⟨j.val, (hp j.val).mp j.property⟩
      invFun := fun j => ⟨j.val, (hp j.val).mpr j.property⟩
      left_inv := fun j => rfl
      right_inv := fun j => rfl }
  have hc := Fintype.card_congr
    ((belowPermEquiv σ i).symm.trans (e.trans (belowPermEquiv τ i)))
  simpa using hc

/-- The history count is the ordered Bell number. The bounds suffice for its
2^(Theta(n log n)) growth and require no asymptotic formula. -/
theorem history_count_bounds (n : ℕ) :
    n.factorial ≤ Fintype.card (History n) ∧
      Fintype.card (History n) ≤ n ^ n := by
  constructor
  · have h := Fintype.card_le_of_injective _ (permutation_history_injective n)
    simpa [Fintype.card_perm] using h
  · calc
      Fintype.card (History n) = (historySet n).card := Fintype.card_coe _
      _ ≤ (Finset.univ : Finset (Rank n)).card := Finset.card_image_le
      _ = n ^ n := by simp [Rank]

theorem sum_by_second (n : ℕ) (f : Fin n → ℚ) :
    (∑ ij ∈ rowPairs n, f ij.2) = ∑ j : Fin n, (j.val : ℚ) * f j := by
  unfold rowPairs
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
    ext i
    simp
  rw [hfilter]
  simp [nsmul_eq_mul]

theorem pairCount_sum (n : ℕ) : pairCount n = ∑ j : Fin n, (j.val : ℚ) := by
  simpa [pairCount] using sum_by_second n (fun _ => 1)

theorem twice_pairCount (n : ℕ) :
    2 * pairCount n = (n : ℚ) * ((n : ℚ) - 1) := by
  rw [pairCount_sum]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      nlinarith

theorem last_pair_count (n : ℕ) :
    (∑ ij ∈ rowPairs (n + 1), indicator (ij.2 = Fin.last n)) = (n : ℚ) := by
  rw [sum_by_second (n+1) (fun j => indicator (j = Fin.last n))]
  simp [indicator, mul_ite]

theorem pairCount_positive {n : ℕ} (hn : 2 ≤ n) : 0 < pairCount n := by
  have h := twice_pairCount n
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

end HistoryPruning
