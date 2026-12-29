module
public import Decoding.Given

@[expose] public noncomputable section
namespace Decoding

/-- For short lags the disagreement intervals preceding the two changes
are disjoint and have length equal to the lag. -/
theorem pulseLag (s j : ℕ) (hj : j ≤ 4*s) :
    pulseCorrelation s j = (20*(s : ℝ) - 5*j) / (20*s-j) := by
  let r := Finset.range (20*s-j)
  have he (i : ℕ) :
      (if pulse s i = pulse s (i+j) then (1 : ℝ) else -1) =
        1 - 2 * (if i ∈ Finset.Ico (5*s-j) (5*s) then 1 else 0) -
          2 * (if i ∈ Finset.Ico (15*s-j) (15*s) then 1 else 0) := by
    simp only [pulse, decide_eq_decide, Finset.mem_Ico]
    split_ifs <;> norm_num1
    all_goals omega
  have aux (k : ℕ) (lo : j ≤ k) (hi : k ≤ 20*s-j) :
      (∑ i ∈ r, if i ∈ Finset.Ico (k-j) k then (1 : ℝ) else 0) = j := by
    have eq : r.filter (fun i => i ∈ Finset.Ico (k-j) k) = Finset.Ico (k-j) k := by
      ext i
      simp only [r, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [Finset.sum_boole, eq, Nat.card_Ico, Nat.sub_sub_self lo]
  change (∑ i ∈ r, _) / _ = _
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    aux (5*s) (by omega) (by omega), aux (15*s) (by omega) (by omega)]
  simp only [r, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub (show j ≤ 20*s by omega), Nat.cast_mul, Nat.cast_ofNat]
  ring

end Decoding
