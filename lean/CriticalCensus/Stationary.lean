module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem fixed_row {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M) :
    ∃ a : Vec q, a ≠ 0 ∧ ∀ j, ∑ i, a i * M i j = a j := by
  have hconst : M.mulVec (fun _ => 1) = fun _ => 1 := by
    funext i
    simp [Matrix.mulVec, dotProduct, hM.2]
  have hdet : (M - 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩
    · exact fun h => one_ne_zero (congrFun h ⟨0, hq⟩)
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, hconst, sub_self]
  obtain ⟨a, ha, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at h
  exact ⟨a, ha, fun j => congrFun h j⟩

private theorem abs_fixed_row {q : ℕ} {M : Channel q} (hM : Stochastic M) {a : Vec q}
    (ha : ∀ j, ∑ i, a i * M i j = a j) (j : Fin q) :
    ∑ i, |a i| * M i j = |a j| := by
  have hle (k : Fin q) : |a k| ≤ ∑ i, |a i| * M i k := by
    calc
      _ = |∑ i, a i * M i k| := by rw [ha k]
      _ ≤ ∑ i, |a i * M i k| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hM.1 i k)]
  have hsum : (∑ k, |a k|) = ∑ k, ∑ i, |a i| * M i k := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hM.2, mul_one]
  exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum j (Finset.mem_univ _)).symm

/-- **Lemma 3** (`lem:stationary`). Existence of a strictly positive stationary probability vector. -/
theorem stationary_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M)
    (hi : IrreducibleChannel M) : ∃ π, Stationary M π := by
  obtain ⟨a, ha, hfix⟩ := fixed_row hq hM
  obtain ⟨i, hai⟩ := Function.ne_iff.mp ha
  have hpos : 0 < |a i| := abs_pos.mpr hai
  let S := ∑ k, |a k|
  have hS : 0 < S := Finset.sum_pos' (fun k _ => abs_nonneg (a k))
    ⟨i, Finset.mem_univ _, hpos⟩
  let π : Vec q := fun k => |a k| / S
  have hπ : Matrix.vecMul π M = π := by
    funext j
    change (∑ k, |a k| / S * M k j) = |a j| / S
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, abs_fixed_row hM hfix]
  have hp (n : ℕ) : Matrix.vecMul π (M ^ n) = π := by
    induction n with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]
  refine ⟨π, ?_, ?_, fun j => congrFun hπ j⟩
  · intro j
    obtain ⟨n, hn⟩ := hi i j
    have hπi : 0 < π i := div_pos hpos hS
    have hπ₀ (k : Fin q) : 0 ≤ π k := div_nonneg (abs_nonneg _) hS.le
    calc
      _ < ∑ k, π k * (M ^ n) k j := Finset.sum_pos'
        (fun k _ => mul_nonneg (hπ₀ k) (Matrix.pow_apply_nonneg hM.1 n k j))
        ⟨i, Finset.mem_univ _, mul_pos hπi hn⟩
      _ = _ := congrFun (hp n) j
  · unfold π
    rw [← Finset.sum_div]
    exact div_self hS.ne'

end CriticalCensus
