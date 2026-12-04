module

public import IMoments.Branching

public noncomputable section

namespace IMoments
open scoped BigOperators

private theorem split_numerator_sum (m b : ℕ) (hm : 2 ≤ m) (hb : b ≤ 1) :
    (∑ i ∈ Finset.Ico 1 (2*m+b), (max i (2*m+b-i) - (m+b))) = m*(m-1) := by
  have lowerTerm (i : ℕ) (hi : i ∈ Finset.Ico 1 (m+b)) :
      max i (2*m+b-i) - (m+b) = m-i := by
    have bounds := Finset.mem_Ico.mp hi
    rw [max_eq_right (show i ≤ 2*m+b-i by omega)]
    omega
  have upperTerm (i : ℕ) (hi : i ∈ Finset.Ico (m+b) (2*m+b)) :
      max i (2*m+b-i) - (m+b) = i-(m+b) := by
    have bounds := Finset.mem_Ico.mp hi
    rw [max_eq_left (show 2*m+b-i ≤ i by omega)]
  have lower : (∑ i ∈ Finset.Ico 1 (m+b), (m-i)) = ∑ i ∈ Finset.range m, i := by
    have hzero : (∑ i ∈ Finset.Ico m (m+b), (m-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have bounds := Finset.mem_Ico.mp hi
      omega
    rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ m by omega) (show m ≤ m+b by omega),
      hzero, add_zero]
    trans ∑ j ∈ Finset.Ico 1 m, j
    · apply Finset.sum_bij (fun i _ => m-i)
      · intro i hi
        have bounds := Finset.mem_Ico.mp hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i hi j hj eq
        have hi' := Finset.mem_Ico.mp hi
        have hj' := Finset.mem_Ico.mp hj
        omega
      · intro j hj
        have bounds := Finset.mem_Ico.mp hj
        exact ⟨m-j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intros
        rfl
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by decide)
        (show 1 ≤ m by omega)]
      simp
  have upper : (∑ i ∈ Finset.Ico (m+b) (2*m+b), (i-(m+b))) = ∑ i ∈ Finset.range m, i := by
    apply Finset.sum_bij (fun i _ => i-(m+b))
    · intro i hi
      have bounds := Finset.mem_Ico.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj eq
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      omega
    · intro j hj
      have bounds := Finset.mem_range.mp hj
      exact ⟨j+(m+b), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros
      rfl
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ m+b by omega) (show m+b ≤ 2*m+b by omega),
    Finset.sum_congr rfl lowerTerm, Finset.sum_congr rfl upperTerm, lower, upper,
    ← two_mul, mul_comm 2, Finset.sum_range_id_mul_two]

theorem corrected_yule_root (n : ℕ) (hn : 4 ≤ n) : rootMoment .yule true n 1 = 1/2 := by
  let m := n/2
  let b := n%2
  have hsplit : n = 2*m+b := by dsimp [m,b]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hb : b ≤ 1 := by dsimp [b]; omega
  have hceil : (n+1)/2 = m+b := by omega
  have hden : n-1-(m+b) = m-1 := by omega
  let scale : ℝ := if b=0 then ((n : ℝ)-1)/n else 1
  have step (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      toll true i (n-i) =
        scale * (↑(max i (n-i) - (m+b)) / (m-1 : ℕ)) := by
    have bounds := Finset.mem_Ico.mp hi
    have hs : i+(n-i) = n := by omega
    simp [toll, scale, hs, hceil, hden, show ¬n<4 by omega, b, mul_comm]
  unfold rootMoment
  simp only [pow_one, split]
  rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum]
  have hnum := split_numerator_sum m b hm hb
  rw [← hsplit] at hnum
  rw [hnum]
  have h₁ : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
  have h₂ : ((m-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-1 ≠ 0 by omega)
  simp only [Nat.cast_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ h₂]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rcases (show b=0 ∨ b=1 by omega) with h | h
  · have hn' : (n : ℝ) = 2*m := by exact_mod_cast (by omega : n = 2*m)
    dsimp only [scale]
    rw [if_pos h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn']
    have hnonzero : (2*(m : ℝ)-1) ≠ 0 := by linarith
    field_simp [hnonzero]
    <;> ring
  · have hn' : (n : ℝ) = 2*m+1 := by exact_mod_cast (by omega : n = 2*m+1)
    dsimp only [scale]
    rw [if_neg (by omega : b ≠ 0), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hn']
    field_simp
    <;> ring

end IMoments
