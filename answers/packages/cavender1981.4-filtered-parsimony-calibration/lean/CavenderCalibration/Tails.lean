import CavenderCalibration.Model

noncomputable section
open scoped BigOperators
namespace CavenderCalibration

theorem run_one {n : ℕ} (E : Experiment n) : run E (fun _ => 1) = 1 := by
  induction E with
  | stop => rfl
  | step s next ih =>
    simp only [run, ih, mul_one]
    exact law_total s

theorem run_mono {n : ℕ} (E : Experiment n) {f g : List Pattern → ℝ}
    (h : ∀ xs, f xs ≤ g xs) : run E f ≤ run E g := by
  induction E generalizing f g with
  | stop => exact h []
  | step s next ih =>
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (ih x (fun xs => h (x :: xs))) (law_nonneg s x)

theorem run_congr {n : ℕ} (E : Experiment n) {f g : List Pattern → ℝ}
    (h : ∀ xs, f xs = g xs) : run E f = run E g := by
  congr 1
  funext xs
  exact h xs

theorem bin_tail_bounds (n k : ℕ) : 0 ≤ binTail n k ∧ binTail n k ≤ 1 := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0 <;> simp [binTail, hk]
  | succ n ih =>
    cases k with
    | zero => norm_num [binTail]
    | succ k =>
      obtain ⟨h0, h1⟩ := ih k
      obtain ⟨g0, g1⟩ := ih (k + 1)
      constructor <;> simp only [binTail] <;> linarith

theorem bin_tail_antitone_step (n k : ℕ) : binTail n (k + 1) ≤ binTail n k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0 <;> simp [binTail, hk]
  | succ n ih =>
    cases k with
    | zero => simpa only [binTail] using (bin_tail_bounds (n + 1) 1).2
    | succ k =>
      have h := ih k
      have g := ih (k + 1)
      simp only [binTail]
      linarith

theorem count_tail_zero {n : ℕ} (E : Experiment n) : countTail E 0 = 1 := by
  simpa [countTail] using run_one E

theorem count_tail_step {n : ℕ} (s : Site) (next : Pattern → Experiment n) (k : ℕ) :
    countTail (.step s next) (k + 1) =
      ∑ x : Pattern, law s x *
        countTail (next x) (if wrongPattern x then k else k + 1) := by
  simp only [countTail, run]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply run_congr
  intro xs
  cases h : wrongPattern x <;> simp [count, h, Nat.add_comm]

/-- No independence is assumed: parameters may depend on the complete past. -/
theorem adaptive_binomial_domination {n : ℕ} (E : Experiment n) (k : ℕ) :
    countTail E k ≤ binTail n k := by
  induction E generalizing k with
  | stop =>
    by_cases hk : k = 0 <;> simp [countTail, run, count, binTail, hk]
  | @step n s next ih =>
    cases k with
    | zero => simp [count_tail_zero, binTail]
    | succ k =>
      rw [count_tail_step]
      calc
        (∑ x : Pattern, law s x *
            countTail (next x) (if wrongPattern x then k else k + 1)) ≤
            ∑ x : Pattern, law s x *
              (if wrongPattern x then binTail n k else binTail n (k + 1)) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (law_nonneg s x)
          cases h : wrongPattern x <;> simp only [h, Bool.false_eq_true, if_false, if_true]
          · exact ih x (k + 1)
          · exact ih x k
        _ = wrongRate s * binTail n k + (1 - wrongRate s) * binTail n (k + 1) :=
          law_split s _ _
        _ ≤ binTail (n + 1) (k + 1) := by
          have hq := wrong_rate_le_third s
          have hm := bin_tail_antitone_step n k
          have hp := mul_nonneg (show 0 ≤ (1 / 3 : ℝ) - wrongRate s by linarith)
            (show 0 ≤ binTail n k - binTail n (k + 1) by linarith)
          simp only [binTail]
          nlinarith

theorem worst_count_tail (n k : ℕ) :
    countTail (worstExperiment n) k = binTail n k := by
  induction n generalizing k with
  | zero =>
    by_cases hk : k = 0 <;> simp [worstExperiment, countTail, run, count, binTail, hk]
  | succ n ih =>
    cases k with
    | zero => simp [count_tail_zero, binTail]
    | succ k =>
      rw [worstExperiment, count_tail_step]
      simp_rw [ih]
      have hs : (∑ x : Pattern, law worstSite x *
          binTail n (if wrongPattern x then k else k + 1)) =
          ∑ x : Pattern, law worstSite x *
            (if wrongPattern x then binTail n k else binTail n (k + 1)) := by
        apply Finset.sum_congr rfl
        intro x _
        cases h : wrongPattern x <;> simp [h]
      rw [hs, law_split, worst_rate]
      simp only [binTail]
      ring

theorem bin_tail_above (n k : ℕ) (h : n < k) : binTail n k = 0 := by
  induction n generalizing k with
  | zero => simp [binTail, show k ≠ 0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binTail, ih k (by omega), ih (k + 1) (by omega)]
      ring

theorem bin_tail_diagonal (n : ℕ) : binTail n n = (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [binTail]
  | succ n ih =>
    rw [binTail, ih, bin_tail_above n (n + 1) (by omega), pow_succ]
    ring

end CavenderCalibration
