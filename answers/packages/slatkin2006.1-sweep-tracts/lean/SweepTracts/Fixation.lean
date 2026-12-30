module

public import SweepTracts.Generation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (n : ℕ) (w : ℝ) (hn : 0 < n) (hw : 1 < w)
variable (K : ℝ) (hk₀ : 0 < K) (hk₁ : w+1 < (w-1)*K) (hn' : 2*K ≤ n)

include hw hk₀ hk₁ in
theorem bonus_positive : 0 < bonus w K := by
  exact mul_pos (add_pos (positive_gap w hw K hk₀ hk₁) (Real.log_pos (by norm_num)))
    (Real.exp_pos _)

private theorem odds_range (k : ℕ) (hk : k ≤ n) :
    -Real.log (n+1:ℝ) ≤ odds n k ∧ odds n k ≤ Real.log (n+1:ℝ) := by
  have h : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have h₁ := Real.log_nonneg (show 1 ≤ (k+1:ℝ) by linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ (n-k+1:ℝ) by linarith)
  have h₃ := Real.log_le_log (by positivity : 0 < (k+1:ℝ)) (by linarith : (k+1:ℝ) ≤ n+1)
  have h₄ := Real.log_le_log (show 0 < (n-k+1:ℝ) by linarith)
    (by linarith : (n-k+1:ℝ) ≤ n+1)
  unfold odds
  constructor <;> linarith

include hn hw hk₀ hk₁ hn' in
/-- `thm:selection` Finite-time tail bound for nonabsorption. -/
theorem absorption_bound (t : ℕ) :
    (t:ℝ)*driftGap w K * interior n w t ≤ 2*Real.log (n+1:ℝ) + bonus w K := by
  have h₁ : (t:ℝ)*driftGap w K * interior n w t ≤
      countMean n w t (merit n w K) - countMean n w 0 (merit n w K) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hδ := positive_gap w hw K hk₀ hk₁
      have hs := mul_le_mul_of_nonneg_left (interior_drop n w hn hw t)
        (show 0 ≤ ((t:ℝ)+1)*driftGap w K by positivity)
      push_cast
      linarith only [hs,ih,merit_step n w hn hw K hk₀ hk₁ hn' t]
  have h₂ : countMean n w t (merit n w K) ≤ Real.log (n+1:ℝ) + bonus w K := by
    refine le_trans (b := (∑ k ∈ Finset.range (n+1), generation n w t k) *
      (Real.log (n+1:ℝ)+bonus w K)) ?_ (by rw [generation_total n w hn,one_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
      (generation_nonneg n w hn hw t k)
    unfold merit
    apply add_le_add (odds_range n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2
    split
    · exact le_rfl
    · exact (bonus_positive w hw K hk₀ hk₁).le
  have h₃ : -Real.log (n+1:ℝ) ≤ countMean n w 0 (merit n w K) := by
    rw [initial_count n w hn]
    simpa [merit] using (odds_range n 1 hn).1
  linarith

include hw hk₀ hk₁ in
theorem window_positive : 0 < window n w K := by
  have h₁ := positive_gap w hw K hk₀ hk₁
  have h₂ := bonus_positive w hw K hk₀ hk₁
  have h₃ : 0 < 1-1/w := by rw [sub_pos,div_lt_iff₀ (by linarith)]; linarith
  have h₄ := Real.log_nonneg (show 1 ≤ (n+1:ℝ) by simp)
  unfold window
  exact Nat.ceil_pos.mpr (by positivity)

include hn hw hk₀ hk₁ hn' in
/-- `thm:selection` Positive probability of timely fixation. -/
theorem fixation (t : ℕ) (ht : window n w K ≤ t) :
    (1-1/w)/2 ≤ generation n w t n := by
  have hδ := positive_gap w hw K hk₀ hk₁
  have h₀ : 0 < 1-1/w := by rw [sub_pos,div_lt_iff₀ (by linarith)]; linarith
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le
    (window_positive n w hw K hk₀ hk₁) ht)
  have hw' := (div_le_iff₀ (mul_pos hδ h₀)).mp (Nat.ceil_le.mp ht)
  have hI : interior n w t ≤ (1-1/w)/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos ht' hδ)
    linarith only [hw',absorption_bound n w hn hw K hk₀ hk₁ hn' t]
  unfold interior at hI
  linarith [zero_bound n w hn hw t]

include hw hk₀ hk₁ in
/-- `thm:selection` A sufficient sweep window grows at most logarithmically. -/
theorem logarithmic_window (hn₂ : 2 ≤ n) :
    (window n w K : ℝ) ≤
      ((8 + 2*bonus w K/Real.log 2)/(driftGap w K*(1-1/w)) + 1/Real.log 2) *
      Real.log n := by
  have hδ := positive_gap w hw K hk₀ hk₁
  have h₀ : 0 < 1-1/w := by rw [sub_pos,div_lt_iff₀ (by linarith)]; linarith
  have h₁ := bonus_positive w hw K hk₀ hk₁
  have hn₂' : (2:ℝ) ≤ n := by exact_mod_cast hn₂
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlog' := Real.log_le_log (by norm_num) hn₂'
  have hl := Real.log_nonneg (show 1 ≤ (n+1:ℝ) by simp)
  have hh : Real.log (n+1:ℝ) ≤ 2*Real.log n := by
    have he := Real.log_le_log (by positivity) (by nlinarith : (n+1:ℝ) ≤ n^2)
    rw [Real.log_pow,Nat.cast_ofNat] at he
    exact he
  unfold window
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (mul_pos hδ h₀).le
    have ht : bonus w K ≤ bonus w K / Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
      exact mul_le_mul_of_nonneg_left hlog' h₁.le
    rw [mul_div_assoc]
    linarith
  · rw [one_mul,one_le_div hlog]
    exact hlog'

/-- `thm:selection` Existence of a count cutoff with positive drift. -/
theorem choose_cutoff (w : ℝ) (hw : 1 < w) :
    ∃ K : ℝ, 0 < K ∧ w+1 < (w-1)*K := by
  have h : 0 < w-1 := by linarith
  refine ⟨(w+2)/(w-1),div_pos (by linarith) h,?_⟩
  field_simp
  linarith

end SweepTracts
