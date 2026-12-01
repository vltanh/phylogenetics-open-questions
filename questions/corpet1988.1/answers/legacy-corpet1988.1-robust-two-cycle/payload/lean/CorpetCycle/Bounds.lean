module

public import CorpetCycle.Defs

@[expose] public section

namespace CorpetCycle

open scoped BigOperators

@[simp] theorem eval_add (f g : Feature) (θ : Parameters) :
    eval (f+g) θ = eval f θ + eval g θ := by
  simp [eval, Int.cast_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem eval_sub (f g : Feature) (θ : Parameters) :
    eval (f-g) θ = eval f θ - eval g θ := by
  simp [eval, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem eval_center (f : Feature) :
    eval f centerParameters = (centerScore f : ℝ) := by
  simp [eval, centerParameters, centerScore, Int.cast_sum, Int.cast_mul]

/-- Paper Lemma 1. A strict finite linear certificate remains strict throughout
    the open L-infinity ball, including a radius attained by a comparison. -/
theorem dominance_sound {f g : Feature} {θ : Parameters}
    (hθ : InBox θ) (h : Dominates f g) : eval g θ < eval f θ := by
  let d : Feature := f - g
  have hd : 0 < centerScore d := by
    have heq : centerScore d = centerScore f - centerScore g := by
      simp [d, centerScore, sub_mul, Finset.sum_sub_distrib]
    rw [heq]
    exact h.1
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra hn
    push_neg at hn
    have : centerScore d = 0 := by simp [centerScore, hn]
    omega
  have hweak (i : Fin 7) :
      |(d i : ℝ) * (θ i - (center i : ℝ))| ≤ |(d i : ℝ)| * ((4 : ℝ) / 5) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hθ i).le (abs_nonneg _)
  have hstrict :
      |(d k : ℝ) * (θ k - (center k : ℝ))| < |(d k : ℝ)| * ((4 : ℝ) / 5) := by
    rw [abs_mul]
    apply mul_lt_mul_of_pos_left (hθ k)
    exact abs_pos.mpr (by exact_mod_cast hk)
  have hsum :
      (∑ i, |(d i : ℝ) * (θ i - (center i : ℝ))|) <
      (∑ i, |(d i : ℝ)| * ((4 : ℝ) / 5)) := by
    exact Finset.sum_lt_sum (fun i _ => hweak i) ⟨k, Finset.mem_univ _, hstrict⟩
  have herror : |eval d θ - (centerScore d : ℝ)| <
      (normOne d : ℝ) * ((4 : ℝ) / 5) := by
    calc
      |eval d θ - (centerScore d : ℝ)| =
          |∑ i, (d i : ℝ) * (θ i - (center i : ℝ))| := by
            congr 1
            simp [eval, centerScore, mul_sub, Finset.sum_sub_distrib,
              Int.cast_sum, Int.cast_mul]
      _ ≤ ∑ i, |(d i : ℝ) * (θ i - (center i : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i, |(d i : ℝ)| * ((4 : ℝ) / 5) := hsum
      _ = (normOne d : ℝ) * ((4 : ℝ) / 5) := by
        simp [normOne, Finset.sum_mul, Int.cast_sum, Int.cast_abs]
  have hbound : (normOne d : ℝ) * ((4 : ℝ) / 5) ≤ (centerScore d : ℝ) := by
    have heq : centerScore d = centerScore f - centerScore g := by
      simp [d, centerScore, sub_mul, Finset.sum_sub_distrib]
    have hz : 4 * normOne d ≤ 5 * centerScore d := by
      rw [heq]
      exact h.2
    have hr : (4 : ℝ) * (normOne d : ℝ) ≤ 5 * (centerScore d : ℝ) := by
      exact_mod_cast hz
    linarith
  have hpositive : 0 < eval d θ := by
    have hlower := (abs_lt.mp herror).1
    linarith
  simpa [d, sub_pos] using hpositive

/-- The neighborhood stays inside the positive-score domain of the source. -/
theorem parameters_positive {θ : Parameters} (hθ : InBox θ) : ∀ i, 0 < θ i := by
  intro i
  have h := (abs_lt.mp (hθ i)).1
  have hc : (1 : ℝ) ≤ (center i : ℝ) := by
    fin_cases i <;> norm_num [center]
  linarith

end CorpetCycle
