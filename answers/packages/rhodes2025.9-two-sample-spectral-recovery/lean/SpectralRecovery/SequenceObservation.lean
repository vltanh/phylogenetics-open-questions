module

public import SpectralRecovery.Model

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SpectralRecovery.Sequence

theorem jc_pair_nonnegative (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (a b : Fin 4) : 0 ≤ jcPairProbability z a b := by
  unfold jcPairProbability
  split_ifs <;> linarith

theorem jc_pair_total (z : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, jcPairProbability z a b) = 1 := by
  norm_num [jcPairProbability, Fin.sum_univ_succ]
  ring

/-- `lem:linked` Aggregating the 16 JC nucleotide-pair patterns gives the literal match/mismatch observation kernel. -/
theorem jc_pair_match_marginal (z : ℝ) (s : Bool) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      if decide (a = b) = s then jcPairProbability z a b else 0) =
      matchProbability z s := by
  cases s <;> norm_num [jcPairProbability, matchProbability, Fin.sum_univ_succ] <;> ring

theorem match_kernel_normalized (z : ℝ) :
    matchProbability z false + matchProbability z true = 1 := by
  simp [matchProbability]
  ring

theorem centered_match_mean (z : ℝ) :
    matchProbability z false * matchScore false +
      matchProbability z true * matchScore true = z := by
  simp [matchProbability, matchScore]
  ring

theorem sum_scale {α : Type*} (a : ℝ) (f : α → ℝ) (xs : List α) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem prefixed_moment (z : ℝ) (b : Bool) (n : ℕ) :
    ((binaryWords n).map fun w =>
      patternProbability z (b::w) * patternScore (b::w)).sum =
      (matchProbability z b * matchScore b) * conditionalMoment z n := by
  have hfun : (fun w : List Bool =>
      patternProbability z (b::w) * patternScore (b::w)) =
      fun w => (matchProbability z b * matchScore b) *
        (patternProbability z w * patternScore w) := by
    funext w
    simp only [patternProbability, patternScore]
    ring
  rw [hfun, sum_scale]
  rfl

theorem conditional_moment_step (z : ℝ) (n : ℕ) :
    conditionalMoment z (n+1) = z * conditionalMoment z n := by
  change (((binaryWords n).map (false :: ·) ++
      (binaryWords n).map (true :: ·)).map
      (fun w => patternProbability z w * patternScore w)).sum = _
  rw [List.map_append, List.sum_append]
  simp only [List.map_map, Function.comp_def]
  rw [prefixed_moment, prefixed_moment]
  rw [← add_mul, centered_match_mean]

/-- `lem:linked` The literal linked-block observation statistic gives the nth power of the JC contrast. All n sites use the same conditional contrast z. -/
theorem linked_score_moment (z : ℝ) (n : ℕ) : conditionalMoment z n = z^n := by
  induction n with
  | zero => simp [conditionalMoment, binaryWords, patternProbability, patternScore]
  | succ n ih => rw [conditional_moment_step, ih, pow_succ]; ring

/-- `lem:linked` The observable statistic is bounded independently of block length. -/
theorem pattern_score_bound (w : List Bool) : |patternScore w| ≤ 1 := by
  induction w with
  | nil => norm_num [patternScore]
  | cons b w ih =>
      have hb : |matchScore b| ≤ 1 := by cases b <;> norm_num [matchScore]
      simp only [patternScore, abs_mul]
      simpa using mul_le_mul hb ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- `lem:linked` The conditional score moment is a clock exponential. -/
theorem conditional_laplace_sample (ν t : ℝ) (k : ℕ) :
    conditionalMoment (Real.exp (-ν*t)) k = Real.exp (-(ν*(k:ℝ))*t) := by
  rw [linked_score_moment, ← Real.exp_natCast_mul]
  congr 1
  ring

end SpectralRecovery.Sequence
