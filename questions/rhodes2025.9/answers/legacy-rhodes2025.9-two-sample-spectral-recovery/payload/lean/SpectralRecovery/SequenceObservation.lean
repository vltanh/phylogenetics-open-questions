import Mathlib

/-!
# Literal two-copy Jukes--Cantor observations

`z = exp (-(8 μ / 3) t)` is the usual JC two-leaf contrast at coalescence
time t and per-lineage substitution rate μ. The 16 pair probabilities use
a stationary uniform ancestral base. Independent sites sharing the same genealogy give the product
pattern probabilities below. No moment-identifiability conclusion is assumed.

Integrating these conditional finite identities over the coalescence-time
law is ordinary finite linearity of expectation, described in the manuscript.
The continuous probability-space construction is not reimplemented here.
-/

noncomputable section
open scoped BigOperators

namespace SpectralRecovery.Sequence

def jcPairProbability (z : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1 + 3*z)/16 else (1-z)/16

def matchProbability (z : ℝ) (b : Bool) : ℝ :=
  if b then (1 + 3*z)/4 else 3*(1-z)/4

def matchScore (b : Bool) : ℝ := if b then 1 else -(1/3)

theorem jc_pair_nonnegative (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (a b : Fin 4) : 0 ≤ jcPairProbability z a b := by
  unfold jcPairProbability
  split_ifs <;> linarith

theorem jc_pair_total (z : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, jcPairProbability z a b) = 1 := by
  norm_num [jcPairProbability, Fin.sum_univ_succ]
  ring

/-- Aggregating the 16 JC nucleotide-pair patterns gives the literal
match/mismatch observation kernel. -/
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

def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

def patternProbability (z : ℝ) : List Bool → ℝ
  | [] => 1
  | b :: w => matchProbability z b * patternProbability z w

def patternScore : List Bool → ℝ
  | [] => 1
  | b :: w => matchScore b * patternScore w

def conditionalMoment (z : ℝ) (n : ℕ) : ℝ :=
  ((binaryWords n).map fun w => patternProbability z w * patternScore w).sum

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

/-- The literal linked-block observation statistic gives the nth power of
the JC contrast. All n sites use the same conditional contrast z. -/
theorem linked_score_moment (z : ℝ) (n : ℕ) : conditionalMoment z n = z^n := by
  induction n with
  | zero => simp [conditionalMoment, binaryWords, patternProbability, patternScore]
  | succ n ih => rw [conditional_moment_step, ih, pow_succ]; ring

/-- The observable statistic is bounded independently of block length. -/
theorem pattern_score_bound (w : List Bool) : |patternScore w| ≤ 1 := by
  induction w with
  | nil => norm_num [patternScore]
  | cons b w ih =>
      have hb : |matchScore b| ≤ 1 := by cases b <;> norm_num [matchScore]
      simp only [patternScore, abs_mul]
      simpa using mul_le_mul hb ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- Thus k linked sites reveal the Laplace transform at the kth known
mutation-clock multiple, after mixing over the genealogy. -/
theorem conditional_laplace_sample (ν t : ℝ) (k : ℕ) :
    conditionalMoment (Real.exp (-ν*t)) k = Real.exp (-(ν*(k:ℝ))*t) := by
  rw [linked_score_moment, ← Real.exp_natCast_mul]
  congr 1
  ring

end SpectralRecovery.Sequence
