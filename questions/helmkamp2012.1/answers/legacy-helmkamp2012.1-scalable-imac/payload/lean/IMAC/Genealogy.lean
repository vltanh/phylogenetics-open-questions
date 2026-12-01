module
public import IMAC.Defs

@[expose] public section
namespace IMAC

theorem pairTimes_length (g : Gene) :
    (pairTimes g).length = redCount g * blueCount g := by
  induction g with
  | red => simp [pairTimes, redCount, blueCount]
  | blue => simp [pairTimes, redCount, blueCount]
  | join t l r hl hr =>
      simp only [pairTimes, List.length_append, List.length_replicate, hl, hr,
        redCount, blueCount, crossCount]
      ring

theorem compressed_sum (g : Gene) : massSum g = (pairTimes g).sum := by
  induction g with
  | red => simp [massSum, pairTimes]
  | blue => simp [massSum, pairTimes]
  | join t l r hl hr =>
      simp [massSum, pairTimes, hl, hr, List.sum_append, List.sum_replicate,
        nsmul_eq_mul, add_assoc]

theorem linear_event_count (g : Gene) :
    mergeCount g + 1 = redCount g + blueCount g := by
  induction g with
  | red => simp [mergeCount, redCount, blueCount]
  | blue => simp [mergeCount, redCount, blueCount]
  | join t l r hl hr =>
      simp only [mergeCount, redCount, blueCount]
      omega

/-- The local unresolved-pair decrease, without truncated subtraction. -/
theorem merge_mass_identity (a b c d : ℕ) :
    a*b+c*d+(a*d+c*b) = (a+c)*(b+d) := by ring

/-- The evaluator equals the mean of all original cross-pair times whenever
both sampled populations are nonempty. -/
theorem compressed_mean (g : Gene) :
    massSum g / (redCount g * blueCount g : ℕ) =
      (pairTimes g).sum / (pairTimes g).length := by
  rw [compressed_sum, pairTimes_length]
end IMAC
