import WeightedConversion.Defs

namespace WeightedConversionChallenge
open WeightedConversion Tree History
variable {α : Type*} [DecidableEq α]

theorem forced_cherries {S : Tree α} (R : History S) (hS : S.unique) :
    optionCherries R.project ≤ R.D := by
  sorry

theorem doubled_duplication_bound {S : Tree α} (R : History S) (hS : S.unique)
    (hp : R.project = some S.doubled) : S.size ≤ R.D := by
  sorry

theorem minimum_duplications_no_losses (S : Tree α) (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (hD : R.D = S.size) :
    R.L = 0 := by
  sorry

theorem copy_conservation {S : Tree α} (R : History S) (hS : S.unique) (a : α) :
    optionCopies a R.project + along a R.losses =
      (if a ∈ S.labels then 1 else 0) + along a R.dups := by
  sorry

theorem unpaired_duplication {S : Tree α} (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  sorry

theorem baseline_cost (S : Tree α) (d l c : ℝ) :
    (Pairing.none (History.baseline S)).cost d l c = S.size * d := by
  sorry

theorem optimal_lower_bound (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  sorry

theorem exact_optimum (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (attainable S d l c) (min (S.size * d) (d + S.size * c)) := by
  sorry

theorem strict_improvement_iff (S : Tree α) (d c : ℝ) :
    min (S.size * d) (d + S.size * c) < S.size * d ↔
      d < S.size * (d - c) := by
  sorry

theorem every_discount_fails (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (attainable (comb k) d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  sorry

theorem positive_unbounded_gap (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (attainable (comb (2 * k + 2)) 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  sorry

theorem zero_conversion_optimum (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (attainable S 1 l 0) 1 := by
  sorry

theorem uniform_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (attainable S d l c) (S.size * d)) ↔ d ≤ c := by
  sorry

end WeightedConversionChallenge
