import WeightedConversion.Main

namespace WeightedConversionChallenge
open WeightedConversion Tree History
variable {α : Type*} [DecidableEq α]

theorem forced_cherries {S : Tree α} (R : History S) (hS : S.unique) :
    optionCherries R.project ≤ R.D := by
  exact WeightedConversion.forced_cherries R hS

theorem doubled_duplication_bound {S : Tree α} (R : History S) (hS : S.unique)
    (hp : R.project = some S.doubled) : S.size ≤ R.D := by
  exact WeightedConversion.doubled_duplication_bound R hS hp

theorem minimum_duplications_no_losses (S : Tree α) (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (hD : R.D = S.size) :
    R.L = 0 := by
  exact WeightedConversion.minimum_duplications_no_losses S hS R hp hD

theorem copy_conservation {S : Tree α} (R : History S) (hS : S.unique) (a : α) :
    optionCopies a R.project + along a R.losses =
      (if a ∈ S.labels then 1 else 0) + along a R.dups := by
  exact WeightedConversion.copy_conservation R hS a

theorem unpaired_duplication {S : Tree α} (hS : S.unique)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    1 ≤ R.D - P.C := by
  exact WeightedConversion.unpaired_duplication hS R hp P

theorem baseline_cost (S : Tree α) (d l c : ℝ) :
    (Pairing.none (History.baseline S)).cost d l c = S.size * d := by
  exact WeightedConversion.baseline_cost S d l c

theorem optimal_lower_bound (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (R : History S) (hp : R.project = some S.doubled) (P : Pairing R) :
    min (S.size * d) (d + S.size * c) ≤ P.cost d l c := by
  exact WeightedConversion.optimal_lower_bound S hS d l c hd hl hc R hp P

theorem exact_optimum (S : Tree α) (hS : S.unique) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    IsLeast (attainable S d l c) (min (S.size * d) (d + S.size * c)) := by
  exact WeightedConversion.exact_optimum S hS d l c hd hl hc

theorem strict_improvement_iff (S : Tree α) (d c : ℝ) :
    min (S.size * d) (d + S.size * c) < S.size * d ↔
      d < S.size * (d - c) := by
  exact WeightedConversion.strict_improvement_iff S d c

theorem every_discount_fails (d l c : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hl : 0 ≤ l) :
    ∃ k : ℕ,
      IsLeast (attainable (comb k) d l c)
        (min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c)) ∧
      min ((k + 1 : ℕ) * d) (d + (k + 1 : ℕ) * c) < (k + 1 : ℕ) * d := by
  exact WeightedConversion.every_discount_fails d l c hc hcd hl

theorem positive_unbounded_gap (k : ℕ) :
    let m : ℕ := 2 * k + 3
    let c : ℝ := 1 / m
    0 < c ∧ IsLeast (attainable (comb (2 * k + 2)) 1 1 c) 2 ∧
      (k : ℝ) * 2 < (Pairing.none (History.baseline (comb (2 * k + 2)))).cost 1 1 c := by
  exact WeightedConversion.positive_unbounded_gap k

theorem zero_conversion_optimum (S : Tree ℕ) (hS : S.unique) (l : ℝ) (hl : 0 ≤ l) :
    IsLeast (attainable S 1 l 0) 1 := by
  exact WeightedConversion.zero_conversion_optimum S hS l hl

theorem uniform_lca_iff (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    (∀ S : Tree ℕ, S.unique → IsLeast (attainable S d l c) (S.size * d)) ↔ d ≤ c := by
  exact WeightedConversion.uniform_lca_iff d l c hd hl hc

end WeightedConversionChallenge
