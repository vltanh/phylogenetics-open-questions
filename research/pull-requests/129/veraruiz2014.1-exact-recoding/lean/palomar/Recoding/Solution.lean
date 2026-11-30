import Recoding.Main
import Recoding.Conditional

namespace RecodingChallenge
open scoped BigOperators
open Recoding
variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

theorem rankOne_rate_matrix (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M)
    (hsmall : e * M ^ 2 < 1) (hzero : ∑ i, x i = 0) :
    IsRateMatrix (rankOneQ x e)  := by
  exact Recoding.rankOne_rate_matrix x e M he hM hx hsmall hzero

theorem rankOne_entry_error (x : S → ℝ) (e M : ℝ)
    (he : 0 ≤ e) (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ M) (i j : S) :
    |rankOneQ x e i j - rankOneQ x 0 i j| ≤ e * M ^ 2  := by
  exact Recoding.rankOne_entry_error x e M he hM hx i j

theorem rankOne_lumpability_iff (x : S → ℝ) (e : ℝ) (he : e ≠ 0) (b : S → C) :
    Lumpable (rankOneQ x e) b ↔ BlockZero x b ∨ ConstantOnBlocks x b  := by
  exact Recoding.rankOne_lumpability_iff x e he b

theorem positive_close_binary_reduction (a : S → ℝ) (B η : ℝ)
    (ha : ∀ i, 0 < a i) (hB : 0 < B) (hBA : B < ∑ i, a i)
    (hη : 0 < η) (hη1 : η < 1) :
    let H := 2 * (∑ i, a i) + 1
    let e := η / (2 * H ^ 2)
    IsRateMatrix (rankOneQ (augmented a B) e) ∧
      (∀ i j, |rankOneQ (augmented a B) e i j - rankOneQ (augmented a B) 0 i j| ≤ η / 2) ∧
      (BinaryRecoding (rankOneQ (augmented a B) e) ↔ subsetSum a B)  := by
  exact Recoding.positive_close_binary_reduction a B η ha hB hBA hη hη1

theorem phylogenetic_exact_conditional_test
    {I S C : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C]
    (P : S → S → ℝ) (b : S → C) (hb : Function.Surjective b) (hl : Lumpable P b)
    (x : I → S) (observed : I → C) (T : (I → C) → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hpos : pairProduct x observed (fun i c => blockRate P b i c) ≠ 0) :
    (∑ y ∈ rejected (marginFibre (b ∘ x) observed) T u,
       pairProduct x y (fun i c => blockRate P b i c)) /
      (∑ y ∈ marginFibre (b ∘ x) observed,
       pairProduct x y (fun i c => blockRate P b i c)) ≤ u  := by
  exact Recoding.phylogenetic_exact_conditional_test P b hb hl x observed T u hu hpos

end RecodingChallenge
