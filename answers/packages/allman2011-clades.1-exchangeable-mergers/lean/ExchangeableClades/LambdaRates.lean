module

public import ExchangeableClades.LambdaDefs
public import Mathlib.Data.Finset.Powerset
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ExchangeableClades

open scoped BigOperators

theorem lambda_binomial_pointwise (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
  calc
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (x + (1 - x)) ^ n := (add_pow x (1 - x) n).symm
    _ = 1 := by simp

theorem lambdaKernel_binomial (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), n.choose k • lambdaKernel n k) = 1 := by
  calc
    (∑ k ∈ Finset.range (n + 1), n.choose k • lambdaKernel n k) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.X ^ k * (1 - Polynomial.X : Polynomial ℝ) ^ (n - k) *
            (n.choose k : Polynomial ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [lambdaKernel, nsmul_eq_mul]
      ring
    _ = (Polynomial.X + (1 - Polynomial.X : Polynomial ℝ)) ^ n :=
      (add_pow Polynomial.X (1 - Polynomial.X : Polynomial ℝ) n).symm
    _ = 1 := by simp

/-- Summing over all possible numbers of untagged participants gives exactly
the mass of Lambda, independently of the current number of blocks. -/
theorem lambdaFunctional_pair_rate (L : Polynomial ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * lambdaFunctionalRate L n k) = L 1 := by
  have h := congrArg (fun p => L p) (lambdaKernel_binomial n)
  simp only [map_sum, map_nsmul] at h
  simpa only [nsmul_eq_mul, lambdaFunctionalRate] using h

theorem lambdaAtomic_pair_rate {m : ℕ} (weight location : Fin m → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * lambdaAtomicRate weight location n k) = ∑ j, weight j := by
  unfold lambdaAtomicRate
  calc
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        ∑ j, weight j * location j ^ k * (1 - location j) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1), ∑ j,
          weight j * ((n.choose k : ℝ) * location j ^ k *
            (1 - location j) ^ (n - k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑ k ∈ Finset.range (n + 1),
          weight j * ((n.choose k : ℝ) * location j ^ k *
            (1 - location j) ^ (n - k)) := Finset.sum_comm
    _ = ∑ j, weight j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, lambda_binomial_pointwise, mul_one]

theorem lambdaAtomicRate_nonneg {m n k : ℕ} {weight location : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ weight j) (hx : ∀ j, 0 ≤ location j)
    (hx1 : ∀ j, location j ≤ 1) :
    0 ≤ lambdaAtomicRate weight location n k := by
  unfold lambdaAtomicRate
  apply Finset.sum_nonneg
  intro j _
  have hj := hw j
  have hxj := hx j
  have hyj : 0 ≤ 1 - location j := sub_nonneg.mpr (hx1 j)
  positivity

/-- Genuine merger subsets containing a fixed tagged pair, rather than an
abstract binomial coefficient. -/
theorem tagged_subset_count {α : Type*} [DecidableEq α]
    (F : Finset α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (k : ℕ) (hk : 2 ≤ k) :
    ((F.powersetCard k).filter (fun I => ({a, b} : Finset α) ⊆ I)).card =
      (F.card - 2).choose (k - 2) := by
  have hsub : ({a, b} : Finset α) ⊆ F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · have he : x = b := Finset.mem_singleton.mp hx
      exact he.symm ▸ hb
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  simpa only [hcard] using
    Finset.card_filter_powersetCard_subset ({a, b} : Finset α) F k hsub
      (by simpa only [hcard] using hk)

/-- Total rate over actual merger selections that contain both tagged blocks. -/
theorem lambdaFunctional_tagged_pair_rate {α : Type*} [DecidableEq α]
    (F : Finset α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    (∑ j ∈ Finset.range (F.card - 2 + 1),
      (((F.powersetCard (j + 2)).filter
        (fun I => ({a, b} : Finset α) ⊆ I)).card : ℝ) *
        lambdaFunctionalRate L (F.card - 2) j) = L 1 := by
  calc
    _ = ∑ j ∈ Finset.range (F.card - 2 + 1),
        ((F.card - 2).choose j : ℝ) * lambdaFunctionalRate L (F.card - 2) j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [tagged_subset_count F ha hb hab (j + 2) (by omega)]
      simp
    _ = L 1 := lambdaFunctional_pair_rate L (F.card - 2)

/-- The same actual-subset identity for every finite atomic Lambda measure. -/
theorem lambdaAtomic_tagged_pair_rate {α : Type*} [DecidableEq α] {m : ℕ}
    (F : Finset α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (weight location : Fin m → ℝ) :
    (∑ j ∈ Finset.range (F.card - 2 + 1),
      (((F.powersetCard (j + 2)).filter
        (fun I => ({a, b} : Finset α) ⊆ I)).card : ℝ) *
        lambdaAtomicRate weight location (F.card - 2) j) = ∑ i, weight i := by
  calc
    _ = ∑ j ∈ Finset.range (F.card - 2 + 1),
        ((F.card - 2).choose j : ℝ) *
          lambdaAtomicRate weight location (F.card - 2) j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [tagged_subset_count F ha hb hab (j + 2) (by omega)]
      simp
    _ = ∑ i, weight i := lambdaAtomic_pair_rate weight location (F.card - 2)

end ExchangeableClades
