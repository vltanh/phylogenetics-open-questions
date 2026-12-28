module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma contrast_off {p y q α : ℝ} (hp : 0 ≤ p) (hy : α * q ≤ y) :
    α * p * q - p * y ≤ 0 := by
  rw [mul_assoc, mul_left_comm]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hy hp)

private lemma product_error {a b c d ε : ℝ} (he : 0 ≤ ε)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) :
    |a * b - c * d| ≤ 2 * ε := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  calc
    _ ≤ ε * 1 + 1 * ε :=
      add_le_add (mul_le_mul hac hb.2 hb.1 he) (mul_le_mul hc.2 hbd (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem separation_by_contrast {U : Type} (S : Set U) (p y : U → ℝ)
    (α : ℝ) (hp : ∀ i, 0 ≤ p i) (hi : ∀ i ∈ S, α * p i < y i)
    (ho : ∀ i ∉ S, y i = α * p i)
    (anchor : ∃ j ∉ S, 0 < p j) (i : U) :
    i ∈ S ↔ ∃ j, 0 < y i * p j - p i * y j := by
  constructor
  · intro h
    obtain ⟨j, hj, hpj⟩ := anchor
    refine ⟨j, ?_⟩
    rw [ho j hj, ← mul_left_comm α, ← mul_assoc, ← sub_mul]
    exact mul_pos (sub_pos.mpr (hi i h)) hpj
  · rintro ⟨j, h⟩
    by_contra hn
    have hlow : α * p j ≤ y j := by
      by_cases hj : j ∈ S
      · exact (hi j hj).le
      · exact (ho j hj).symm.le
    rw [ho i hn] at h
    exact h.not_ge (contrast_off (hp i) hlow)

theorem robust_contrast {U : Type} (S : Set U) (p y u v : U → ℝ)
    (α ε : ℝ) (he : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (closeP : ∀ i, |u i - p i| ≤ ε) (closeY : ∀ i, |v i - y i| ≤ ε)
    (hylo : ∀ i, α * p i ≤ y i)
    (ho : ∀ i ∉ S, y i = α * p i)
    (anchor : ∃ j ∉ S, 0 < p j ∧ ∀ i ∈ S, 8 * ε < (y i - α * p i) * p j)
    (i : U) :
    i ∈ S ↔ ∃ j, 4 * ε < v i * u j - u i * v j := by
  have bound (j : U) :
      |(v i * u j - u i * v j) - (y i * p j - p i * y j)| ≤ 4 * ε := by
    have h₁ := product_error he (hu j) (hy i) (closeY i) (closeP j)
    have h₂ := product_error he (hv j) (hp i) (closeP i) (closeY j)
    rw [show (v i * u j - u i * v j) - (y i * p j - p i * y j) =
        (v i * u j - y i * p j) + -(u i * v j - p i * y j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg, show 4 * ε = 2 * ε + 2 * ε by ring]
    exact add_le_add h₁ h₂
  constructor
  · intro hi
    obtain ⟨j, hj, _, hgap⟩ := anchor
    refine ⟨j, ?_⟩
    have hlo := (abs_le.mp (bound j)).1
    rw [ho j hj] at hlo
    linarith only [hlo, hgap i hi]
  · rintro ⟨j, h⟩
    by_contra hi
    have hhi := (abs_le.mp (bound j)).2
    rw [ho i hi] at hhi
    linarith only [hhi, contrast_off (hp i).1 (hylo j), h]

end SnpOracleNoise
