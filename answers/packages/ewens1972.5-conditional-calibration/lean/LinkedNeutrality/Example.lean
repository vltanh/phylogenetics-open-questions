module
public import LinkedNeutrality.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

theorem ewens_balance : ((1:ℝ)/4)/(1/3 + 1/4 + 1/3) = 3/11 := by
  norm_num

theorem balance_bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    endPair p q ≤ (3/7) * both p q := by
  unfold both endPair sidePair
  linear_combination 12/7 * mul_nonneg (mul_nonneg hp hq) (sq_nonneg (p-q))

theorem balance_sharp : endPair (1/2) (1/2) / both (1/2) (1/2) = 3/7 := by
  norm_num [both, endPair, sidePair]

theorem base_value : high 3 (1/8) (1/8) = 765219/2669047 := by
  norm_num [high,sampleTwo,both,grouped,endPair,sidePair,sameBits,offBits,margin,
    sum_range_succ,Nat.choose]

theorem mutation_value : high 3 (1/16) (1/8) = 1308843850275/4750480812791 := by
  norm_num [high,sampleTwo,both,grouped,endPair,sidePair,sameBits,offBits,margin,
    sum_range_succ,Nat.choose]

theorem crossing_value : high 3 (1/8) (1/2) = 180471/607483 := by
  norm_num [high,sampleTwo,both,grouped,endPair,sidePair,sameBits,offBits,margin,
    sum_range_succ,Nat.choose]

theorem size_value : high 2 (1/8) (1/8) = 1474546947/5510434391 := by
  norm_num [high,sampleTwo,both,grouped,endPair,sidePair,sameBits,offBits,margin,
    sum_range_succ,Nat.choose]

theorem dependence :
    high 2 (1/8) (1/8) < 3/11 ∧ 3/11 < high 3 (1/16) (1/8) ∧
    high 3 (1/16) (1/8) < high 3 (1/8) (1/8) ∧
    high 3 (1/8) (1/8) < high 3 (1/8) (1/2) := by
  rw [base_value, crossing_value, size_value, mutation_value]
  norm_num

theorem restricted_uniqueness (a b α : ℝ)
    (x : high 3 (1/16) (1/8) * a + (1 - high 3 (1/16) (1/8)) * b = α)
    (y : high 3 (1/8) (1/8) * a + (1 - high 3 (1/8) (1/8)) * b = α) :
    a = α ∧ b = α := by
  rw [mutation_value] at x
  rw [base_value] at y
  constructor <;> linarith

theorem best_balance (a b α t s : ℝ) (ht : 0 < t) (hb : 0 ≤ b) (hs : t ≤ s)
    (h : t*a + (1-t)*b ≤ α) :
    s*a + (1-s)*b ≤ s*(α/t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  linear_combination mul_le_mul_of_nonneg_left h (ht.le.trans hs) +
    mul_nonneg (sub_nonneg.mpr hs) hb

end LinkedNeutrality
