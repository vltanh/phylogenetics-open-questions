module

public import SignedParsimony.Paths

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def ones (s : Finset Slot) (x : Slot → Bool) := ∑ i ∈ s, bitVal (x i)

lemma delta_eq (a b : Bool) :
    bitGap a b = (bitVal a : ℤ) + bitVal b - 2 * bitVal a * bitVal b := by
  cases a <;> cases b <;> decide

lemma delta_sum (s : Finset Slot) (x y : Slot → Bool) :
    (∑ i ∈ s, ∑ j ∈ s, bitGap (x i) (y j)) =
      s.card * ((ones s x : ℤ) + ones s y) - 2 * ones s x * ones s y := by
  simp_rw [delta_eq,sum_sub_distrib,sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  unfold ones
  push_cast
  ring

lemma square_sum (s : Finset Slot) (x y : Slot → Bool) :
    (∑ i ∈ s, ∑ j ∈ s, signedLocal (x i) (y i) (x j) (y j)) =
      8 * (s.card : ℤ) ^ 2 + 2 * ((ones s x : ℤ) - ones s y) ^ 2 := by
  simp_rw [signedLocal,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [delta_sum,delta_sum,delta_sum]
  simp only [sum_const,nsmul_eq_mul]
  ring

def Row.imbalance (r : Row) (z : Coloring) : ℤ :=
  (ones r.slots (bit ∘ r.left z) : ℤ) - ones r.slots (bit ∘ r.right z)

lemma row_bound (r : Row) (z : Coloring) :
    (r.base : ℤ) + 2 * r.imbalance z ^ 2 ≤ (r.cost z : ℤ) := by
  unfold Row.base Row.imbalance Row.cost
  push_cast
  rw [← square_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => local_bound _ _ _ _ _ _

lemma row_floor (r : Row) (z : Coloring) : r.base ≤ r.cost z := by
  have h := row_bound r z
  have := sq_nonneg (r.imbalance z)
  omega

end SignedParsimony
