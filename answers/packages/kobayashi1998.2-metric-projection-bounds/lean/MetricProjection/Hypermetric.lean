module

public import MetricProjection.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Hypermetric constraints for unit-score alignments

Every column partitions its rows by their letter or gap. Consequently the
induced pair costs obey all integer hypermetric inequalities, a family that
contains the triangle inequalities. The proof uses the actual alignment
columns; it makes no assumption that an arbitrary metric is hypermetric.
-/

@[expose] public section

namespace MetricProjection

open scoped BigOperators

/-- The total integer weight in one symbol class of a column. -/
def fiberMass {I β : Type} [Fintype I] [DecidableEq β]
    (b : I → ℤ) (c : I → β) (a : β) : ℤ :=
  ∑ i, if c i = a then b i else 0

theorem sum_fiberMass {I β : Type} [Fintype I] [Fintype β] [DecidableEq β]
    (b : I → ℤ) (c : I → β) :
    ∑ a, fiberMass b c a = ∑ i, b i := by
  simp only [fiberMass]
  rw [Finset.sum_comm]
  simp

theorem sum_mul_fiberMass {I β : Type} [Fintype I] [Fintype β] [DecidableEq β]
    (b : I → ℤ) (c : I → β) :
    ∑ i, b i * fiberMass b c (c i) = ∑ a, (fiberMass b c a) ^ 2 := by
  symm
  calc
    _ = ∑ a, (∑ i, if c i = a then b i else 0) * fiberMass b c a := by
      simp only [pow_two, fiberMass]
    _ = ∑ i, ∑ a, (if c i = a then b i else 0) * fiberMass b c a := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by simp [ite_mul]

theorem int_le_square (z : ℤ) : z ≤ z ^ 2 := by
  by_cases hz : z ≤ 0
  · nlinarith [sq_nonneg z]
  · have hz1 : 1 ≤ z := by omega
    have hz0 : 0 ≤ z := by omega
    have hprod : 0 ≤ z * (z - 1) := mul_nonneg hz0 (by omega)
    nlinarith

/-- The integer energy identity behind the hypermetric inequality. -/
theorem column_energy_identity {I β : Type} [Fintype I] [Fintype β]
    [DecidableEq β] (b : I → ℤ) (c : I → β) :
    (∑ i, ∑ j, b i * b j * (if c i = c j then 0 else 1)) =
      (∑ i, b i) ^ 2 - ∑ a, (fiberMass b c a) ^ 2 := by
  have hrow (i : I) :
      (∑ j, b i * b j * (if c i = c j then 0 else 1)) =
        b i * ((∑ j, b j) - fiberMass b c (c i)) := by
    calc
      _ = ∑ j, b i * (b j - if c j = c i then b j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : c i = c j
        · simp [hij]
        · simp [hij, Ne.symm hij]
      _ = _ := by simp only [Finset.mul_sum, fiberMass, Finset.sum_sub_distrib, mul_sub]
  simp_rw [hrow, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_fiberMass]
  rw [pow_two]

theorem integer_column_hypermetric {I β : Type} [Fintype I] [Fintype β]
    [DecidableEq β] (b : I → ℤ) (hb : ∑ i, b i = 1) (c : I → β) :
    (∑ i, ∑ j, b i * b j * (if c i = c j then 0 else 1)) ≤ 0 := by
  rw [column_energy_identity, hb]
  have hs : (∑ a, fiberMass b c a) ≤ ∑ a, (fiberMass b c a) ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    exact int_le_square _
  rw [sum_fiberMass, hb] at hs
  norm_num
  linarith

/-- A unit-score column satisfies every integer hypermetric inequality.
The double sum counts each unordered pair twice; this does not affect its sign. -/
theorem unit_column_hypermetric {I α : Type} [Fintype I] [Fintype α]
    [DecidableEq α] (b : I → ℤ) (hb : ∑ i, b i = 1) (c : I → Option α) :
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * unitScore (c i) (c j)) ≤ 0 := by
  have h := integer_column_hypermetric b hb c
  unfold unitScore
  exact_mod_cast h

/-- All unit-score alignment pair vectors obey the full hypermetric family,
for any number of sequences, any finite alphabet, and any sequence lengths. -/
theorem unit_pairCost_hypermetric {I α : Type} [Fintype I] [Fintype α]
    [DecidableEq α] (b : I → ℤ) (hb : ∑ i, b i = 1) (A : Alignment I α) :
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * pairCost unitScore A i j) ≤ 0 := by
  induction A with
  | nil => simp [pairCost]
  | cons c A ih =>
    have hc := unit_column_hypermetric b hb c
    simpa only [pairCost, List.map_cons, List.sum_cons, mul_add,
      Finset.sum_add_distrib] using add_nonpos hc ih

end MetricProjection
