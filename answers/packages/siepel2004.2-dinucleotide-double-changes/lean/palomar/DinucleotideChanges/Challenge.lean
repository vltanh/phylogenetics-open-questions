module

public import DinucleotideChanges.Defs

set_option autoImplicit false

public section

open scoped BigOperators Matrix.Norms.Operator
open NormedSpace

namespace DinucleotideChanges

theorem coefficient_counts :
    (unorderedPairs 1).card = 48 ∧ (unorderedPairs 2).card = 72 ∧
    (strandUnorderedPairs 1).card = 24 ∧ (strandUnorderedPairs 2).card = 42 ∧
    (strandDirectedPairs 1).card = 48 ∧ (strandDirectedPairs 2).card = 78 := by
  sorry

theorem extended_reversible (a : Dinuc → Dinuc → ℝ) (pi : Dinuc → ℝ)
    (hnonneg : ∀ i j, 0 ≤ a i j) (hpi : ∀ i, 0 < pi i)
    (hsymm : ∀ i j, a i j = a j i) :
    IsGenerator (reversibleGenerator a pi) ∧
      ∀ i j, pi i * reversibleGenerator a pi i j = pi j * reversibleGenerator a pi j i := by
  sorry

theorem reversible_strand_invariance (a : Dinuc → Dinuc → ℝ) (pi : Dinuc → ℝ)
    (hstrand : ∀ i j, a (rc i) (rc j) = a i j) (hpi : ∀ i, pi (rc i) = pi i) :
    strandInvariant (reversibleGenerator a pi) := by
  sorry

theorem pair_ratio_cancellation {S : Type} [Fintype S] [DecidableEq S]
    (B D A E : Matrix S S ℝ)
    (hB : IsUnit B.det) (hD : IsUnit D.det) (hA : IsUnit A.det) :
    (rawPair B D A)⁻¹ * rawPair B D E = A⁻¹ * E := by
  sorry

theorem incommensurate_lag_identification {S : Type} [Fintype S] [DecidableEq S]
    (A B : Matrix S S ℝ) (s t : ℝ) (_ht : t ≠ 0) (h : Irrational (s / t))
    (hsame : expMat (s • A) = expMat (s • B))
    (htsame : expMat (t • A) = expMat (t • B)) :
    A = B := by
  sorry

theorem recover_strand_block {X : Type} [Fintype X]
    (bar : X → X) (hbar : Function.Involutive bar)
    (F C : X → X → ℝ)
    (hstrand : ∀ x y, F x y = F (bar y) (bar x))
    (hconditional : ∀ x y, F x y = (∑ z, F x z) * C x y) :
    ∀ x y, F x y = (∑ z, F z (bar x)) * C x y := by
  sorry

theorem exp_period_of_cube {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (x : A) (h : x ^ 3 = -x) :
    exp ((2 * Real.pi) • x) = 1 := by
  sorry

theorem commensurate_double_alias (t₀ : ℝ) (ht : 0 < t₀) :
    IsGenerator (cyclicGenerator t₀ nextCycle) ∧
    IsGenerator (cyclicGenerator t₀ previousCycle) ∧
    strandInvariant (cyclicGenerator t₀ nextCycle) ∧
    strandInvariant (cyclicGenerator t₀ previousCycle) ∧
    (∀ n : ℕ, expMat (((n : ℝ) * t₀) • cyclicGenerator t₀ nextCycle) =
      expMat (((n : ℝ) * t₀) • cyclicGenerator t₀ previousCycle)) ∧
    hamming ac tt = 2 ∧ 0 < cyclicGenerator t₀ nextCycle ac tt ∧
    cyclicGenerator t₀ previousCycle ac tt = 0 := by
  sorry

end DinucleotideChanges
