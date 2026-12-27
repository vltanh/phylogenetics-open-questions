module

public import SuccessorPartitions.Defs

@[expose] public section

set_option autoImplicit false

namespace SuccessorPartitions

open scoped BigOperators

theorem inversion (n K : ℕ) (weights : Partition n → ℝ) (pi : Partition n) :
    inverted n (configuration n K weights) pi =
      (K : ℝ) ^ (-(pi.parts.card : ℤ)) * weights pi := by
  sorry

theorem path_composition (K : Nat) (positive : 0 < K) (u v : ℝ) (a c : Fin K) :
    (∑ b : Fin K, transition K u a b * transition K v b c) =
      transition K (u * v) a c := by
  sorry

theorem quartet_positive_mixture (K : Nat)
    (slots : Finset Nat) (w ua ub uc ud ui : Nat → ℝ)
    (sameTopology : Fin 3) (contrast : Nat → Fin 3 → ℝ)
    (law : ∀ s ∈ slots, ∀ q, contrast s q =
      if q = sameTopology then quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s) else 0)
    (meanPositive : 0 < ∑ s ∈ slots,
      w s * quartetExpression K (ua s) (ub s) (uc s) (ud s) (ui s)) (q : Fin 3) :
    (0 < ∑ s ∈ slots, w s * contrast s q) ↔ q = sameTopology := by
  sorry

theorem subtree_recurrence {n : ℕ} (parent child : Rooted n) (u : ℝ)
    (states : Finset (RootState n)) (allStates : ∀ state, state ∈ states)
    (target : RootState n) :
    rootStateMass (.attach parent child u) target =
      ∑ a ∈ states, ∑ b ∈ states,
        rootStateMass parent a * rootStateMass child b *
          ((if join true a b = target then u else 0) +
            (if join false a b = target then 1 - u else 0)) := by
  sorry

theorem quartet_contrast (K : ℕ) (shape : Fin 3) (u : Fin 5 → ℝ) :
    quartetConfiguration K shape u 0 - quartetConfiguration K shape u 1 -
      quartetConfiguration K shape u 2 + quartetConfiguration K shape u 3 =
    if shape = 0 then quartetExpression K (u 0) (u 1) (u 2) (u 3) (u 4) else 0 := by
  sorry

theorem six_leaf_count : Nat.bell 6 - Nat.fib (2 * 6 - 1) = 114 := by
  sorry

theorem forest_invariant_basis {n m K : ℕ} (hK : 0 < K)
    (project : Finset (Fin m) → Partition n) (linear : (Partition n → ℝ) →ₗ[ℝ] ℝ) :
    (∀ u : Fin m → ℝ, (∀ e, 0 < u e ∧ u e < 1) →
      linear (configuration n K (forestWeights project u)) = 0) ↔
    ∃! coeff : Partition n → ℝ, (∀ mask, coeff (project mask) = 0) ∧
      ∀ p, linear p = ∑ pi, coeff pi * inverted n p pi := by
  sorry

end SuccessorPartitions
