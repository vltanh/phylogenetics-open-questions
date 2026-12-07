module

public import IndelComponents.Defs

public section

namespace IndelComponents

open scoped BigOperators

variable {V : Type*}

theorem cut_identity (E : Finset (V × V)) (W : Weights V) (P Q : Block V) :
    cost E W (P ++ Q) = cost E W P + cost E W Q - discount E W P Q := by
  sorry

theorem edge_transition [DecidableEq V] (E : Finset (V × V)) (W : Weights V)
    (B : Set (Block V)) (P : Block V) (c : Column V) :
    corrected E W B (P ++ [c]) = cost E W P + transitionCharge E W B P c := by
  sorry

theorem frontier_dominance (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P P' : Block V) (hp : P ∈ A) (hp' : P' ∈ A)
    (key : ∀ j ∈ live E W A B, leftFlag j P = leftFlag j P')
    (hScore : corrected E W B P' ≤ corrected E W B P) :
    ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  sorry

theorem empty_frontier_separable (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P₀ : Block V) (hp₀ : P₀ ∈ A) (empty : live E W A B = ∅) :
    ∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q := by
  sorry

theorem separability (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (hA : A.Nonempty) (hB : B.Nonempty) :
    (∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q) ↔
      ∀ P ∈ A, ∀ P' ∈ A, ∀ Q ∈ B, ∀ Q' ∈ B,
        discount E W P Q + discount E W P' Q' =
          discount E W P Q' + discount E W P' Q := by
  sorry

theorem discount_bounds (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P Q : Block V) (hp : P ∈ A) (hq : Q ∈ B) :
    0 ≤ discount E W P Q ∧ discount E W P Q ≤ budget E W A B := by
  sorry

theorem ordinary_minimizer_budget (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P₀ Q₀ : Block V)
    (hp₀ : minimizes A (cost E W) P₀) (hq₀ : minimizes B (cost E W) Q₀)
    (P Q : Block V) (hp : P ∈ A) (hq : Q ∈ B) :
    cost E W P₀ + cost E W Q₀ - budget E W A B ≤ cost E W (P ++ Q) ∧
      cost E W (P₀ ++ Q₀) ≤ cost E W (P ++ Q) + budget E W A B := by
  sorry

theorem ordinary_additive_iff (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) :
    (∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = cost E W P + cost E W Q) ↔
      budget E W A B = 0 := by
  sorry

theorem frontier_size (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (pool : Finset (Block V)) (hPool : ∀ P ∈ pool, P ∈ A) :
    ∃ kept : Finset (Block V), kept ⊆ pool ∧ kept.card ≤ 2 ^ (live E W A B).card ∧
      ∀ P ∈ pool, ∃ P' ∈ kept,
        (∀ j ∈ live E W A B, leftFlag j P = leftFlag j P') ∧
        corrected E W B P' ≤ corrected E W B P ∧
        ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  sorry

theorem repeated_column_flags (j : Coord V) (P : Block V) (c : Column V) (n : ℕ) :
    leftFlag j (P ++ List.replicate (n + 1) c) = leftFlag j (P ++ [c]) := by
  sorry

theorem repeated_column_cost (E : Finset (V × V)) (W : Weights V) (P : Block V)
    (c : Column V) (Q : Block V) (n : ℕ) :
    cost E W (P ++ List.replicate (n + 1) c ++ Q) =
      cost E W (P ++ [c] ++ Q) +
        (n : ℝ) * ∑ j ∈ coordinates E, indicator (mismatch j c) * W.slope j := by
  sorry

end IndelComponents
