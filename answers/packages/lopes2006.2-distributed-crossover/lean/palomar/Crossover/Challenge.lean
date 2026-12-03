import Crossover.Defs

open scoped BigOperators

namespace CrossoverChallenge

open Crossover

noncomputable section

/-- Section 1, the same input words are preserved by every child. -/
theorem child_preserves_rows {k n : ℕ} {α : Type} {blocks : Blocks k n α}
    (h : validBlocks blocks) (x y : Fin k → Bool) (i : Fin n) :
    rowWord (child blocks x) i = rowWord (child blocks y) i := by
  sorry

/-- Section 2, empty projected blocks are independent of parental choices. -/
theorem visibility_choice_independent {k n : ℕ} {α : Type} {blocks : Blocks k n α}
    (h : validBlocks blocks) (t : Fin k) (i j : Fin n) :
    (projection (blocks t false) i j).isEmpty =
      (projection (blocks t true) i j).isEmpty := by
  sorry

/-- Lemma 1, the score of a pair's blocks factors on consecutive visible blocks. -/
theorem score_factorization {α : Type} (sub : α → α → ℝ) (g e : ℝ)
    (blocks : List (List (PairEvent α))) :
    affine sub g e blocks.flatten = decomposedScore sub g e blocks := by
  sorry

/-- Lemma 1, summing the exact score from each pair's chosen blocks. -/
theorem full_score_factorization {k n : ℕ} {α : Type} (sub : α → α → ℝ) (g e : ℝ)
    (blocks : Blocks k n α) (bits : Fin k → Bool) :
    sumOfPairs sub g e (child blocks bits) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then
        decomposedScore sub g e (List.ofFn fun t => projection (blocks t (bits t)) i j)
      else 0 := by
  sorry

/-- Theorem 2, prefixes with the same frontier have equal continuation scores. -/
theorem frontier_continuation {k : ℕ} (model : Model k) (t : ℕ)
    (x y : Fin k → Bool)
    (hsuffix : ∀ i, t ≤ i.val → x i = y i)
    (hfront : ∀ i ∈ frontier (fun i j => i < j ∧ ∃ a b, model.2 i j a b ≠ 0) t,
      x i = y i) :
    charged model x k - charged model x t =
      charged model y k - charged model y t := by
  sorry

/-- Theorem 2, bound the frontier by the zero-advance rows. -/
theorem frontier_width {k n : ℕ} (advances : Fin k → Fin n → Bool)
    {edge : Fin k → Fin k → Prop} (h : genuineFromPairs advances edge) (t : Fin k) :
    (frontier edge (t.val+1)).card ≤ Nat.choose n 2 ∧
      (frontier edge (t.val+1)).card ≤ 1 + Nat.choose (inactive advances t).card 2 := by
  sorry

/-- Theorem 3, matrix composition can be scheduled on a balanced tree. -/
theorem compose_assoc (u v w : Matrix) :
    compose (compose u v) w = compose u (compose v w) := by
  sorry

/-- Theorem 3, a full matrix product identifies an attained chain optimum. -/
theorem chain_product_optimal {k : ℕ} (model : Model k) (matrix : Matrix)
    (hchain : ∀ i j, i.val + 1 < j.val → ∀ a b, model.2 i j a b = 0)
    (hprod : productOf model = some matrix) :
    let score := max (matrix false false) (matrix false true)
    (∀ bits, charged model bits k ≤ score) ∧
      (∃ bits, charged model bits k = score) := by
  sorry

end

end CrossoverChallenge
