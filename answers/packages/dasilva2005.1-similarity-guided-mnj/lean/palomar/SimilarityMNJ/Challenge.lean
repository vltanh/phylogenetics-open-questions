module

public import SimilarityMNJ.Defs

public section

namespace SimilarityMNJ

open scoped BigOperators

theorem history_invariants {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) :
    (∀ a ∈ s.roots, ∀ b ∈ s.roots, a ≠ b →
        s.dist a b = cross d a b - offset d a - offset d b) ∧
      s.settled = ∑ a ∈ s.roots, settledNode d a :=
  (reachable_invariants d s hd h).2

private theorem reduced_symm {n : ℕ} {s : State n} (sym : ∀ x y, s.dist x y = s.dist y x)
    (a b x y : Node n) : (reduced s a b).dist x y = (reduced s a b).dist y x := by
  sorry

theorem joined_score {n : ℕ} (d : Matrix n) (s : State n) (a b : Node n)
    (hd : Coherent d) (h : Refines (initial d) s) (hp : pairAvailable s a b) :
    score (reduced s a b) =
      s.settled + (total s + qScore s a b / 2) / (s.roots.card - 2 : ℚ) := by
  sorry

theorem reference_lower {n : ℕ} (anchor : Taxon n) (p r t : Family n)
    (valid : validSplitSet anchor t) (subset : p ⊆ t) (equalSize : r.card = t.card) :
    2 * bad p r ≤ rf t r := by
  sorry

theorem reference_eq_of_retained {n : ℕ} (anchor : Taxon n) (p r t : Family n)
    (valid : validSplitSet anchor t) (subset : p ⊆ t) (equalSize : r.card = t.card)
    (retained : ∀ b ∈ r, (∀ a ∈ p, compatible a b) → b ∈ t) :
    rf t r = 2 * bad p r := by
  sorry

theorem completion_score_lower {n : ℕ} (s : State n) (minimum : Node n → ℚ)
    (coeff : Node n → Node n → ℚ)
    (hm : completionLower s minimum)
    (positive : ∀ a ∈ s.roots, ∀ b ∈ s.roots.erase a, 0 ≤ coeff a b)
    (normalized : ∀ a ∈ s.roots, (∑ b ∈ s.roots.erase a, coeff a b) = 1) :
    s.settled + (∑ a ∈ s.roots, minimum a) / 2 ≤
      s.settled + (∑ a ∈ s.roots, ∑ b ∈ s.roots.erase a, coeff a b * s.dist a b) / 2 := by
  sorry

theorem farthest_first_half {n : ℕ} (d : Family n → Family n → ℚ)
    (pool option : Finset (Family n)) (k : ℕ) (selected : ℕ → Finset (Family n))
    (r : ℚ) (_hk : 2 ≤ k) (hsub : option ⊆ pool) (hsize : option.card = k)
    (hsym : ∀ a b, d a b = d b a) (hzero : ∀ a, d a a = 0)
    (hnonneg : ∀ a b, 0 ≤ d a b)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hff : farthestFirst d pool k selected) (hsep : separation d option r) :
    separation d (selected k) (r / 2) := by
  sorry

end SimilarityMNJ
