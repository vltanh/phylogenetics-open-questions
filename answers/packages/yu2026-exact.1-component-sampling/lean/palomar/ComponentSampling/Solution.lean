import ComponentSampling.Proofs

open scoped BigOperators
open ComponentSampling

namespace ComponentSamplingChallenge

/-- Given the contraction counts for sets of prescribed cherries, the
number avoiding them all is the inclusion–exclusion formula. -/
theorem forbidden_cherry_count {Tree Mark : Type*} [DecidableEq Mark]
    (trees : Finset Tree) (marks : Finset Mark) (b : ℕ) (hasCherry : Mark → Tree → Bool)
    (hCount : ∀ q ∈ marks.powerset,
      (trees.filter (fun t => ∀ m ∈ q, hasCherry m t = true)).card =
        treeCount (b - q.card)) :
    ((trees.filter (fun t => ∀ m ∈ marks, hasCherry m t = false)).card : ℤ) =
      cherryCount b marks.card := by
  exact ComponentSampling.forbidden_cherry_count trees marks b hasCherry hCount

/-- The sharp universal acceptance bound for a nonempty component class. -/
theorem two_thirds_acceptance (b f : ℕ) (hPairs : 2 * f ≤ b)
    (hFeasible : 0 < cherryCount b f) :
    2 * (treeCount b : ℤ) ≤ 3 * cherryCount b f := by
  exact ComponentSampling.two_thirds_acceptance b f hPairs hFeasible

/-- Cancel the size allocation, label subset, and tree-choice probabilities
for one fixed allocation and particular tree at one component. -/
theorem allocation_probability (k s : ℕ) (hSize : s ≤ k)
    (localCount suffixCount currentCount : ℝ)
    (hLocal : 0 < localCount) (hCurrent : 0 < currentCount) :
    (((k.choose s : ℝ) * localCount * suffixCount / currentCount) /
        (k.choose s : ℝ)) / localCount = suffixCount / currentCount := by
  have npos : 0 < (k.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hSize
  field_simp [ne_of_gt npos, ne_of_gt hLocal, ne_of_gt hCurrent]

/-- A template cap cancels on acceptance, and summing over the marked
versions of one network yields the same mass for every orbit. -/
theorem corrected_orbit_mass {Marked : Type*} (versions : Finset Marked)
    (cap : Marked → ℝ) (total : ℝ) (g a : ℕ)
    (hVolume : 0 < total) (hOrbit : versions.card * a = g)
    (hCap : ∀ x ∈ versions, 0 < cap x) :
    (∑ x ∈ versions, (cap x / total) * ((a : ℝ) / cap x)) = (g : ℝ) / total := by
  calc
    _ = ∑ _ ∈ versions, (a : ℝ) / total := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      field_simp [ne_of_gt hVolume, ne_of_gt (hCap x hx)]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, ← Nat.cast_mul, hOrbit]

end ComponentSamplingChallenge
