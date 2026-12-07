module

public import CollessCore.Defs

@[expose] public section

namespace CollessCoreChallenge
open CollessCore Filter Finset Set
open scoped Topology

theorem ray_limit (q p : ℕ)
    (positive : ∀ m : ℕ, 0 < count (2^m * (2^q+p)))
    (square : ∀ m : ℕ, count (2^m * (2^q+p)) ^ 2 ≤ 2 * count (2^(m+1) * (2^q+p)))
    (bounded : BddAbove (Set.range (rayTerm q p))) :
    Tendsto (rayTerm q p) atTop (𝓝 (entropy q p)) := by
  sorry

theorem positive_interior (q p seed : ℕ)
    (many : 2 < count (2^seed * (2^q+p)))
    (bounded : BddAbove (Set.range (rayTerm q p))) : 0 < entropy q p := by
  sorry

theorem representation (q p d : ℕ)
    (base : Tendsto (rayTerm q p) atTop (𝓝 (entropy q p)))
    (rescaled : Tendsto (rayTerm (q+d) (2^d*p)) atTop (𝓝 (entropy (q+d) (2^d*p)))) :
    entropy q p = entropy (q+d) (2^d*p) := by
  sorry

theorem entropy_reflection (q p : ℕ) (hp : p ≤ 2^q)
    (reflect : ∀ (h s : ℕ), s ≤ 2^h → count (2^h+s) = count (2^(h+1)-s)) :
    entropy q p = entropy q (2^q-p) := by
  sorry

theorem powerRow_step (m k : ℕ) :
    powerRow m k ^ 2 ≤ 2 * powerRow (m+1) k ∧
    powerRow (m+1) k ≤ (k+1) * powerRow m k ^ 2 := by
  sorry

theorem entropy_interval (m k : ℕ)
    (row : ∀ i : ℕ, count (2^i * (2^k+1)) = powerRow i k)
    (lim : Tendsto (rayTerm k 1) atTop (𝓝 (entropy k 1))) :
    (Real.log (powerRow m k : ℝ) - Real.log 2) / (2 : ℝ)^m ≤ (2 : ℝ)^k * entropy k 1 ∧
    (2 : ℝ)^k * entropy k 1 ≤ (Real.log (powerRow m k : ℝ) + Real.log (k+1 : ℕ)) / (2 : ℝ)^m := by
  sorry

theorem takagi_endpoint (k : ℕ) : takagiDyadic k 1 = (k : ℝ) / (2 : ℝ)^k := by
  sorry

theorem score_profile_ratio
    (asymptotic : Tendsto (fun k : ℕ => (2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => entropy k 1 / takagiDyadic k 1) atTop (𝓝 0) := by
  sorry

end CollessCoreChallenge
