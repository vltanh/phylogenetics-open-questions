module
public import CollessCore.Defs
public section

namespace CollessCore

/-- A fixed positive offset gives a binomial polynomial with nonnegative core counts. -/
theorem positive_formula (h s : ℕ) (hs : 0 < s) (hc : s ≤ 2^h) :
    count (2^h+s) = ∑ j ∈ Finset.range s, h.choose j * coefficient s j := by
  sorry

theorem perfect_count (h : ℕ) : count (2^h) = 1 := by
  sorry

theorem reflection (h s : ℕ) (hs : s ≤ 2^h) :
    count (2^h+s) = count (2^(h+1)-s) := by
  sorry

theorem ray_limit (q p : ℕ) (hp : p ≤ 2^q) :
    Filter.Tendsto (rayTerm q p) Filter.atTop (nhds (entropy q p)) := by
  sorry

theorem representation (q p r u : ℕ) (hp : p ≤ 2^q) (hu : u ≤ 2^r)
    (he : p * 2^r = u * 2^q) : entropy q p = entropy r u := by
  sorry

theorem entropy_reflection (q p : ℕ) (hp : p ≤ 2^q) :
    entropy q p = entropy q (2^q-p) := by
  sorry

theorem endpoints (q : ℕ) : entropy q 0 = 0 ∧ entropy q (2^q) = 0 := by
  sorry

theorem positive_interior (q p : ℕ) (hp : 0 < p) (hq : p < 2^q) :
    0 < entropy q p := by
  sorry

theorem perfect_core (m : ℕ) (t : Tree) (hs : t.leaves = 2^m)
    (ha : t.admissible) : Perfect m t := by
  sorry

theorem compressed_count (m k : ℕ) : count (2^(m+k)+2^m) = powerRow m k := by
  sorry

theorem entropy_interval (m k : ℕ) :
    (Real.log (powerRow m k : ℝ) - Real.log 2) / (2 : ℝ)^m ≤ (2 : ℝ)^k * entropy k 1 ∧
    (2 : ℝ)^k * entropy k 1 ≤ (Real.log (powerRow m k : ℝ) + Real.log (k+1 : ℕ)) / (2 : ℝ)^m := by
  sorry

theorem endpoint_asymptotic :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

theorem takagi_endpoint (k : ℕ) : takagiDyadic k 1 = (k : ℝ) / (2 : ℝ)^k := by
  sorry

theorem score_profile_ratio :
    Filter.Tendsto (fun k : ℕ => entropy k 1 / takagiDyadic k 1) Filter.atTop (nhds 0) := by
  sorry

end CollessCore
