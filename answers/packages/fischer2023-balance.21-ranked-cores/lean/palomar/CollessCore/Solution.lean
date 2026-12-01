module
public import CollessCore.Results
public section

namespace CollessCoreChallenge
open CollessCore

theorem positive_formula (h s : ℕ) (hs : 0 < s) (hc : s ≤ 2^h) :
    count (2^h+s) = ∑ j ∈ Finset.range s, h.choose j * coefficient s j :=
  CollessCore.positive_formula h s hs hc

theorem perfect_count (h : ℕ) : count (2^h) = 1 :=
  CollessCore.perfect_count h

theorem reflection (h s : ℕ) (hs : s ≤ 2^h) :
    count (2^h+s) = count (2^(h+1)-s) :=
  CollessCore.reflection h s hs

theorem ray_limit (q p : ℕ) (hp : p ≤ 2^q) :
    Filter.Tendsto (rayTerm q p) Filter.atTop (nhds (entropy q p)) :=
  CollessCore.ray_limit q p hp

theorem representation (q p r u : ℕ) (hp : p ≤ 2^q) (hu : u ≤ 2^r)
    (he : p * 2^r = u * 2^q) : entropy q p = entropy r u :=
  CollessCore.representation q p r u hp hu he

theorem entropy_reflection (q p : ℕ) (hp : p ≤ 2^q) :
    entropy q p = entropy q (2^q-p) :=
  CollessCore.entropy_reflection q p hp

theorem endpoints (q : ℕ) : entropy q 0 = 0 ∧ entropy q (2^q) = 0 :=
  CollessCore.endpoints q

theorem positive_interior (q p : ℕ) (hp : 0 < p) (hq : p < 2^q) :
    0 < entropy q p :=
  CollessCore.positive_interior q p hp hq

theorem perfect_core (m : ℕ) (t : Tree) (hs : t.leaves = 2^m)
    (ha : t.admissible) : Perfect m t :=
  CollessCore.perfect_core m t hs ha

theorem compressed_count (m k : ℕ) : count (2^(m+k)+2^m) = powerRow m k :=
  CollessCore.compressed_count m k

theorem entropy_interval (m k : ℕ) :
    (Real.log (powerRow m k : ℝ) - Real.log 2) / (2 : ℝ)^m ≤ (2 : ℝ)^k * entropy k 1 ∧
    (2 : ℝ)^k * entropy k 1 ≤ (Real.log (powerRow m k : ℝ) + Real.log (k+1 : ℕ)) / (2 : ℝ)^m :=
  CollessCore.entropy_interval m k

theorem endpoint_asymptotic :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ))
      Filter.atTop (nhds 1) :=
  CollessCore.endpoint_asymptotic

theorem takagi_endpoint (k : ℕ) : takagiDyadic k 1 = (k : ℝ) / (2 : ℝ)^k :=
  CollessCore.takagi_endpoint k

theorem score_profile_ratio :
    Filter.Tendsto (fun k : ℕ => entropy k 1 / takagiDyadic k 1) Filter.atTop (nhds 0) :=
  CollessCore.score_profile_ratio

end CollessCoreChallenge
