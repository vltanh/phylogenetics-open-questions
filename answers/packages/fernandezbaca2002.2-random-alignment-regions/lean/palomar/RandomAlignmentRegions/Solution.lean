import RandomAlignmentRegions.Core

open Filter

namespace RandomAlignmentRegions

theorem negative_summary {n q : Nat} (s t : Word n q) :
    exposed (-1) ((summaries s t).image asReal) =
      insert (asReal (longest s t, n - longest s t))
        (exposed 0 ((summaries s t).image asReal)) := by
  sorry

theorem deterministic_bound {n q : Nat} (s t : Word n q) :
    regions s t ≤ 2 + longest s t ∧
      (regions s t - 2) ^ 3 ≤ 32 * n * longest s t := by
  sorry

theorem tail_bound (n q r : Nat) (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) :
    let k := tailThreshold n r
    if k ≤ n then
      regionTail n q (r + 2) ≤ min 1 ((Nat.choose n k : ℝ) ^ 2 / (q : ℝ) ^ k)
    else regionTail n q (r + 2) = 0 := by
  sorry

theorem expected_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n q : Nat, 0 < n → 0 < q →
      expectedRegions n q ≤
        C * (1 + min ((n : ℝ) / Real.sqrt q)
          (Real.rpow ((n : ℝ) ^ 2 / Real.sqrt q) (1 / 3))) := by
  sorry

theorem positive_chain_regions {n q : Nat} (hn : 0 < n) (s t : Word n q) :
    positiveRegions s t = pointRegions (matchPoints s t) := by
  sorry

theorem extra_negative_region {n q : Nat} (hn : 0 < n) (s t : Word n q)
    (c : List Point) (hc : c ∈ chains (matchPoints s t)) (hl : c.length = longest s t)
    (room : gapCost c < 1 - (longest s t : ℝ) / n) :
    regions s t = pointRegions (matchPoints s t) + 1 := by
  sorry

theorem sparse_limit (q : Nat → Nat) (positive : ∀ n, 0 < q n)
    (intensity : ℝ) (hi : 0 < intensity)
    (scaling : Tendsto (fun n : Nat => (n : ℝ) ^ 2 / (q n : ℝ)) atTop (nhds intensity)) :
    (∀ r, Tendsto (fun n => regionMass n (q n) r) atTop (nhds (poissonMass intensity r))) ∧
      Tendsto (fun n => expectedRegions n (q n)) atTop (nhds (poissonMean intensity)) := by
  sorry

theorem nondegenerate_limit (intensity : ℝ) (hi : 0 < intensity) :
    Real.exp (-intensity) ≤ poissonMass intensity 2 ∧
      intensity * Real.exp (-intensity) ≤ poissonMass intensity 3 := by
  sorry

theorem two_points :
    conditionalMass 2 4 = 1 / 3 ∧ conditionalMass 2 3 = 2 / 3 := by
  sorry

theorem sparse_mean_expansion :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ intensity : ℝ, 0 < intensity → intensity < ε →
      |poissonMean intensity - (2 + intensity - intensity ^ 2 / 3)| ≤ C * intensity ^ 3 := by
  sorry

theorem very_sparse_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ n q : Nat, 2 ≤ n → 0 < q →
      |expectedRegions n q - (2 + ((n : ℝ) * ((n : ℝ) - 1) - 2) / q)| ≤
        C * (n : ℝ) ^ 4 / (q : ℝ) ^ 2 := by
  sorry

end RandomAlignmentRegions
