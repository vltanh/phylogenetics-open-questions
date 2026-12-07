module

public import CappedGap.Defs

@[expose] public section

set_option autoImplicit false

namespace CappedGap

open scoped BigOperators

theorem projected_runs_positive (cols : List Column) (r : ℕ)
    (hr : r ∈ gapRuns cols) : 0 < r := by
  sorry

theorem same_shift_runs (m : ℕ) : gapRuns (List.replicate m .letters) = [] := by
  sorry

theorem left_then_right_runs (m : ℕ) :
    gapRuns (.leftGap :: (List.replicate m .letters ++ [.rightGap])) = [1, 1] := by
  sorry

theorem right_then_left_runs (m : ℕ) :
    gapRuns (.rightGap :: (List.replicate m .letters ++ [.leftGap])) = [1, 1] := by
  sorry

theorem remove_double_gap {α β : Type} (cols : List (Option α × Option β)) :
    project ((none, none) :: cols) = project cols := by
  sorry

theorem pair_cost_dominates (h : ℕ → ℚ) (hm : ∀ r > 0, 2 ≤ h r)
    (mismatches : ℚ) (cols : List Column) :
    pairCost (fun _ => 2) mismatches cols ≤ pairCost h mismatches cols := by
  sorry

theorem unit_runs_preserve_cost (h : ℕ → ℚ) (hunit : h 1 = 2) (mismatches : ℚ)
    (cols : List Column) (hcols : ∀ r ∈ gapRuns cols, r = 1) :
    pairCost h mismatches cols = pairCost (fun _ => 2) mismatches cols := by
  sorry

theorem sp_cost_dominates (h : ℕ → ℚ) (hm : ∀ r > 0, 2 ≤ h r)
    (pairs : List (ℚ × List Column)) : spCost (fun _ => 2) pairs ≤ spCost h pairs := by
  sorry

theorem unit_benchmark_preserves_sp_cost (h : ℕ → ℚ) (hunit : h 1 = 2)
    (pairs : List (ℚ × List Column))
    (hpairs : ∀ pair ∈ pairs, ∀ r ∈ gapRuns pair.2, r = 1) :
    spCost h pairs = spCost (fun _ => 2) pairs := by
  sorry

theorem cross_class_identity {ι : Type} [Fintype ι] (k : ℚ) (size : ι → ℚ)
    (htotal : ∑ i, size i = 2 * k) :
    crossClasses k size = k ^ 2 + (∑ i, size i * (k - size i)) / 2 := by
  sorry

theorem cross_class_gap_lower {ι : Type} [Fintype ι] (k : ℚ) (size : ι → ℚ)
    (outside : Finset ι) (htotal : ∑ i, size i = 2 * k)
    (hsize : ∀ i, 0 ≤ size i) (hcap : ∀ i, size i ≤ k)
    (houtside : ∀ i ∈ outside, size i ≤ 2 * k / 3) :
    4 * k ^ 2 + 2 * k / 3 * (∑ i ∈ outside, size i) ≤ 4 * crossClasses k size := by
  sorry

theorem decoder_score_lower {k block remainder staticEdges uncut pairs score : ℚ}
    (hblock : 0 ≤ block) (hremainder : 0 ≤ remainder)
    (hwidth : 3 * block ≤ 2 * k / 3) (hcut : uncut ≤ staticEdges + 3 * remainder)
    (hgap : 4 * k ^ 2 + 2 * k / 3 * remainder ≤ 4 * pairs)
    (hscore : 4 * pairs + block * staticEdges ≤ score) :
    4 * k ^ 2 + block * uncut ≤ score := by
  sorry

theorem decoded_cut_approximation {k block optimum uncut score delta : ℚ}
    (hk : 0 ≤ k) (hb : 0 < block) (hwidth : k / 12 ≤ block)
    (hopt : optimum ≤ 2 * k) (hdelta : 0 ≤ delta)
    (hlower : 4 * k ^ 2 + block * uncut ≤ score)
    (hupper : score ≤ (1 + delta) * (4 * k ^ 2 + block * optimum)) :
    uncut - optimum ≤ 50 * delta * k := by
  sorry

theorem benchmark_approximation_transfer {baseScore newScore newOpt newBenchmark baseBenchmark factor : ℚ}
    (hfactor : 0 ≤ factor) (hdom : baseScore ≤ newScore)
    (happrox : newScore ≤ factor * newOpt) (hfeasible : newOpt ≤ newBenchmark)
    (hbenchmark : newBenchmark = baseBenchmark) : baseScore ≤ factor * baseBenchmark := by
  sorry

end CappedGap
