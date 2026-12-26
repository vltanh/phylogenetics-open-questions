module

public import NodalDiameter.Model

set_option autoImplicit false

public section

namespace NodalDiameter

theorem threshold_bound {n k : ℕ} (T : Tree (Fin n))
    (hT : T.Valid) (hk : 2 ≤ k) (hkn : k ≤ n / 2) :
    (T.suppressedSizes.filter (fun s => decide (k ≤ min s (n - s)))).length
      ≤ n - 2 * k + 1 := by
  sorry

theorem nodal_overlap_identity {n : ℕ} (T U : Tree (Fin n))
    (hT : T.Valid) (hU : U.Valid) :
    nodal T U + 2 * n * (n - 1) + 2 * overlap T U = splitSum T + splitSum U := by
  sorry

theorem split_sum_after_suppression {n : ℕ} (_hn : 3 ≤ n)
    (T : Tree (Fin n)) (hT : T.Valid) :
    splitSum T = terminalWiener T + T.rootProduct := by
  sorry

theorem terminal_wiener_threshold_sum {n : ℕ} (hn : 3 ≤ n)
    (T : Tree (Fin n)) (hT : T.Valid) :
    terminalWiener T ≤
      ∑ k ∈ Finset.range (n / 2),
        (if k = 0 then 2 * n - 3 else n - 2 * (k + 1) + 1) * (n - 2 * k - 1) := by
  sorry

theorem root_overlap_bound {n : ℕ} (_hn : 3 ≤ n)
    (T U : Tree (Fin n)) (hT : T.Valid) (hU : U.Valid) :
    rootExcess T ≤ overlap T U ∧
      (0 < rootExcess T → rootExcess T < overlap T U) := by
  sorry

theorem nodal_upper_bound {n : ℕ} (hn : 1 ≤ n) (T U : Tree (Fin n))
    (hT : T.Valid) (hU : U.Valid) : nodal T U ≤ diameterValue n := by
  sorry

end NodalDiameter
