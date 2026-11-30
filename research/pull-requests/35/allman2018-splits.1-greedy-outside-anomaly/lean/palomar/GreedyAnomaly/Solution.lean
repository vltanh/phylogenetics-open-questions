import GreedyAnomaly.Main

namespace GreedyAnomalyChallenge
open GreedyAnomaly

theorem universe_counts : treeCodes.length = 105 ∧ splitMasks.length = 25 := by
  exact GreedyAnomaly.universe_counts

theorem msc_probability_law :
    (computedRows.map Prod.snd).sum = 1 ∧
    computedRows.all (fun row => 0 < row.2) = true := by
  exact GreedyAnomaly.msc_probability_law

theorem exact_comparison_data :
    mass computedRows matchingCode = 2217360672710225641 / 34332275390625000000 ∧
    mass computedRows greedyCode = 230018965748092281 / 3814697265625000000 ∧
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t ≤ mass computedRows greedyCode) ∧
    mass computedRows matchingCode - mass computedRows greedyCode =
      18398747622174389 / 4291534423828125000 ∧
    splitMass computedRows 12 - splitMass computedRows 7 =
      8824929383439570 / 1907348632812500000 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 →
        splitMass computedRows s ≤ splitMass computedRows 7) := by
  exact GreedyAnomaly.exact_comparison_data

theorem six_taxon_counterexample :
    (∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → mass computedRows t + 1 / 250 < mass computedRows matchingCode) ∧
    (splitMass computedRows 3 + 1 / 250 < splitMass computedRows 15 ∧
      splitMass computedRows 12 + 1 / 250 < splitMass computedRows 3 ∧
      (∀ i : Fin 25, let s := splitMasks[i.val]!
        s ≠ 15 → s ≠ 3 → s ≠ 12 →
          splitMass computedRows s + 1 / 250 < splitMass computedRows 12)) ∧
    compatible 15 3 = true ∧ compatible 15 12 = true ∧ compatible 3 12 = true ∧
    greedyCode ≠ matchingCode := by
  exact GreedyAnomaly.six_taxon_counterexample

theorem margin_survives {a b a' b' ε δ : ℝ}
    (gap : b + δ < a) (lower : a - ε ≤ a') (upper : b' ≤ b + ε)
    (radius : 2 * ε ≤ δ) : b' < a' := by
  exact GreedyAnomaly.margin_survives gap lower upper radius

theorem robust_mode (p : Nat → ℝ)
    (error : ∀ t, (mass computedRows t : ℝ) - 1 / 1000 ≤ p t ∧
      p t ≤ (mass computedRows t : ℝ) + 1 / 1000) :
    ∀ i : Fin 105, let t := treeCodes[i.val]!
      t ≠ matchingCode → p t < p matchingCode := by
  exact GreedyAnomaly.robust_mode p error

theorem robust_split_order (q : Nat → ℝ)
    (error : ∀ s, (splitMass computedRows s : ℝ) - 1 / 1000 ≤ q s ∧
      q s ≤ (splitMass computedRows s : ℝ) + 1 / 1000) :
    q 3 < q 15 ∧ q 12 < q 3 ∧
    (∀ i : Fin 25, let s := splitMasks[i.val]!
      s ≠ 15 → s ≠ 3 → s ≠ 12 → q s < q 12) := by
  exact GreedyAnomaly.robust_split_order q error

theorem contamination_bound {p r ε : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) :
    p - ε ≤ (1 - ε) * p + ε * r ∧
    (1 - ε) * p + ε * r ≤ p + ε := by
  exact GreedyAnomaly.contamination_bound hp hp1 hr hr1 hε

end GreedyAnomalyChallenge
