import NetworkLongBranch.Model

open NetworkLongBranch

namespace NetworkLongBranchChallenge

theorem explicit_displays (q : Split) :
    (realized (explicitSwitch 2 false) q ↔ q = .abCD) ∧
    (realized (explicitSwitch 3 false) q ↔ q = .abCD) ∧
    (realized (explicitSwitch 2 true) q ↔ q = .acBD) ∧
    (realized (explicitSwitch 3 true) q ↔ q = .adBC) := by
  sorry

theorem quartet_cost {k : ℕ} (χ : Fin 4 → Fin k) (q : Split) :
    IsLeast {c | ∃ a b : Fin k, c = internalCost q χ a b}
      (siteTreeCost q χ) := by
  sorry

theorem fixed_tree_optimum (p : Split → ℚ) (hn : ∀ q, 0 ≤ p q)
    (hgap : p .acBD < p .adBC) :
    ∀ D, Allowed D →
      (massCovered p D ≤ massCovered p (displaySet .adBC)) ∧
      (massCovered p D = massCovered p (displaySet .adBC) →
        D = displaySet .adBC) := by
  sorry

theorem binary_margins (p : (Fin 4 → Fin 2) → ℚ) :
    4 * (informativeMass p .adBC - informativeMass p .acBD) =
      correlation p 0 3 + correlation p 1 2 - correlation p 0 2 - correlation p 1 3 ∧
    4 * (informativeMass p .adBC - informativeMass p .abCD) =
      correlation p 0 3 + correlation p 1 2 - correlation p 0 1 - correlation p 2 3 := by
  sorry

theorem binary_fidelity_region (p : (Fin 4 → Fin 2) → ℚ) (a d beta : ℚ)
    (hAD : 0 ≤ correlation p 0 3) (hBC : beta ≤ correlation p 1 2)
    (hAC : correlation p 0 2 ≤ a) (hBD : correlation p 1 3 ≤ d)
    (hAB : correlation p 0 1 ≤ a) (hCD : correlation p 2 3 ≤ d) :
    (beta - a - d) / 4 ≤ informativeMass p .adBC - informativeMass p .abCD ∧
    (beta - a - d) / 4 ≤ informativeMass p .adBC - informativeMass p .acBD := by
  sorry

theorem equal_input_score_region (k : ℚ) (a d beta : ℚ) (p : Split → ℚ)
    (hk : 1 < k) (hregion : k * (1 - beta) < beta * (1 - a) * (1 - d))
    (hbad : beta * (1 - a) * (1 - d) * (k - 1) / (k * k) ≤ p .adBC)
    (hbase : p .abCD ≤ (1 - beta) * (k - 1) / k)
    (htrue : p .acBD ≤ (1 - beta) * (k - 1) / k) :
    p .abCD < p .adBC ∧ p .acBD < p .adBC := by
  sorry

theorem linked_count_identity {L k : ℕ} (characters : Fin L → Fin 4 → Fin k)
    (categories : Fin L → Option Split)
    (hc : ∀ i q, categories i = some q ↔ IsInformative (characters i) q) :
    (fixedBackboneBlockCost .acBD characters : ℚ) -
      (fixedBackboneBlockCost .adBC characters : ℚ) = countGap categories := by
  sorry

theorem linked_expectation_gap (L : ℕ) (p : Option Split → ℚ)
    (hL : 1 ≤ L) (hn : ∀ q, 0 ≤ p q) (hprob : ∑ q : Option Split, p q = 1)
    (hgap : p (some .acBD) < p (some .adBC)) :
    0 < (L : ℚ) * (p (some .adBC) - p (some .acBD)) *
      (p (some .acBD) + p (some .adBC)) ^ (L - 1) ∧
    (L : ℚ) * (p (some .adBC) - p (some .acBD)) *
      (p (some .acBD) + p (some .adBC)) ^ (L - 1) ≤ blockGap L p := by
  sorry

end NetworkLongBranchChallenge
