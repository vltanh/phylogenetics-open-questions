import FastBioNJ.Defs

open scoped BigOperators

namespace FastBioNJ

/-- Lemma 1, all Q scores have the same shift. -/
theorem terminal_shift {α : Type} [DecidableEq α] (A : Finset α)
    (d : α → α → ℝ) (s : α → ℝ) (i j : α)
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    qScore A (shifted d s) i j = qScore A d i j - 2 * ∑ k ∈ A, s k := by
  sorry

/-- Lemma 1, a convex distance reduction preserves the pointwise bound. -/
theorem convex_error {ei ej w ε : ℝ}
    (hi : |ei| ≤ ε) (hj : |ej| ≤ ε) (hl : 0 ≤ w) (hu : w ≤ 1) :
    |convexError ei ej w| ≤ ε := by
  sorry

/-- Lemma 2, the visibility comparison from additive quartet contrasts. -/
theorem cherry_visible {α : Type} [DecidableEq α] (A : Finset α)
    (D e : α → α → ℝ) (s : α → ℝ) (i j k : α) (μ ε : ℝ)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hcard : 4 ≤ A.card)
    (hD : ∀ a b, D a b = D b a) (he : ∀ a b, e a b = e b a)
    (hdiag : ∀ a ∈ A, D a a + e a a = 0)
    (herr : ∀ a ∈ A, ∀ b ∈ A, |e a b| ≤ ε)
    (hclose : 2 * ε < μ)
    (hcontrast : ∀ l ∈ (((A.erase i).erase j).erase k),
      2 * μ ≤ D i k - D i j - D k l + D j l) :
    let d := shifted (fun a b => D a b + e a b) s
    qScore A d i j < qScore A d i k := by
  sorry

/-- The theorem's visible-set induction for surviving and newly formed cherries. -/
theorem cherries_retained {α : Type} [DecidableEq α]
    (old current C : Finset (α × α)) (a b : α) (newPair : α × α)
    (hold : old ⊆ C)
    (hnew : ∀ p ∈ current, p = newPair ∨
      (p ∈ old ∧ p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ b)) :
    current ⊆ visibleUpdate C a b newPair := by
  sorry

/-- The theorem's per-iteration full versus restricted comparison. -/
theorem same_choice {α : Type} [LinearOrder α] (all C : Finset (α × α))
    (q : α × α → ℝ) (p : α × α)
    (hsubset : C ⊆ all) (hcontains : p ∈ C)
    (hchosen : chooses all q p) :
    ∀ x, chooses C q x ↔ x = p := by
  sorry

/-- The theorem, surviving distance or variance row total. -/
theorem row_update {α : Type} [DecidableEq α] (A : Finset α)
    (d next : α → α → ℝ) (a b u k : α)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hu : u ∉ A)
    (hnext : ∀ j ∈ (A.erase a).erase b, next k j = d k j) :
    rowSum (insert u ((A.erase a).erase b)) next k =
      rowSum A d k - d k a - d k b + next k u := by
  sorry

/-- End of Section 2, effective variance limb after removal of a true cherry. -/
theorem variance_shift (common wi wj eij ei ej w : ℝ) :
    reducedVariance (common + wi + ei) (common + wj + ej) (wi + wj + eij) w =
      common + (w ^ 2 * wi + (1 - w) ^ 2 * wj - w * (1 - w) * eij) +
      convexError ei ej w := by
  sorry

/-- Proposition 1, a column-dependent convex weight pays an extra error term. -/
theorem varying_weight_error {ei ej left right w mean Δ ε : ℝ}
    (hl : 0 ≤ w) (hu : w ≤ 1) (hi : |ei| ≤ ε) (hj : |ej| ≤ ε)
    (hdifference : |left - right| ≤ 2 * ε) (hspread : |w - mean| ≤ Δ / 2) :
    |convexError ei ej w + (w - mean) * (left - right)| ≤ (1 + Δ) * ε := by
  sorry

/-- Lemma 1, a true cherry induces a common shift at the contracted leaf. -/
theorem distance_contraction {common wi wj ai aj ei ej w ε : ℝ}
    (hi : |ei| ≤ ε) (hj : |ej| ≤ ε) (hl : 0 ≤ w) (hu : w ≤ 1) :
    |reducedEntry (common + wi + ei) (common + wj + ej) ai aj w -
      (common + w * (wi - ai) + (1 - w) * (wj - aj))| ≤ ε := by
  sorry

/-- A variance entry involving a new leaf is positive inside the radius. -/
theorem variance_positive {common wi wj eij ei ej w μ ε : ℝ}
    (hc : μ ≤ common) (hli : 0 ≤ wi) (hlj : 0 ≤ wj)
    (hij : |eij| ≤ ε) (hi : |ei| ≤ ε) (hj : |ej| ≤ ε)
    (hl : 0 ≤ w) (hu : w ≤ 1) (hclose : 2 * ε < μ) :
    0 < reducedVariance (common + wi + ei) (common + wj + ej) (wi + wj + eij) w := by
  sorry

end FastBioNJ
