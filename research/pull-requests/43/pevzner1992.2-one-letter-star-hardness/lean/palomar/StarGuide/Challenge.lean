import StarGuide.Defs

/- Independent statements, using only canonical definitions and Mathlib. -/

namespace StarGuideChallenge

open StarGuide

theorem scoring_is_metric {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D) :
    IsMetricScoring (symbolDistance D G) := by
  sorry

theorem near_uniform {t r : ℕ} (G : Graph t r) (q : ℕ) (hq : 1 ≤ q)
    (x y u v : Symbol t r) (hxy : x ≠ y) (huv : u ≠ v) :
    (q : ℤ) * symbolDistance (2 * (q : ℤ) + 3) G x y ≤
      ((q : ℤ) + 1) * symbolDistance (2 * (q : ℤ) + 3) G u v := by
  sorry

theorem pairScore_is_column_sum {t r : ℕ} (D : ℤ) (G : Graph t r)
    (a : Alignment t r) (x y : Node t r) :
    pairScore D G a x y = columnPairScore D G a x y := by
  sorry

theorem canonical_is_minimum {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    canonicalScore D G p ≤ alignmentScore D G p a := by
  sorry

theorem hub_score_identity {t r : ℕ} (D : ℤ) (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    canonicalScore D G (hubGuide s) = baseline D t r + badCount G (hubGuide s) := by
  sorry

theorem nonhub_score_gap {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) ≤
      alignmentScore D G p a := by
  sorry

theorem exact_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (z : ℤ) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r + z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ z := by
  sorry

theorem factor_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r) ↔
      HasCliqueFactor G := by
  sorry

theorem optimal_center {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r)
    (hopt : Optimal D G p a) : p none = none := by
  sorry

theorem optimal_hub_iff {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (s : Equiv.Perm (Vertex t r)) :
    Optimal D G (hubGuide s) (oneColumn t r) ↔
      ∀ u : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ badCount G (hubGuide u) := by
  sorry

theorem optimizer_exists {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    ∃ s : Equiv.Perm (Vertex t r), Optimal D G (hubGuide s) (oneColumn t r) := by
  sorry

end StarGuideChallenge
