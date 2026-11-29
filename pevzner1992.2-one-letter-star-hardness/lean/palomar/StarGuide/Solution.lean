import StarGuide.Main

namespace StarGuideChallenge

open StarGuide

theorem scoring_is_metric {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D) :
    IsMetricScoring (symbolDistance D G) := by
  exact StarGuide.scoring_is_metric G hD

theorem near_uniform {t r : ℕ} (G : Graph t r) (q : ℕ) (hq : 1 ≤ q)
    (x y u v : Symbol t r) (hxy : x ≠ y) (huv : u ≠ v) :
    (q : ℤ) * symbolDistance (2 * (q : ℤ) + 3) G x y ≤
      ((q : ℤ) + 1) * symbolDistance (2 * (q : ℤ) + 3) G u v := by
  exact StarGuide.near_uniform G q hq x y u v hxy huv

theorem pairScore_is_column_sum {t r : ℕ} (D : ℤ) (G : Graph t r)
    (a : Alignment t r) (x y : Node t r) :
    pairScore D G a x y = columnPairScore D G a x y := by
  exact StarGuide.pairScore_is_column_sum D G a x y

theorem canonical_is_minimum {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r) :
    canonicalScore D G p ≤ alignmentScore D G p a := by
  exact StarGuide.canonical_is_minimum G ht hr hD p a

theorem hub_score_identity {t r : ℕ} (D : ℤ) (G : Graph t r)
    (s : Equiv.Perm (Vertex t r)) :
    canonicalScore D G (hubGuide s) = baseline D t r + badCount G (hubGuide s) := by
  exact StarGuide.hub_score_identity D G s

theorem nonhub_score_gap {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (hp : p none ≠ none)
    (a : Alignment t r) :
    baseline D t r + 2 * leafCount t r * (leafCount t r - (r : ℤ)) ≤
      alignmentScore D G p a := by
  exact StarGuide.nonhub_score_gap G ht hr hD p hp a

theorem exact_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (z : ℤ) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r + z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ z := by
  exact StarGuide.exact_threshold G ht hr hD z

theorem factor_threshold {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    (∃ p : Guide t r, ∃ a : Alignment t r, alignmentScore D G p a ≤ baseline D t r) ↔
      HasCliqueFactor G := by
  exact StarGuide.factor_threshold G ht hr hD

theorem optimal_center {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (p : Guide t r) (a : Alignment t r)
    (hopt : Optimal D G p a) : p none = none := by
  exact StarGuide.optimal_center G ht hr hD p a hopt

theorem optimal_hub_iff {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) (s : Equiv.Perm (Vertex t r)) :
    Optimal D G (hubGuide s) (oneColumn t r) ↔
      ∀ u : Equiv.Perm (Vertex t r), badCount G (hubGuide s) ≤ badCount G (hubGuide u) := by
  exact StarGuide.optimal_hub_iff G ht hr hD s

theorem optimizer_exists {t r : ℕ} {D : ℤ} (G : Graph t r)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (hD : 2 ≤ D) :
    ∃ s : Equiv.Perm (Vertex t r), Optimal D G (hubGuide s) (oneColumn t r) := by
  exact StarGuide.optimizer_exists G ht hr hD

end StarGuideChallenge
