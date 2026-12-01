module
public import Prepyramid.Defs
public noncomputable section

namespace Prepyramid

theorem concreteFive : ordered five ∧ Planar five ∧ ¬ Upward five := by
  sorry

theorem exactUpwardThreshold {n : ℕ} (h : n ≤ 4) (f : Family n) (hf : ordered f) :
    Upward f := by
  sorry

theorem fiveClassification (f : Family 5) (hf : ordered f) :
    (¬ Upward f ↔ obstruction f) ∧ Planar f := by
  sorry

theorem concreteSix : ordered six ∧ biclique six 3 3 ∧ ¬ Planar six := by
  sorry

theorem ordinaryThreshold {n : ℕ} (h : n ≤ 5) (f : Family n) (hf : ordered f) :
    Planar f := by
  sorry

theorem allBicliques (p q n : ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q) (hn : 2*p+q-3 ≤ n) :
    ∃ f : Family n, ordered f ∧ biclique f p q := by
  sorry

theorem upperWidth (n : ℕ) (f : Family n) (hf : ordered f) : PathWidthLE f n := by
  sorry

theorem lowerWidth {n : ℕ} (h : 6 ≤ n) :
    ∃ f : Family n, ordered f ∧ ¬ TreeWidthLE f ((n+3)/3-1) := by
  sorry

end Prepyramid
