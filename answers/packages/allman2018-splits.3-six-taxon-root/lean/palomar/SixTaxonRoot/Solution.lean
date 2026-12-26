module

public import SixTaxonRoot.Main

@[expose] public section

namespace SixTaxonRootChallenge

open SixTaxonRoot

theorem score_gap_left (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreA (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * x + y) -
        2 * x * y * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  exact SixTaxonRoot.score_gap_left x y z w

theorem score_gap_right (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreB (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * y + x) -
        2 * y * x * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  exact SixTaxonRoot.score_gap_right x y z w

theorem root_score_unique (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) :
    scoreA (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) ∧
    scoreB (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) := by
  exact SixTaxonRoot.root_score_unique x y z w hx hx1 hy hy1 hz hw hw1

theorem rooted_data_unique (root i : Fin 3) (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) (hne : i ≠ root) :
    dataScore (rootedData root x y z w) i <
      dataScore (rootedData root x y z w) root := by
  exact SixTaxonRoot.rooted_data_unique root i x y z w hx hx1 hy hy1 hz hw hw1 hne

theorem root_identifiable (root root' : Fin 3) (x y z w x' y' z' w' : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1)
    (hx' : 0 < x') (hx1' : x' ≤ 1) (hy' : 0 < y') (hy1' : y' ≤ 1)
    (hz' : 0 < z') (hw' : 0 < w') (hw1' : w' < 1)
    (heq : rootedData root x y z w = rootedData root' x' y' z' w') :
    root = root' := by
  exact SixTaxonRoot.root_identifiable root root' x y z w x' y' z' w' hx hx1 hy hy1 hz hw hw1 hx' hx1' hy' hy1' hz' hw' hw1' heq

theorem root_score_margin (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreA (fun a => splitProbability a x y z w) ∧
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreB (fun a => splitProbability a x y z w) := by
  exact SixTaxonRoot.root_score_margin x y z w hx hx1 hy hy1 hz hw hw1

theorem central_root_tie (x y z : ℝ) :
    scoreA (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) ∧
    scoreB (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) := by
  exact SixTaxonRoot.central_root_tie x y z

theorem dataScore_lipschitz (p q : SplitData) (ε : ℝ)
    (h : CoordinateError p q ε) (i : Fin 3) :
    |dataScore p i - dataScore q i| ≤ 5 * ε := by
  exact SixTaxonRoot.dataScore_lipschitz p q ε h i

theorem root_score_robust (root : Fin 3) (x y z w ε : ℝ) (q : SplitData)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hclose : CoordinateError (rootedData root x y z w) q ε)
    (hgap : 10 * ε < margin x y z w) :
    ∀ i : Fin 3, i ≠ root → dataScore q i < dataScore q root := by
  exact SixTaxonRoot.root_score_robust root x y z w ε q hx hx1 hy hy1 hz hw hw1 hclose hgap

theorem empirical_winner_certified (p q : SplitData) (ε : ℝ) (winner : Fin 3)
    (hclose : CoordinateError p q ε)
    (hgap : ∀ i : Fin 3, i ≠ winner → 10 * ε < dataScore q winner - dataScore q i) :
    ∀ i : Fin 3, i ≠ winner → dataScore p i < dataScore p winner := by
  exact SixTaxonRoot.empirical_winner_certified p q ε winner hclose hgap

theorem margin_sharp_at_boundary (y z w : ℝ) :
    scoreC (fun a => splitProbability a 0 y z w) -
      scoreA (fun a => splitProbability a 0 y z w) = margin 0 y z w := by
  exact SixTaxonRoot.margin_sharp_at_boundary y z w

end SixTaxonRootChallenge
