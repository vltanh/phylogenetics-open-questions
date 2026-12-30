module

public import SixTaxonRoot.Sampling
public import SixTaxonRoot.Symmetry
public import SixTaxonRoot.Quartet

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

theorem margin_sharp_at_boundary (y z w : ℝ) :
    scoreC (fun a => splitProbability a 0 y z w) -
      scoreA (fun a => splitProbability a 0 y z w) = margin 0 y z w := by
  exact SixTaxonRoot.margin_sharp_at_boundary y z w

theorem rooted_data_margin (root i : Fin 3) (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hne : i ≠ root) :
    margin x y z w ≤ dataScore (rootedData root x y z w) root -
      dataScore (rootedData root x y z w) i := by
  exact SixTaxonRoot.rooted_data_margin root i x y z w hx hx1 hy hy1 hz hw hw1 hne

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

theorem pooled_probabilities (x y z w : ℝ) (i : Fin 3) :
    splitProbability (pairMask i) x y z w = (canonicalData x y z w).cherry i ∧
    (∀ u ∈ triples i, splitProbability u x y z w = (canonicalData x y z w).triple i) ∧
    (∀ u ∈ acrossPairs i, splitProbability u x y z w = (canonicalData x y z w).across i) := by
  exact SixTaxonRoot.pooled_probabilities x y z w i

theorem pooled_range (S : Finset ℕ) (hs : Compatible S) (i j : Fin 3) :
    |pooledScore S i - pooledScore S j| ≤ 3 / 2 := by
  exact SixTaxonRoot.pooled_range S hs i j

theorem pooled_extreme :
    ∃ S : Finset ℕ, Compatible S ∧ pooledScore S 0 - pooledScore S 1 = 3 / 2 := by
  exact SixTaxonRoot.pooled_extreme

theorem pooled_mean {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (d : SplitData) (hm : Marginals p S d) (i : Fin 3) :
    avg p (fun a => pooledScore (S a) i) = dataScore d i := by
  exact SixTaxonRoot.pooled_mean p S d hm i

theorem contrast_tail {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (law : Law p) (comp : ∀ a, Compatible (S a)) (d : SplitData) (hm : Marginals p S d)
    (i j : Fin 3) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    chance (iid n p) (fun sample =>
      dataScore d i - dataScore d j + r ≤
        estimate (fun a => pooledScore (S a) i) sample -
        estimate (fun a => pooledScore (S a) j) sample) ≤ Real.exp (-2 * n * r^2 / 9) := by
  exact SixTaxonRoot.contrast_tail p S law comp d hm i j n hn r hr

theorem pooled_root_error {A : Type} [Fintype A] (p : A → ℝ) (S : A → Finset ℕ)
    (law : Law p) (comp : ∀ a, Compatible (S a)) (root : Fin 3) (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hm : Marginals p S (rootedData root x y z w)) (n : ℕ) (hn : 0 < n)
    (b : ℝ) (hb : 0 ≤ b) :
    chance (iid n p) (rootMiss S root b) ≤ 2 * Real.exp (-2 * n * (margin x y z w + b)^2 / 9) := by
  exact SixTaxonRoot.pooled_root_error p S law comp root x y z w hx hx1 hy hy1 hz hw hw1 hm n hn b hb

theorem quartet_ambiguity (u v b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < u * v ∧ u * v < 1 ∧ quartetFork u v = quartetChain (u * v) b ∧
    ∀ i, quartetFork u v i = (if i = 0 then 1 - u * v else 0) + u * v / 3 := by
  exact SixTaxonRoot.quartet_ambiguity u v b hu hu1 hv hv1

end SixTaxonRootChallenge
