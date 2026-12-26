import StarLS.Main

namespace StarLSChallenge

open StarLS
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem zeroOptimal_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    ZeroOptimal r g ↔ ∀ j, dot r (g j) ≤ 0 := by
  exact StarLS.zeroOptimal_iff r g

theorem orthogonal_nuisance_iff (r : ι → ℝ) (g : κ → ι → ℝ) :
    (∀ u : ι → ℝ, dot r u = 0 → ∀ t : κ → ℝ, (∀ j, 0 ≤ t j) →
      sqNorm r ≤ sqNorm (fun i => r i - (u i + combination g t i))) ↔
      ∀ j, dot r (g j) ≤ 0 := by
  exact StarLS.orthogonal_nuisance_iff r g

theorem grouped_pairDot (x y z w : ℕ) (u v : Fin 4 → Fin 4 → ℝ) :
    pairDot (fun i j : Blocks x y z w => u (cell i) (cell j))
      (fun i j : Blocks x y z w => v (cell i) (cell j)) =
    blockDot (masses x y z w) u v := by
  exact StarLS.grouped_pairDot x y z w u v

theorem residualA_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualA x y z w i j) -
      residualA x y z w i i = 0 := by
  exact StarLS.residualA_rows x y z w hn i

theorem residualB_rows (x y z w : ℝ) (hn : 2 < x+y+z+w) (i : Fin 4) :
    (∑ j, masses x y z w j * residualB x y z w i j) -
      residualB x y z w i i = 0 := by
  exact StarLS.residualB_rows x y z w hn i

theorem labelled_split_gram (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => residualB x y z w (cell i) (cell j)) =
      crossingGram x y z w := by
  exact StarLS.labelled_split_gram x y z w hn

theorem labelled_split_score (x y z w : ℕ) (hn : 2 < (x+y+z+w : ℕ)) :
    pairDot
      (fun i j : Blocks x y z w => residualA x y z w (cell i) (cell j))
      (fun i j : Blocks x y z w => blockCut sideB (cell i) (cell j)) =
      crossingGram x y z w := by
  exact StarLS.labelled_split_score x y z w hn

theorem crossing_nonpositive_small (x y z w : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hn : x+y+z+w ≤ 7) : crossingGram x y z w ≤ 0 := by
  exact StarLS.crossing_nonpositive_small x y z w hx hy hz hw hn

theorem crossing_positive_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    0 < crossingGram x y z w ↔
      x*w*(x+w-1) + y*z*(y+z-1) < (x*w-y*z)^2 := by
  exact StarLS.crossing_positive_iff x y z w hx hy hz hw

theorem crossing_zero_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w = 0 ↔
      (x*w-y*z)^2 = x*w*(x+w-1) + y*z*(y+z-1) := by
  exact StarLS.crossing_zero_iff x y z w hx hy hz hw

theorem crossing_negative_iff (x y z w : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w) :
    crossingGram x y z w < 0 ↔
      (x*w-y*z)^2 < x*w*(x+w-1) + y*z*(y+z-1) := by
  exact StarLS.crossing_negative_iff x y z w hx hy hz hw

theorem crossing_positive_all_orders (m : ℕ) (hm : 3 ≤ m) :
    0 < crossingGram 1 3 m 1 := by
  exact StarLS.crossing_positive_all_orders m hm

theorem split_systems_valid :
    resolved trueSplits ∧ resolved wrongSplits ∧
      (∀ a ∈ trueSplits, ∀ b ∈ wrongSplits, a ≠ b ∧ a ≠ Finset.univ \ b) := by
  exact StarLS.split_systems_valid

theorem trees_positive (e : ℝ) (he : 0 < e) :
    positiveTree (trueTree e) ∧ positiveTree (wrongTree e) ∧
      leaves (trueTree e) = Finset.univ ∧ leaves (wrongTree e) = Finset.univ := by
  exact StarLS.trees_positive e he

theorem star_decomposition (e : ℝ) (p : Fin 8 → ℝ) :
    loss (trueData e) (star p) = starValue e +
      6 * (∑ i, (p i - starPendant e)^2) +
      (∑ i, (p i - starPendant e))^2 := by
  exact StarLS.star_decomposition e p

theorem candidate_score (e : ℝ) :
    loss (trueData e) (wrongData e) = wrongValue e := by
  exact StarLS.candidate_score e

theorem metric_tree_counterexample (e : ℝ) (he : 0 < e) (hsmall : e ≤ 1/16)
    (p : Fin 8 → ℝ) :
    loss (treeDistance (trueTree e)) (treeDistance (wrongTree e)) + 5/112 ≤
      loss (treeDistance (trueTree e)) (star p) := by
  exact StarLS.metric_tree_counterexample e he hsmall p

theorem improvement_iff (e : ℝ) :
    loss (trueData e) (wrongData e) <
      loss (trueData e) (star (fun _ => starPendant e)) ↔
      512*e^2-4*e-3 < 0 := by
  exact StarLS.improvement_iff e

theorem rational_witness :
    starValue (1/100) = 30406/4375 ∧
    wrongValue (1/100) = 4277/625 ∧
    improvement (1/100) = 467/4375 := by
  exact StarLS.rational_witness

end StarLSChallenge
