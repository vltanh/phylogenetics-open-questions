module

public import ConditionalLocarna.Defs

@[expose] public section

open scoped BigOperators
open ConditionalLocarna

namespace ConditionalLocarnaChallenge

noncomputable section


theorem arc_perturbation (c p p' z z' : ℝ)
    (hc : 0 < c) (hp : c ≤ p) (hp1 : p ≤ 1)
    (hp' : c ≤ p') (_hp1' : p' ≤ 1) (_hz : 0 ≤ z) (hz' : 0 ≤ z') :
    |arcWeight z p - arcWeight z' p'| ≤
      |Real.log c| * |z - z'| + (max z z' / c) * |p - p'| := by
  sorry

theorem optimal_score_perturbation {C : Type*} [Fintype C] [Nonempty C]
    (s s' : C → ℝ) (delta : ℝ) (h : ∀ c, |s c - s' c| ≤ delta) :
    |optimalScore s - optimalScore s'| ≤ delta := by
  sorry

theorem clipped_distance_perturbation (q q' s s' delta : ℝ)
    (hq : |q - q'| ≤ delta) (hs : |s - s'| ≤ delta) :
    |clipped q s - clipped q' s'| ≤ 2 * delta := by
  sorry

theorem update_distance_perturbation (x x' y y' delta : ℝ)
    (hx : |x - x'| ≤ 2 * delta) (hy : |y - y'| ≤ 2 * delta) :
    |updateDistance x y - updateDistance x' y'| ≤ 2 * delta := by
  sorry

theorem margin_preserves_merge (chosen other chosen' other' delta : ℝ)
    (hchosen : |chosen - chosen'| ≤ 2 * delta)
    (hother : |other - other'| ≤ 2 * delta)
    (hmargin : 4 * delta < other - chosen) :
    chosen' < other' := by
  sorry

theorem clipped_zero_pattern {I : Type*} (s s' : I → ℝ)
    (high : I → Bool) (k : I) (delta : ℝ)
    (hk : high k = true)
    (hbest : ∀ i, high i = true → s' k ≤ s' i)
    (hsep : ∀ i j, high i = false → high j = true → 2 * delta < s j - s i)
    (hclose : ∀ i, |s i - s' i| ≤ delta) (i : I) :
    clipped (s' k) (s' i) = 0 ↔ high i = true := by
  sorry

theorem profile_is_uniform {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (mu : A → ℝ) (trans : A → A → ℝ) (w u : Fin (n + 1) → A)
    (hmember : u ∈ typeClass w) (hmass : 0 < markovMass mu trans w) :
    markovMass mu trans u / (∑ v ∈ typeClass w, markovMass mu trans v) =
      1 / ((typeClass w).card : ℝ) := by
  sorry

theorem conservative_rank_count {I : Type*} [Fintype I]
    (s : I → ℝ) (k : ℕ) :
    ((Finset.univ.filter fun i => upperRankAt s (s i) ≤ k).card) ≤ k := by
  sorry

theorem selected_cluster_rank {I : Type*} [Fintype I]
    (maxima : I → ℝ) (observed : I) (clusterEvidence : ℝ)
    (hselected : clusterEvidence ≤ maxima observed) :
    upperRankAt maxima (maxima observed) ≤ upperRankAt maxima clusterEvidence := by
  sorry

theorem independent_edge_replay_understates_max (z : ℝ) (hpos : 0 < z) (hlt : z < 1) :
    3 * z - 3 * z^2 + z^3 < 3 * z - 2 * z^2 := by
  sorry

theorem first_true_holm_threshold {n : ℕ}
    (p : Fin n → ℝ) (null : Finset (Fin n)) (i : Fin n) (alpha : ℝ)
    (ha : 0 ≤ alpha) (hi : i ∈ null)
    (hfirst : ∀ j ∈ null, i ≤ j)
    (hrejected : p i ≤ alpha / ((n - i.val : ℕ) : ℝ)) :
    p i ≤ alpha / (null.card : ℝ) := by
  sorry

theorem confirmed_paths_stay_within_classes {V L : Type*}
    (edge : V → V → Prop) (label : V → L)
    (hvalid : ∀ x y, edge x y → label x = label y) {x y : V}
    (hpath : Relation.ReflTransGen edge x y) :
    label x = label y := by
  sorry

theorem order_statistic_perturbation {I : Type*} [Fintype I]
    (s s' : I → ℝ) (k : ℕ) (q q' delta : ℝ)
    (hbelow : (Finset.univ.filter fun i => s i < q).card < k)
    (hatMost : k ≤ (Finset.univ.filter fun i => s i ≤ q).card)
    (hbelow' : (Finset.univ.filter fun i => s' i < q').card < k)
    (hatMost' : k ≤ (Finset.univ.filter fun i => s' i ≤ q').card)
    (hclose : ∀ i, |s i - s' i| ≤ delta) :
    |q - q'| ≤ delta := by
  sorry

theorem selected_cluster_rank_count {I C : Type*} [Fintype I]
    (maxima : I → ℝ) (eligible : I → C → Prop) (evidence : I → C → ℝ) (k : ℕ)
    (hselected : ∀ i c, eligible i c → evidence i c ≤ maxima i) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun i => ∃ c, eligible i c ∧ upperRankAt maxima (evidence i c) ≤ k).card
      ≤ k := by
  sorry

end

end ConditionalLocarnaChallenge
