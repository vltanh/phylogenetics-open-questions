import SimultaneousFactors.Main

noncomputable section
open scoped BigOperators

namespace SimultaneousFactorsChallenge

open SimultaneousFactors

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Lemma 1; source-reviewed, uncompiled draft. -/
theorem split_identity (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    gain x A B = potential x A + potential x B - potential x (A ∪ B) := by
  exact SimultaneousFactors.split_identity x A B hA hB hAB

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Lemma 1; source-reviewed, uncompiled draft. -/
theorem balance_gain (x : ι → κ → ℝ) (A B : Finset ι) :
    (∑ j, (balance x A B j) ^ 2) = gain x A B := by
  exact SimultaneousFactors.balance_gain x A B

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem refinement_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = (t.bins.map (potential x)).sum - potential x t.taxa := by
  exact SimultaneousFactors.refinement_score x t h

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem refinement_scatter_score (x : ι → κ → ℝ) (t : Refinement ι) (h : t.Valid) :
    t.score x = within x t.taxa - (t.bins.map (within x)).sum := by
  exact SimultaneousFactors.refinement_scatter_score x t h

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem order_independent (x : ι → κ → ℝ) (t u : Refinement ι)
    (ht : t.Valid) (hu : u.Valid) (hU : t.taxa = u.taxa) (hP : t.bins.Perm u.bins) :
    t.score x = u.score x := by
  exact SimultaneousFactors.order_independent x t u ht hu hU hP

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 3; source-reviewed, uncompiled draft. -/
theorem star_scatter_identity (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain x U R = within x U - within x R := by
  exact SimultaneousFactors.star_scatter_identity x U R hR

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem graph_gap (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card - starGain (graphFeatures G) Finset.univ R =
      2 * (missingPairs G R : ℝ) / R.card := by
  exact SimultaneousFactors.graph_gap G R hR

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem graph_threshold_iff (R : Finset ι) (hR : R.Nonempty) :
    graphThreshold G R.card ≤ starGain (graphFeatures G) Finset.univ R ↔ Clique G R := by
  exact SimultaneousFactors.graph_threshold_iff G R hR

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 4; source-reviewed, uncompiled draft. -/
theorem clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      graphThreshold G r ≤ starGain (graphFeatures G) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  exact SimultaneousFactors.clique_reduction G r hr

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_counts_exact (x : ι → κ → ℝ)
    (hx : ∀ i j, x i j = 0 ∨ x i j = 1) (i : ι) (j : Bool × κ) :
    (pairedCounts x i j = 1 ∨ pairedCounts x i j = 2) ∧
    Real.log (pairedCounts x i j) = pairedLog x i j := by
  exact SimultaneousFactors.paired_counts_exact x hx i j

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_balance_zero_mean (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) (j : κ) :
    balance (pairedLog x) A B (true, j) + balance (pairedLog x) A B (false, j) = 0 := by
  exact SimultaneousFactors.paired_balance_zero_mean x A B hA hB j

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_regression_gain (x : ι → κ → ℝ) (A B : Finset ι)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (∀ c : ℝ, rss (balance (pairedLog x) A B) (fun _ => 0) ≤
      rss (balance (pairedLog x) A B) (fun _ => c)) ∧
    (∀ fitted : Bool × κ → ℝ,
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) ≤
      rss (balance (pairedLog x) A B) fitted) ∧
    rss (balance (pairedLog x) A B) (fun _ => 0) -
      rss (balance (pairedLog x) A B) (balance (pairedLog x) A B) =
      gain (pairedLog x) A B := by
  exact SimultaneousFactors.paired_regression_gain x A B hA hB

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem paired_star_gain (x : ι → κ → ℝ) (U R : Finset ι) (hR : R ⊆ U) :
    starGain (pairedLog x) U R = 2 * (Real.log 2) ^ 2 * starGain x U R := by
  exact SimultaneousFactors.paired_star_gain x U R hR

end

section
variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem row_normalization (X : ι → κ → ℝ) (s : κ → ℝ)
    (hX : ∀ i j, 0 < X i j) (hs : ∀ j, 0 < s j)
    (U R : Finset ι) (hR : R ⊆ U) :
    starGain (fun i j => Real.log (X i j / s j)) U R =
      starGain (fun i j => Real.log (X i j)) U R := by
  exact SimultaneousFactors.row_normalization X s hX hs U R hR

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem positive_count_clique_reduction (r : ℕ) (hr : 0 < r) :
    (∃ R : Finset ι, R.card = r ∧
      2 * (Real.log 2) ^ 2 * graphThreshold G r ≤
        starGain (fun i j => Real.log (pairedCounts (graphFeatures G) i j)) Finset.univ R) ↔
    ∃ R : Finset ι, R.card = r ∧ Clique G R := by
  exact SimultaneousFactors.positive_count_clique_reduction G r hr

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Theorem 5; source-reviewed, uncompiled draft. -/
theorem count_table_size :
    Fintype.card (Bool × (Bool × (ι × ι))) = 4 * (Fintype.card ι) ^ 2 := by
  exact SimultaneousFactors.count_table_size (ι := ι)

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem consecutive_window_optimal (x : ℕ → ℝ) (hx : Monotone x)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ a : ℕ, a + r ≤ n ∧ ∀ R ∈ candidates n r,
      scatter x (Finset.Ico a (a + r)) ≤ scatter x R := by
  exact SimultaneousFactors.consecutive_window_optimal x hx n r hr hrn

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem rank_one_star {κ : Type*} [Fintype κ] (x : ℕ → ℝ)
    (a b : κ → ℝ) (U R : Finset ℕ) (hR : R ⊆ U) :
    starGain (fun i j => a j * x i + b j) U R =
      (∑ j, (a j) ^ 2) * (scatter x U - scatter x R) := by
  exact SimultaneousFactors.rank_one_star x a b U R hR

end

section

/-- Theorem 6; source-reviewed, uncompiled draft. -/
theorem rank_one_window_optimal {κ : Type*} [Fintype κ]
    (x : ℕ → ℝ) (hx : Monotone x) (a b : κ → ℝ)
    (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∃ t : ℕ, t + r ≤ n ∧ ∀ R ∈ candidates n r,
      starGain (fun i j => a j * x i + b j) (Finset.range n) R ≤
      starGain (fun i j => a j * x i + b j) (Finset.range n) (Finset.Ico t (t + r)) := by
  exact SimultaneousFactors.rank_one_window_optimal x hx a b n r hr hrn

end

section

/-- Theorem 7; source-reviewed, uncompiled draft. -/
theorem strict_greedy_counterexample :
    uniqueRemoval exampleEffects {0, 1, 2, 3, 4} 4 ∧
    uniqueRemoval exampleEffects {0, 1, 2, 3} 3 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} = 152 / 15 ∧
    scalarStarGain exampleEffects 5 {2, 3, 4} = 54 / 5 ∧
    scalarStarGain exampleEffects 5 {0, 1, 2} <
      scalarStarGain exampleEffects 5 {2, 3, 4} := by
  exact SimultaneousFactors.strict_greedy_counterexample

end

end SimultaneousFactorsChallenge
