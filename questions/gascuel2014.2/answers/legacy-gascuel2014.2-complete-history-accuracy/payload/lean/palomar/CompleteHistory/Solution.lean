import CompleteHistory.Main

namespace CompleteHistoryChallenge

open CompleteHistory Filter
open scoped BigOperators Topology

theorem fitch_lower (T : Tree) (o : Obs T) (h : Ext T) :
    fitchScore T o + outside (fitchSet T o) (rootState T o h) ≤ changes T o h := by
  exact CompleteHistory.fitch_lower T o h

theorem fitch_attains (T : Tree) (o : Obs T) (b : Bool) (hb : permits (fitchSet T o) b) :
    ∃ h : Ext T, rootState T o h = b ∧ changes T o h = fitchScore T o := by
  exact CompleteHistory.fitch_attains T o b hb

theorem fitch_optimal (T : Tree) (o : Obs T) :
    (∀ h : Ext T, fitchScore T o ≤ changes T o h) ∧
    ∃ h : Ext T, changes T o h = fitchScore T o := by
  exact CompleteHistory.fitch_optimal T o

theorem pointwise_map (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (o : Obs T) :
    (∀ h : Ext T, jointMass p T o h ≤ scoreMass p T o) ∧
    ∃ h : Ext T, jointMass p T o h = scoreMass p T o := by
  exact CompleteHistory.pointwise_map p hp0 hp1 T o

theorem histogram_fold (t : ℝ) (T : Tree) :
    histogram t T .zero = (pairFold t T).1 ∧
    histogram t T .one = (pairFold t T).1 ∧
    histogram t T .both = (pairFold t T).2 := by
  exact CompleteHistory.histogram_fold t T

theorem combine_assoc (t : ℝ) (x y z : ℝ × ℝ) :
    combine t (combine t x y) z = combine t x (combine t y z) := by
  exact CompleteHistory.combine_assoc t x y z

theorem fold_shape_independent (t : ℝ) (T : Tree) :
    pairFold t T = pairPower t (leaves T) := by
  exact CompleteHistory.fold_shape_independent t T

theorem score_sum (t : ℝ) (T : Tree) :
    (∑ o : Obs T, t ^ fitchScore T o) = scorePolynomial t (leaves T) := by
  exact CompleteHistory.score_sum t T

theorem scorePolynomial_recurrence (t : ℝ) (n : ℕ) :
    scorePolynomial t (n + 2) = scorePolynomial t (n + 1) + 2 * t * scorePolynomial t n := by
  exact CompleteHistory.scorePolynomial_recurrence t n

theorem accuracy_score_formula (p : ℝ) (hp : 1 - p ≠ 0) (k : ℕ) :
    accuracy p k = (1 - p) ^ (2 * k) / 2 * scorePolynomial (p / (1 - p)) (k + 1) := by
  exact CompleteHistory.accuracy_score_formula p hp k

theorem complete_history_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : (o : Obs T) → Ext T,
      success p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : (o : Obs T) → Ext T,
      success p T decoder = accuracy p (leaves T - 1) := by
  exact CompleteHistory.complete_history_optimal p hp0 hp1 T

theorem randomized_history_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : (o : Obs T) → Ext T → ℝ)
    (hnonneg : ∀ o h, 0 ≤ weights o h) (hnormal : ∀ o, ∑ h, weights o h = 1) :
    randomizedSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  exact CompleteHistory.randomized_history_bound p hp0 hp1 T weights hnonneg hnormal

theorem topology_independent (p : ℝ) (hp : 1 - p ≠ 0) (T U : Tree)
    (hn : leaves T = leaves U) : bayesValue p T = bayesValue p U := by
  exact CompleteHistory.topology_independent p hp T U hn

theorem edgeRecord_injective (T : Tree) (o : Obs T) : Function.Injective (edgeRecord T o) := by
  exact CompleteHistory.edgeRecord_injective T o

theorem complete_edges_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder = accuracy p (leaves T - 1) := by
  exact CompleteHistory.complete_edges_optimal p hp0 hp1 T

theorem randomized_edges_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : Obs T → EdgeRecord T → ℝ)
    (hnonneg : ∀ o record, 0 ≤ weights o record)
    (hnormal : ∀ o, ∑ record, weights o record = 1) :
    randomizedEdgeSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  exact CompleteHistory.randomized_edges_bound p hp0 hp1 T weights hnonneg hnormal

theorem accuracy_closed_form (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k =
      ((1 - p) - (coeffA p - root p)) / (2 * root p - coeffA p) * root p ^ k +
      (root p - (1 - p)) / (2 * root p - coeffA p) * (coeffA p - root p) ^ k := by
  exact CompleteHistory.accuracy_closed_form p hp hp1 k

theorem root_characteristic (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    root p ^ 2 = coeffA p * root p + coeffB p := by
  exact CompleteHistory.root_characteristic p hp hp1

theorem root_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    1 - p ≤ root p ∧ root p ≤ 1 := by
  exact CompleteHistory.root_bounds p hp hp1

theorem root_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 < root p := by
  exact CompleteHistory.root_positive p hp hp1

theorem root_gap_identity (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (1 - root p) * (1 + root p - coeffA p) =
      p ^ 2 * (5 - 6 * p + 2 * p ^ 2) := by
  exact CompleteHistory.root_gap_identity p hp hp1

theorem root_lt_one (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    root p < 1 := by
  exact CompleteHistory.root_lt_one p hp hp1

theorem root_global_gap (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (5 / 4) * p ^ 2 ≤ 1 - root p ∧ 1 - root p ≤ 5 * p ^ 2 := by
  exact CompleteHistory.root_global_gap p hp hp1

theorem accuracy_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    (1 - p) * root p ^ k ≤ accuracy p k ∧ accuracy p k ≤ root p ^ k := by
  exact CompleteHistory.accuracy_bounds p hp hp1 k

theorem accuracy_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    0 < accuracy p k := by
  exact CompleteHistory.accuracy_positive p hp hp1 k

theorem root_quadratic_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    1 - 5 * p ^ 2 ≤ root p ∧ root p ≤ 1 - 5 * p ^ 2 + 16 * p ^ 3 := by
  exact CompleteHistory.root_quadratic_bounds p hp hp1

theorem root_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    |Real.log (root p) + 5 * p ^ 2| ≤ 20 * p ^ 3 := by
  exact CompleteHistory.root_log_error p hp hp1

theorem accuracy_log_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (1 - p) + (k : ℝ) * Real.log (root p) ≤ Real.log (accuracy p k) ∧
      Real.log (accuracy p k) ≤ (k : ℝ) * Real.log (root p) := by
  exact CompleteHistory.accuracy_log_bounds p hp hp1 k

theorem accuracy_global_log_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (accuracy p k) ≤ -(5 / 4) * (k : ℝ) * p ^ 2 := by
  exact CompleteHistory.accuracy_global_log_upper p hp hp1 k

theorem accuracy_global_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k ≤ Real.exp (-(5 / 4) * (k : ℝ) * p ^ 2) := by
  exact CompleteHistory.accuracy_global_upper p hp hp1 k

theorem accuracy_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) (k : ℕ) :
    |Real.log (accuracy p k) + 5 * ((k : ℝ) + 1) * p ^ 2| ≤
      20 * ((k : ℝ) + 1) * p ^ 3 + 3 * p := by
  exact CompleteHistory.accuracy_log_error p hp hp1 k

theorem accuracy_log_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => Real.log (accuracy (p i) (k i))) l (𝓝 (-5 * lam)) := by
  exact CompleteHistory.accuracy_log_critical_window p k lam hp hp0 hscale

theorem accuracy_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => accuracy (p i) (k i)) l (𝓝 (Real.exp (-5 * lam))) := by
  exact CompleteHistory.accuracy_critical_window p k lam hp hp0 hscale

theorem flip_tends_zero_of_scale {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (hp : ∀ i, 0 ≤ p i)
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 0)) :
    Tendsto p l (𝓝 0) := by
  exact CompleteHistory.flip_tends_zero_of_scale p k hp hscale

theorem accuracy_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 1) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  exact CompleteHistory.accuracy_consistency_iff p hp hpHalf

theorem accuracy_tends_zero_of_scale_top (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (hscale : Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) := by
  exact CompleteHistory.accuracy_tends_zero_of_scale_top p hp hpHalf hscale

theorem accuracy_global_log_lower (p : ℝ) (hp : 0 ≤ p)
    (hpHalf : p ≤ 1 / 2) (k : ℕ) :
    -2 * p - 10 * (k : ℝ) * p ^ 2 ≤ Real.log (accuracy p k) := by
  exact CompleteHistory.accuracy_global_log_lower p hp hpHalf k

theorem accuracy_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  exact CompleteHistory.accuracy_vanishing_iff p hp hpHalf

theorem flip_tends_zero_of_finite_scale (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto p atTop (𝓝 0) := by
  exact CompleteHistory.flip_tends_zero_of_finite_scale p lam hp hscale

theorem accuracy_sequence_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 (Real.exp (-5 * lam))) := by
  exact CompleteHistory.accuracy_sequence_window p lam hp hscale

theorem tree_critical_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1)
    (hscale : Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 (Real.exp (-5 * lam))) := by
  exact CompleteHistory.tree_critical_window p lam hp hpHalf T hn hscale

theorem tree_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  exact CompleteHistory.tree_consistency_iff p hp hpHalf T hn

theorem tree_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  exact CompleteHistory.tree_vanishing_iff p hp hpHalf T hn

end CompleteHistoryChallenge
