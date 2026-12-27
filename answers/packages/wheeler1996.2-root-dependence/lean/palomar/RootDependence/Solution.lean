module

public import RootDependence.Core

public section

open RootDependence
open RootDependence.DNA

namespace RootDependenceChallenge

theorem endpoints_are_both_medians {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0) (y z : α) :
    y ∈ metricInterval distance y z ∧ z ∈ metricInterval distance y z := by
  exact RootDependence.endpoints_are_both_medians distance diagonal y z

theorem split_edge_preserves_minimum {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z) (x z : α) :
    IsLeast {k | ∃ y, k = distance x y + distance y z} (distance x z) := by
  exact RootDependence.split_edge_preserves_minimum distance diagonal triangle x z

theorem metric_exact_at_root_iff {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (symmetric : ∀ x y, distance x y = distance y x) (x y z : α) :
    metricRootScore distance x y z = metricTriple distance x y z ↔
      ∃ m ∈ metricInterval distance y z,
        distance x m + distance y m + distance z m = metricTriple distance x y z := by
  exact RootDependence.metric_exact_at_root_iff distance diagonal symmetric x y z

theorem metric_no_variation_invariance {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (symmetric : ∀ x y, distance x y = distance y x) (x y z : α)
    (hx : ∀ m ∈ metricInterval distance y z, distance x m = distance x y)
    (hy : ∀ m ∈ metricInterval distance x z, distance y m = distance y x)
    (hz : ∀ m ∈ metricInterval distance x y, distance z m = distance z x) :
    metricRootScore distance x y z = metricRootScore distance y x z ∧
      metricRootScore distance x y z = metricRootScore distance z x y := by
  exact RootDependence.metric_no_variation_invariance distance diagonal symmetric x y z hx hy hz

theorem strict_gap_forces_diagonal (u v : Profile) (length sub indel : ℕ)
    (hu : u.length = length) (hv : v.length = length)
    (hu0 : gapFree u) (hv0 : gapFree v) (_hu1 : validProfile u) (_hv1 : validProfile v)
    (h : length * sub < 2 * indel) (cols : PairColumns)
    (hc : Trace u v cols)
    (hopt : ∀ other, Trace u v other → weightedScore sub indel cols ≤ weightedScore sub indel other) :
    cols = u.zip v ∧ gapFree (traceMedian cols) := by
  exact RootDependence.strict_gap_forces_diagonal u v length sub indel hu hv hu0 hv0 _hu1 _hv1 h cols hc hopt

theorem profile_distance (u v : Profile) (hu : validProfile u) (hv : validProfile v) :
    profileCost u v = sInf {k | ∃ x y, Represents u x ∧ Represents v y ∧ k = wordEdit x y} := by
  exact RootDependence.profile_distance u v hu hv

theorem three_word_root_scores :
    rootScore [A] [A,C,C] [G,G,A] = 5 ∧
    rootScore [A,C,C] [A] [G,G,A] = 4 ∧
    rootScore [G,G,A] [A] [A,C,C] = 4 := by
  exact RootDependence.three_word_root_scores

theorem unique_traces_counterexample :
    let x := [G,A,A,C,C]
    let y := [G,C,C,C,C,G,G,A]
    let z := [C,G,A,C,A,A,A]
    uniqueLocalPaths x y z ∧ uniqueLocalPaths y x z ∧ uniqueLocalPaths z x y ∧
      rootScore x y z = 9 ∧ rootScore y x z = 8 ∧ rootScore z x y = 8 := by
  exact RootDependence.unique_traces_counterexample

end RootDependenceChallenge
