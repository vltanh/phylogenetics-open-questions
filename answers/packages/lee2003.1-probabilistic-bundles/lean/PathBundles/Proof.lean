module

public import PathBundles.Model

@[expose] public section

open scoped BigOperators

namespace PathBundlesChallenge

open PathBundles

variable {V J Ω I T : Type*}

theorem gap_baseline [DecidableEq J] (cols : V → J) (symbol : V → Ω)
    (gap : Ω) (path : Finset V) (mask : Finset J) (k : J → Ω → ℝ)
    (ordered : Set.InjOn cols (↑path : Set V)) (positive : ∀ j ∈ mask, 0 < k j gap) :
    (∏ j ∈ mask, k j (templateAt cols symbol gap path j)) =
      (∏ j ∈ mask, k j gap) * ∏ v ∈ path, observationFactor cols symbol gap mask k v := by
  sorry

theorem graph_integral [DecidableEq V] [Fintype V] (finish : V)
    (edge : V → V → ℝ) (weight : V → ℝ) (n : ℕ) (v : V) :
    suffix finish edge weight n v = walkSum finish edge weight n v := by
  sorry

theorem dag_bound [DecidableEq V] [Fintype V] (finish : V)
    (edge : V → V → ℝ) (rank : V → ℕ)
    (hd : ∀ u v, edge u v ≠ 0 → rank u < rank v) (weight : V → ℝ)
    (m : ℕ) (hm : Fintype.card V ≤ m) (v : V) :
    walkSum finish edge weight m v = suffix finish edge weight (Fintype.card V) v := by
  sorry

theorem partition_recurrence [DecidableEq I] (w : Finset I → ℝ)
    (S : Finset I) (i : I) (hi : i ∈ S) :
    normalizer w S =
      ∑ B ∈ S.powerset.filter (i ∈ ·), w B * normalizer w (S \ B) := by
  sorry

theorem pair_mass [DecidableEq I] (w : Finset I → ℝ)
    (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∈ S) :
    pairedMass w S i j =
      ∑ B ∈ S.powerset.filter (fun B => i ∈ B ∧ j ∈ B), w B * normalizer w (S \ B) := by
  sorry

theorem feature_mass [DecidableEq I] [Fintype T]
    (w : Finset I → T → ℝ) (avoid : T → Prop) [DecidablePred avoid] (S : Finset I) :
    featureFreeMass w avoid S =
      normalizer (fun B => ∑ p : T, if avoid p then w B p else 0) S := by
  sorry

end PathBundlesChallenge
