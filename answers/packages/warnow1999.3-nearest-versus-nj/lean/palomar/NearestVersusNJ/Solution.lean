import NearestVersusNJ.Main

open scoped BigOperators

open NearestVersusNJ

namespace NearestVersusNJChallenge

theorem treeSeparation {V : Type} [Fintype V] [DecidableEq V]
    (T R : WeightedSplits V) {x : ℝ} (hT : TrueModel T x)
    (hR : ¬ SameTopology T.distance R.distance) :
    x / 2 ≤ error T.distance R.distance := by
  apply NearestVersusNJ.treeSeparation
  all_goals assumption

theorem objectiveGuarantee {V : Type} [Fintype V] [DecidableEq V]
    (T R : WeightedSplits V) (Y : Distances V) {c x : ℝ}
    (hT : TrueModel T x) (hc : 1 ≤ c) (hR : Approximation Y c R)
    (hδ : error Y T.distance < x / (2 * (c + 1))) :
    SameTopology T.distance R.distance := by
  apply NearestVersusNJ.objectiveGuarantee
  all_goals assumption

theorem objectiveEndpoint (n : ℕ) (hn : 7 ≤ n) {c x : ℝ} (hc : 1 ≤ c) (hx : 0 < x) :
    ∃ (T R : WeightedSplits (Fin n)) (Y : Distances (Fin n)),
      TrueModel T x ∧ StrictMetric Y ∧ StrictMetric R.distance ∧
      error Y T.distance = x / (2 * (c + 1)) ∧ Approximation Y 1 T ∧
      Approximation Y c R ∧ ¬ SameTopology T.distance R.distance := by
  apply NearestVersusNJ.objectiveEndpoint
  all_goals assumption

theorem objectiveSharp (n : ℕ) (hn : 7 ≤ n) {c x δ : ℝ} (hc : 1 ≤ c) (hx : 0 < x)
    (hlower : x / (2 * (c + 1)) < δ) (hupper : δ < x / 2) :
    ∃ (T R : WeightedSplits (Fin n)) (Y : Distances (Fin n)),
      TrueModel T x ∧ StrictMetric Y ∧ R.positive ∧ R.binary ∧
      error Y T.distance = δ ∧ Approximation Y 1 T ∧ Approximation Y c R ∧
      ¬ SameTopology T.distance R.distance := by
  apply NearestVersusNJ.objectiveSharp
  all_goals assumption

theorem uncappedHierarchy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedSplits V) (Y : Distances V) (a : V) {x : ℝ} (hT : TrueModel T x)
    (hY : ∀ i j, Y i j = Y j i) (hδ : error Y T.distance < x / 2) :
    SamePivotTriples T.distance (bottleneck Y a) a := by
  apply NearestVersusNJ.uncappedHierarchy
  all_goals assumption

theorem pivotMetricGuarantee {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedSplits V) (Y : Distances V) (a : V) {x : ℝ} (hT : TrueModel T x)
    (hY : StrictMetric Y) (hδ : error Y T.distance < min (x / 2) ((x + T.pendant a) / 3)) :
    SameTopology T.distance (pivotFit Y a) := by
  apply NearestVersusNJ.pivotMetricGuarantee
  all_goals assumption

theorem pivotCollapse {x δ : ℝ} (hx : 0 < x) (hlo : 2 * x / 5 < δ) (hhi : δ < x / 2) :
    ∃ (T : WeightedSplits (Fin 7)) (Y : Distances (Fin 7)) (a : Fin 7) (radius : ℝ),
      TrueModel T x ∧ StrictMetric Y ∧ error Y T.distance = δ ∧ 0 < radius ∧
      (∀ Z : Distances (Fin 7), StrictMetric Z → error Y Z < radius →
        error Z T.distance < x / 2 ∧ SamePivotTriples T.distance (bottleneck Z a) a ∧
        ¬ SameTopology T.distance (pivotFit Z a)) := by
  apply NearestVersusNJ.pivotCollapse
  all_goals assumption

theorem finiteWitness :
    ∃ (T : WeightedSplits (Fin 7)) (a : Fin 7) (x : ℝ) (L₀ : ℕ),
      TrueModel T x ∧ 0 < L₀ ∧
      ∀ L ≥ L₀, ∃ sites : Fin L → Fin 7 → Bool,
        (∀ i j, i ≠ j → 0 < empiricalCorrelation sites i j) ∧
        StrictMetric (empiricalDistance sites) ∧
        error (empiricalDistance sites) T.distance < x / 2 ∧
        ¬ SameTopology T.distance (pivotFit (empiricalDistance sites) a) := by
  apply NearestVersusNJ.finiteWitness
  all_goals assumption

end NearestVersusNJChallenge
