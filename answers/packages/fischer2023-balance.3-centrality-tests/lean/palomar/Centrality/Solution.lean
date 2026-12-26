module

public import Centrality.Main
public import Centrality.Spectral

public section

namespace CentralityChallenge

open Centrality
open scoped BigOperators

theorem vertex_enumeration (t : Tree) : (vertices t).Nodup ∧ (vertices t).length + 1 = 2 * tips t :=
  Centrality.vertex_enumeration t

theorem exact_closeness_witnesses (a : Agg) (imbalance : Bool) : violatesCloseness a imbalance :=
  Centrality.exact_closeness_witnesses a imbalance

theorem exactClosenessTies :
    close .min W = (1 / 57 : ℚ) ∧ close .min (perfect 3) = (1 / 57 : ℚ) ∧
      close .median (D 2) = (1 / 30 : ℚ) ∧ close .median (comb 6) = (1 / 30 : ℚ) :=
  Centrality.exactClosenessTies

theorem realClosenessFails (a : Agg) :
    ¬ Balance (weightedAggregate a (fun _ => (1 : ℝ))) ∧
      ¬ Imbalance (weightedAggregate a (fun _ => (1 : ℝ))) :=
  Centrality.realClosenessFails a

theorem positiveWeightedClosenessFails (a : Agg) :
    ¬ (∀ w : V → ℝ, (∀ v, 0 < w v) → Balance (weightedAggregate a w)) ∧
      ¬ (∀ w : V → ℝ, (∀ v, 0 < w v) → Imbalance (weightedAggregate a w)) :=
  Centrality.positiveWeightedClosenessFails a

theorem minimumOneFails (coordinates : Tree → V → ℝ)
    (normalized : ∀ t, aggregate .min ((vertices t).map (coordinates t)) = 1) :
    ¬ Balance (fun t => aggregate .min ((vertices t).map (coordinates t))) ∧
      ¬ Imbalance (fun t => aggregate .min ((vertices t).map (coordinates t))) :=
  Centrality.minimumOneFails coordinates normalized

theorem positive_eigenvalue_bounds {ι : Type} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (symmetric : ∀ i j, A i j = A j i) (x z : ι → ℝ)
    (lam lo hi : ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (eigen : ∀ i, ∑ j, A i j * x j = lam * x i)
    (lower : ∀ i, lo * z i ≤ ∑ j, A i j * z j)
    (upper : ∀ i, (∑ j, A i j * z j) ≤ hi * z i) : lo ≤ lam ∧ lam ≤ hi :=
  Centrality.positive_eigenvalue_bounds A symmetric x z lam lo hi hx hz eigen lower upper

end CentralityChallenge
