module
public import Centrality.Defs
public noncomputable section

namespace Centrality

theorem finiteWitness (m : Metric) (a : Agg) (imb : Bool) :
    let t := witness m a imb
    let f := stat m a unitWeight
    if m=.close ∧ a=.min ∧ imb=false then
      tips t=8 ∧ t≠perfect 3 ∧ f t = f (perfect 3)
    else ¬isComb t ∧ (if imb then f (comb (tips t)) ≤ f t else f t ≤ f (comb (tips t))) := by
  sorry

theorem closenessFails (a : Agg) :
    ¬ Balance (stat .close a unitWeight) ∧ ¬ Imbalance (stat .close a unitWeight) := by
  sorry

theorem euclideanFails (a : Agg) :
    ¬ Balance (stat .euclidean a unitWeight) ∧ ¬ Imbalance (stat .euclidean a unitWeight) := by
  sorry

theorem minimumOneFails (a : Agg) :
    ¬ Balance (stat .minimumOne a unitWeight) ∧ ¬ Imbalance (stat .minimumOne a unitWeight) := by
  sorry

theorem weightedFails (m : Metric) (a : Agg) :
    ¬ (∀ w : Weights, (∀ v, 0 < w v) → Balance (stat m a w)) ∧
    ¬ (∀ w : Weights, (∀ v, 0 < w v) → Imbalance (stat m a w)) := by
  sorry

theorem exactClosenessTies :
    stat .close .min unitWeight W = (1/57 : ℝ) ∧ stat .close .min unitWeight (perfect 3) = (1/57 : ℝ) ∧
    stat .close .median unitWeight (D 2) = (1/30 : ℝ) ∧ stat .close .median unitWeight (comb 6) = (1/30 : ℝ) := by
  sorry

end Centrality
