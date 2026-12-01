module

public import HybridIndegree

@[expose] public section

namespace HybridIndegreeChallenge

open HybridIndegree Finset

theorem normal_network_tree_average_identifiable {n : ℕ}
    (G : NormalNetwork n) (A : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A w' x y) :
    w = w' := by
  exact HybridIndegree.normal_network_tree_average_identifiable G A hw hw' hobs

theorem star_observations_iff {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) : P.observe = Q.observe ↔
    P.tip = Q.tip ∧
    (∀ i, P.stem i + P.pendant i = Q.stem i + Q.pendant i) ∧
    (∀ i, P.probability i * P.stem i = Q.probability i * Q.stem i) := by
  exact P.observe_eq_iff Q

theorem star_fiber_reweight {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) (hQ : ∀ i, Q.probability i ≠ 0)
    (he : Q.observe = P.observe) : Q = P.reweight Q.probability := by
  exact P.fiber_reweight Q hQ he

theorem star_reweight_observations {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (β : ι → ℝ) (hβ : ∀ i, β i ≠ 0) :
    (P.reweight β).observe = P.observe := by
  exact P.observe_reweight β hβ

theorem star_positive_reweight_iff {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (hP : P.Positive) (β : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i = 1) :
    (P.reweight β).Positive ↔
      ∀ i, P.probability i * P.stem i / (P.stem i + P.pendant i) < β i := by
  exact P.positive_reweight_iff hP β hβ hsum

end HybridIndegreeChallenge
