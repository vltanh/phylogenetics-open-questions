module

public import HybridIndegree.OneFork
public import HybridIndegree.Mixed
public import HybridIndegree.PrivateForks
public import HybridIndegree.StarResults

@[expose] public section
namespace HybridIndegreeChallenge
open HybridIndegree

theorem normal_network_tree_average_identifiable {n : ℕ}
    (G : NormalNetwork n) (A : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A w' x y) :
    w = w' := by
  exact HybridIndegree.normal_network_tree_average_identifiable G A hw hw' hobs

theorem external_rows_recover_inheritance {n : ℕ} {G : NormalNetwork n} {h : Vertex n}
    (A : ParentLaw G.toNetwork) {w : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hh : 2 ≤ (G.parents h).card)
    (S : ObservationSystem G h)
    (hdet : (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0) :
    S.recover (treeAverageDistance G.toNetwork A w) = fun p => A.probability h p.val := by
  exact HybridIndegree.external_rows_recover_inheritance A hw hh S hdet

theorem unknown_inheritance_from_observed_rank {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (S : ∀ h, 2 ≤ (G.parents h).card → ObservationSystem G h)
    (hdet : ∀ h hh, ((S h hh).matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  exact HybridIndegree.unknown_inheritance_from_observed_rank G A A' hw hw' S hdet hobs

theorem mixed_inheritance {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (cert : ∀ h, 2 ≤ (G.parents h).card →
      (∀ p ∈ G.parents h, A.probability h p = A'.probability h p) ∨
        ∃ S : ObservationSystem G h, (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  exact HybridIndegree.mixed_inheritance G A A' hw hw' cert hobs

theorem unknown_inheritance_from_private_forks {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (F : ∀ h, 2 ≤ (G.parents h).card → PrivateForkFamily G h)
    (hpos : ∀ h hh i, 0 < w ((F h hh).fork i))
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  exact HybridIndegree.unknown_inheritance_from_private_forks G A A' hw hw' F hpos hobs

theorem one_side_interval :
    ∃ G : NormalNetwork 10,
      G.parents = oneForkParents ∧ G.observed = oneForkObserved ∧
      DirectSide G 9 2 1 5 ∧ (G.parents 9).card = 3 ∧
      (∀ v, G.toNetwork.Hybrid v ↔ v = 9) ∧ (∀ v, 9 ∈ G.parents v ↔ v = 10) ∧
      ∃ F : ForkInterval → ParentLaw G.toNetwork,
        (∀ t, (F t).probability = oneForkProbability t.val ∧
          AdmissibleWeight G.toNetwork (oneForkWeight t.val) ∧
          ∀ v, G.toNetwork.Normal v → 0 < oneForkWeight t.val v) ∧
        (∀ s t, s ≠ t → (F s).probability 9 3 ≠ (F t).probability 9 3 ∧
          oneForkWeight s.val 3 ≠ oneForkWeight t.val 3) ∧
        (∀ s t, ∀ i ∈ G.observed, ∀ j ∈ G.observed,
          treeAverageDistance G.toNetwork (F s) (oneForkWeight s.val) i j =
          treeAverageDistance G.toNetwork (F t) (oneForkWeight t.val) i j) ∧
        ∀ (s : ForkInterval) (A : ParentLaw G.toNetwork) (w : Vertex 10 → ℝ),
          AdmissibleWeight G.toNetwork w → (∀ v, G.toNetwork.Normal v → 0 < w v) →
          (∀ i ∈ G.observed, ∀ j ∈ G.observed,
            treeAverageDistance G.toNetwork A w i j =
            treeAverageDistance G.toNetwork (F s) (oneForkWeight s.val) i j) →
          ∃! t : ForkInterval, w = oneForkWeight t.val ∧
            ∀ v p, p ∈ G.parents v → A.probability v p = oneForkProbability t.val v p := by
  exact HybridIndegree.one_side_interval

theorem star_observations_iff {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) : P.observe = Q.observe ↔
    P.tip = Q.tip ∧
    (∀ i, P.stem i + P.pendant i = Q.stem i + Q.pendant i) ∧
    (∀ i, P.probability i * P.stem i = Q.probability i * Q.stem i) := by
  exact HybridIndegree.star_observations_iff P Q

theorem star_fiber_reweight {ι : Type*} [Fintype ι]
    (P Q : StarParameters ι) (hQ : ∀ i, Q.probability i ≠ 0)
    (he : Q.observe = P.observe) : Q = P.reweight Q.probability := by
  exact HybridIndegree.star_fiber_reweight P Q hQ he

theorem star_reweight_observations {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (β : ι → ℝ) (hβ : ∀ i, β i ≠ 0) :
    (P.reweight β).observe = P.observe := by
  exact HybridIndegree.star_reweight_observations P β hβ

theorem star_positive_reweight_iff {ι : Type*} [Fintype ι]
    (P : StarParameters ι) (hP : P.Positive) (β : ι → ℝ)
    (hβ : ∀ i, 0 < β i) (hsum : ∑ i, β i = 1) :
    (P.reweight β).Positive ↔
      ∀ i, P.probability i * P.stem i / (P.stem i + P.pendant i) < β i := by
  exact HybridIndegree.star_positive_reweight_iff P hP β hβ hsum

end HybridIndegreeChallenge
