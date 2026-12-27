module

public import SnapBounds.Main

@[expose] public section

noncomputable section

namespace SnapBounds

theorem propagate_monotonicity {S X : Type*} [Fintype X]
    (k : X → X → ℝ) (nonnegative : ∀ x y, 0 ≤ k x y)
    (v w : Rows S X) (dom : Dominated v w) :
    Dominated (propagate k v) (propagate k w) := by
  exact Proofs.propagate_monotonicity k nonnegative v w dom

theorem pareto_join_covers {S X : Type*}
    (left right keptLeft keptRight : Set (Rows S X))
    (leftCovers : Covers keptLeft left) (rightCovers : Covers keptRight right)
    (leftPos : ∀ a ∈ left, Nonnegative a) (rightPos : ∀ b ∈ right, Nonnegative b) :
    Covers (joins keptLeft keptRight) (joins left right) := by
  exact Proofs.pareto_join_covers left right keptLeft keptRight leftCovers rightCovers leftPos rightPos

theorem pareto_propagate_covers {S X : Type*} [Fintype X]
    (K : Set (X → X → ℝ)) (positive : ∀ k ∈ K, ∀ x y, 0 ≤ k x y)
    (retained full : Set (Rows S X)) (covers : Covers retained full) :
    Covers (propagated K retained) (propagated K full) := by
  exact Proofs.pareto_propagate_covers K positive retained full covers

theorem retained_block_root_exact {S X : Type*} [Fintype X]
    (sites : Finset S) (root : X → ℝ) (rootPos : ∀ x, 0 ≤ root x)
    (retained full : Set (Rows S X)) (covers : Covers retained full)
    (pos : ∀ v ∈ full, Nonnegative v) (cap : ℝ) :
    (∀ v ∈ retained, blockValue sites root v ≤ cap) ↔
      (∀ v ∈ full, blockValue sites root v ≤ cap) := by
  exact Proofs.retained_block_root_exact sites root rootPos retained full covers pos cap

theorem block_profile_cap {S Θ J : Type*} [Fintype J]
    (blocks : J → Finset S) (ell : S → Θ → ℝ) (θ : Θ)
    (positive : ∀ s, 0 ≤ ell s θ) (caps : J → ℝ)
    (valid : ∀ j, siteLikelihood (blocks j) ell θ ≤ caps j) :
    (∏ j, siteLikelihood (blocks j) ell θ) ≤ ∏ j, caps j := by
  exact Proofs.block_profile_cap blocks ell θ positive caps valid

theorem merge_two_blocks {S Θ : Type*} [DecidableEq S]
    (A B : Finset S) (disjoint : Disjoint A B) (ell : S → Θ → ℝ)
    (C : Set Θ) (boundA boundB : ℝ)
    (positive : ∀ θ ∈ C, ∀ s, 0 ≤ ell s θ)
    (leftValid : ∀ θ ∈ C, siteLikelihood A ell θ ≤ boundA)
    (rightValid : ∀ θ ∈ C, siteLikelihood B ell θ ≤ boundB) :
    ∀ θ ∈ C, siteLikelihood (A ∪ B) ell θ ≤ boundA * boundB := by
  exact Proofs.merge_two_blocks A B disjoint ell C boundA boundB positive leftValid rightValid

theorem weighted_failures_upper {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℝ) (massPos : ∀ x, 0 ≤ mass x) (massOne : (∑ x, mass x) = 1)
    (fails : I → Ω → Prop) (weight : I → ℝ) (wPos : ∀ i, 0 ≤ weight i)
    (upper : I → I → ℝ) (pairCap : ∀ i j, pairMass mass fails i j ≤ upper i j)
    (denomPos : 0 < cappedMoment weight upper) :
    fullSuccess mass fails ≤ 1 -
      (∑ i, weight i * pairMass mass fails i i)^2 / cappedMoment weight upper := by
  exact Proofs.weighted_failures_upper mass massPos massOne fails weight wPos upper pairCap denomPos

theorem odd_resolving_edge_upper (d : ℕ) (large : 3 ≤ d)
    (marked : Finset ℕ) (subset : marked ⊆ Finset.range d) (even : Even marked.card)
    (t : Core) (ports : HasPorts d t) :
    OddResolvingEdges marked t ≤ MaximumOdd d marked.card := by
  exact Proofs.odd_resolving_edge_upper d large marked subset even t ports

theorem compact_likelihood_lipschitz {S E : Type*} [Fintype E]
    (sites : Finset S) (ell : S → (E → ℝ) → ℝ) (θ η : E → ℝ)
    (rate : ℝ)
    (rangeT : ∀ s ∈ sites, 0 ≤ ell s θ ∧ ell s θ ≤ 1)
    (rangeH : ∀ s ∈ sites, 0 ≤ ell s η ∧ ell s η ≤ 1)
    (perSite : ∀ s ∈ sites, |ell s θ - ell s η| ≤ rate * (∑ e, |θ e - η e|)) :
    |siteLikelihood sites ell θ - siteLikelihood sites ell η| ≤
      (sites.card : ℝ) * rate * (∑ e, |θ e - η e|) := by
  exact Proofs.compact_likelihood_lipschitz sites ell θ η rate rangeT rangeH perSite

theorem grid_likelihood_cap {S E : Type*} [Fintype E]
    (sites : Finset S) (ell : S → (E → ℝ) → ℝ)
    (theta : E → ℝ) (grid : Set (E → ℝ)) (rate radius upper : ℝ)
    (ratePos : 0 ≤ rate)
    (near : ∃ g ∈ grid, ∀ e, |theta e - g e| ≤ radius)
    (rangeTheta : ∀ s ∈ sites, 0 ≤ ell s theta ∧ ell s theta ≤ 1)
    (rangeGrid : ∀ g ∈ grid, ∀ s ∈ sites, 0 ≤ ell s g ∧ ell s g ≤ 1)
    (perSite : ∀ g ∈ grid, ∀ s ∈ sites,
      |ell s theta - ell s g| ≤ rate * (∑ e, |theta e - g e|))
    (cap : ∀ g ∈ grid, siteLikelihood sites ell g ≤ upper) :
    siteLikelihood sites ell theta ≤ upper + (sites.card : ℝ) * rate * (Fintype.card E : ℝ) * radius := by
  exact Proofs.grid_likelihood_cap sites ell theta grid rate radius upper ratePos near rangeTheta rangeGrid perSite cap

theorem incumbent_frontier_certificate {Θ : Type*}
    (feasible : Set Θ) (L : Θ → ℝ) (incumbent : Θ) (_inside : incumbent ∈ feasible)
    (frontier : Set (Set Θ)) (upper : ℝ)
    (cover : ∀ θ ∈ feasible, L incumbent < L θ → ∃ box ∈ frontier, θ ∈ box)
    (cap : ∀ box ∈ frontier, ∀ θ ∈ box, L θ ≤ upper) :
    ∀ θ ∈ feasible, L θ ≤ max (L incumbent) upper := by
  exact Proofs.incumbent_frontier_certificate feasible L incumbent _inside frontier upper cover cap

theorem local_optima_under_radius {Θ : Type*} (score : Θ → ℝ)
    (small large : Θ → Set Θ) (nested : ∀ θ, small θ ⊆ large θ) (θ : Θ)
    (locallyBest : LocalOptimum score large θ) :
    LocalOptimum score small θ := by
  exact Proofs.local_optima_under_radius score small large nested θ locallyBest

end SnapBounds
