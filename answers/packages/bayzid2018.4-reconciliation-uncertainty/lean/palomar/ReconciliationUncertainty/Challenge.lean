module

public import ReconciliationUncertainty.Defs

@[expose] public section

namespace ReconciliationUncertaintyChallenge

open ReconciliationUncertainty

open ReconciliationUncertainty.Tree

/-- Theorem 1: the species split expression equals direct expected LCA cost. -/
theorem expected_factorization {α β : Type} [DecidableEq β] (P : Law α) (σ : α → β)
    (S : ReconciliationUncertainty.Tree β) (hα : ∀ p ∈ P, (leaves p.2).Nodup)
    (hS : (leaves S).Nodup) (hcover : ∀ p ∈ P, support (project σ p.2) ⊆ support S)
    (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      expectedCost (P.map fun p => (p.1, project σ p.2)) stem d l S := by
  sorry

/-- Theorem 1: event localization across a full species-tree split. -/
theorem local_event_counts {α : Type} [DecidableEq α] (P : Law α)
    (S : ReconciliationUncertainty.Tree α) (hS : (leaves S).Nodup)
    (hcover : ∀ p ∈ P, support p.2 ⊆ support S)
    (X Y : Finset α) (split : (X, Y) ∈ localSplits S) (stem : Bool) :
    avg P (fun G => directCrossings G X stem) = exposure P stem X ∧
    avg P (fun G => directCrossings G Y stem) = exposure P stem Y ∧
    avg P (fun G => (directSpecAt S G (X ∪ Y) : ℝ)) = speciations P X Y ∧
    avg P (fun G => (directDupAt S G (X ∪ Y) : ℝ)) =
      internalWithin P (X ∪ Y) - internalWithin P X - internalWithin P Y - speciations P X Y := by
  sorry

/-- Theorem 2: a split-compatible subtree optimum is obtained by merging child optima. -/
theorem merge_optima {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (allow : Finset α → Finset α → Prop) (X Y : Finset α)
    (a b : ReconciliationUncertainty.Tree α) (ha : admissible allow X a) (hb : admissible allow Y b)
    (hdisjoint : Disjoint X Y) (hallow : allow X Y)
    (optimalA : ∀ t, admissible allow X t → expectedCost P stem d l a ≤ expectedCost P stem d l t)
    (optimalB : ∀ t, admissible allow Y t → expectedCost P stem d l b ≤ expectedCost P stem d l t) :
    admissible allow (X ∪ Y) (node a b) ∧
    (∀ u v, admissible allow X u → admissible allow Y v →
      expectedCost P stem d l (node a b) ≤ expectedCost P stem d l (node u v)) := by
  sorry

/-- Theorem 3: descending CCD flow preserves empirical clade masses. -/
theorem conditional_marginals {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (norm : (P.map Prod.fst).sum = 1)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (C : Finset α) (hC : C.Nonempty) :
    cladeFlow P (Fintype.card α) C = cladeMass P C := by
  sorry

/-- Theorem 3: split marginals preserve the copy-pair orthology posterior. -/
theorem preserves_orthology {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : ReconciliationUncertainty.Tree β) (P Q : Law α)
    (pValid : validCopies S P σ) (qValid : validCopies S Q σ)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (x y : α) (different : x ≠ y) :
    orthology σ S P x y = orthology σ S Q x y := by
  sorry

/-- Theorem 4: the three posterior laws agree on split masses and means but differ in variance. -/
theorem cost_variance_example :
    (∀ A B, splitMass correlated A B = splitMass anticorrelated A B ∧
      splitMass correlated A B = splitMass independent A B) ∧
    avg correlated (fun G => directCost host G false 1 1) = 4 ∧
    avg anticorrelated (fun G => directCost host G false 1 1) = 4 ∧
    avg independent (fun G => directCost host G false 1 1) = 4 ∧
    variance correlated = 16 ∧ variance anticorrelated = 0 ∧ variance independent = 8 := by
  sorry

end ReconciliationUncertaintyChallenge
