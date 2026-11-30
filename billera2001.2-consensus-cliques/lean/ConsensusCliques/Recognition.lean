import Mathlib

/-!
The graph condition is expressed as an explicit partition into cliques.
An arbitrary finite graph is a cluster graph iff it is induced-P3-free;
the second direction is proved in the manuscript and checked independently.
-/

namespace ConsensusCliques

def GroupConflict {σ κ : Type*} (group : σ → κ) (s t : σ) : Prop :=
  s ≠ t ∧ group s = group t

/-- Every forbidden pair is contained within one incompatibility component. -/
theorem group_conflict_same {σ κ : Type*} (group : σ → κ) (s t : σ)
    (h : GroupConflict group s t) : group s = group t := by
  exact h.2

/-- A clustered graph cannot contain an induced three-vertex path. -/
theorem grouped_no_P3 {σ κ : Type*} (group : σ → κ) (a b c : σ)
    (hab : GroupConflict group a b) (hbc : GroupConflict group b c)
    (hac : a ≠ c) : GroupConflict group a c := by
  exact ⟨hac, hab.2.trans hbc.2⟩

/-- A compatible support contains at most one positive split per clique. -/
theorem admissible_unique_in_group {σ κ : Type*} (group : σ → κ)
    (C : Set σ) (hcompat : ∀ s ∈ C, ∀ t ∈ C, ¬ GroupConflict group s t)
    (s t : σ) (hs : s ∈ C) (ht : t ∈ C)
    (hgroup : group s = group t) : s = t := by
  by_contra hne
  exact hcompat s hs t ht ⟨hne, hgroup⟩

/-- Independently chosen alternatives from different components are compatible. -/
theorem different_groups_compatible {σ κ : Type*} (group : σ → κ)
    (s t : σ) (h : group s ≠ group t) : ¬ GroupConflict group s t := by
  intro hc
  exact h hc.2

end ConsensusCliques
