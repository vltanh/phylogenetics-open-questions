module

public import GallCoverage.WingDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

/-- Port-labelled simple components at a fixed level bound. The view
indexed by j is the ordinary record obtained by removing port j. -/
structure SimpleTable where
  graph : ℕ → Type*
  view : ℕ → Type*
  catalogue : ∀ n, Finset (graph n)
  deletion : ∀ n, graph n → Fin n → view n

namespace SimpleTable

def collision (t : SimpleTable) (m : ℕ) : Prop :=
  ∃ x ∈ t.catalogue m, ∃ y ∈ t.catalogue m, x ≠ y ∧
    ∀ i, t.deletion m x i = t.deletion m y i

noncomputable def orders (t : SimpleTable) (n k : ℕ) : Finset ℕ := by
  classical exact insert 3 ((range (n+1)).filter fun m =>
    4 ≤ m ∧ m ≤ k+1 ∧ m ≤ max 4 k ∧ t.collision m)

noncomputable def threshold (t : SimpleTable) (n k : ℕ) :=
  (t.orders n k).sup id

end SimpleTable

end GallCoverageDraft
