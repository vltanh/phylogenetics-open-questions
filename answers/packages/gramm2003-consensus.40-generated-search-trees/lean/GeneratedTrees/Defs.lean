module

public import Mathlib

@[expose] public section

namespace GeneratedTrees

/-- A path of order three may have an edge joining its endpoints. -/
def coversP3 {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a b c : V, a ≠ c → G.Adj a b → G.Adj b c → a ∈ S ∨ b ∈ S ∨ c ∈ S

/-- The four outputs in released graph number 30 of the 3-PVC 1.8107 export. -/
def branches : Finset (Finset (Fin 6)) :=
  {{0}, {1, 2, 3}, {1, 4, 5}, {2, 3, 4, 5}}

def coversStar (s : Finset (Fin 6)) : Prop :=
  ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i ≠ j → i ∈ s ∨ 0 ∈ s ∨ j ∈ s

instance (s : Finset (Fin 6)) : Decidable (coversStar s) := by
  unfold coversStar
  infer_instance

end GeneratedTrees
