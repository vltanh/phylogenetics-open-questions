module

public import Bicomb.RootClassification
public import GroupElimination.PairClassification

@[expose] public noncomputable section

namespace Bicomb

def Kernel (p : Law) (W : GroupElimination.Weights) : Prop :=
  HasChildren p p (GroupElimination.split W)

def Grounded (p : Law) : Prop :=
  (∀ i : ℕ, p {i} {{i}} = 1) ∧ ∀ x h, ¬ Binary x h → p x h = 0

/-- Relations through sample size N when the child law follows kernel W. -/
structure ChildRule (W : GroupElimination.Weights) (v : ℕ → ℕ → ℝ) (N : ℕ) : Prop where
  base : v 1 1 = 1
  nonneg : ∀ i j : ℕ, 0 < i → 0 < j → 0 ≤ v i j
  symm : ∀ i j : ℕ, 0 < i → 0 < j → v i j = v j i
  down : ∀ i j : ℕ, 0 < i → 0 < j → i+j < N → v i j =
    v (i+1) j + v i (j+1) + v 1 (i+j) * GroupElimination.split W i j
  pair : ∀ s : ℕ, 2 ≤ s → s+2 ≤ N → ∃ z : ℝ, ∀ i j : ℕ, 0 < i → 0 < j → i+j = s →
    v (i+2) j * GroupElimination.clade W 2 i +
    v i (j+2) * GroupElimination.clade W 2 j +
    v 2 (i+j) * GroupElimination.split W i j = z * v i j

end Bicomb
