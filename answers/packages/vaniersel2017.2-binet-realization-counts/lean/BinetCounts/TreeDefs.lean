module

public import BinetCounts.FibreDefs

@[expose] public section
namespace BinetCounts

open Finset

def treeMultiplicity : ℕ → ℕ
  | 0 => 1
  | k+1 => treeMultiplicity k * (2*k+1)

def orderedOn (n : ℕ) (t : BTree ℕ) : Prop :=
  t.Ordered ∧ t.frontier.Nodup ∧ (∀ a, a ∈ t.frontier ↔ a < n)

end BinetCounts
