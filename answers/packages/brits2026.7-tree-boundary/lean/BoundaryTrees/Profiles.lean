module

public import BoundaryTrees.Blocks

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type}

def Network.profiles (N : Network X) : Finset (X → Character) := by
  classical
  exact univ.biUnion (fun i => univ.image (fun d => d ∘ (N.block i).port))

def connectedPair (r t : X → Character) :=
  ∀ a b, ∃ x, r x ≠ a ∧ t x ≠ b

def visible (N : Network X) (c : N.Core) (r : X → Character) :=
  diverse r ∧ N.score c r ≠ 0

def linked (N : Network X) (c : N.Core) :=
  Relation.ReflTransGen (fun r t => visible N c r ∧ visible N c t ∧ connectedPair r t)

variable [DecidableEq X]

def Network.localSplit (N : Network X) (c : N.Core) (s : Finset X) : Spectrum :=
  fun h => Real.exp (restore (fun d => N.score c (atom s d)) h)

def Network.ratio (N M : Network X) (c : N.Core) (d : M.Core) (s : Finset X) : Spectrum :=
  fun h => M.localSplit d s h / N.localSplit c s h

def Network.passes [Fintype X] (N M : Network X) (D : Law) (c : N.Core) (d : M.Core) :=
  (∀ r ∈ N.profiles ∪ M.profiles, r ≠ 0 → outside (N.free ∪ M.free) r →
    N.score c r = M.score d r) ∧
  ∀ s ∈ N.free ∪ M.free, D.meet N.free M.free s (N.ratio M c d s)

def Network.blind (N : Network X) (s : Finset X) :=
  ∀ i, ∃ x ∈ s, ∃ y ∉ s, (N.block i).port x = (N.block i).port y

def Network.prune (N : Network X) (E : Finset (Finset X)) : Network X where
  free := N.free \ E
  proper _ m := N.proper _ (mem_sdiff.mp m).1
  count := N.count
  block := N.block

end
end BoundaryTrees
