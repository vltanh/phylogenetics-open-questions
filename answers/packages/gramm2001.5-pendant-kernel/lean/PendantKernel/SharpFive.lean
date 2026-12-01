module
public import PendantKernel.ListEnumeration
public import PendantKernel.SelectorTrees
@[expose] public section
namespace PendantKernel

def sharpFiveTable (q : Finset Nat) : Finset Nat :=
  if q = {0,1,2,3} then {0,1}
  else if q = {0,1,2,4} then {0,4}
  else if q = {0,1,3,4} then {0,4}
  else if q = {0,2,3,4} then {2,4} else {1,4}

def sharpPrivate (T : Tree) : Nat :=
  ([{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}] : List (Finset Nat)).map
    (quartetError sharpFiveTable T) |>.sum

theorem sharpFive_wellFormed : wellFormed (Finset.range 5) sharpFiveTable := by
  unfold wellFormed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Exhaustive certificate over every ordered rooted binary tree on the five taxa. -/
theorem sharpPrivate_certificate : ∀ T ∈ treeList [0,1,2,3,4] 4, 1 ≤ sharpPrivate T := by
  decide +kernel

end PendantKernel
