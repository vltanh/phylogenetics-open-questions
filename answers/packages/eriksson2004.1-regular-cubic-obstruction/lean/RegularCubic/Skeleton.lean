module

public import RegularCubic.Model

@[expose] public section

namespace RegularCubic

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem binary_skeleton_minima :
    (∀ S : Finset (Fin 9), skeletonClosed binarySkeleton S →
      binaryMinimum S.card ≤ skeletonCost binarySkeleton S) ∧
    (∀ k : Fin 10, ∃ S : Finset (Fin 9), S.card = k.val ∧
      skeletonClosed binarySkeleton S ∧ skeletonCost binarySkeleton S = binaryMinimum k.val) := by
  unfold skeletonClosed
  decide

theorem regular_skeleton_minima :
    (∀ S : Finset (Fin 5), skeletonClosed regularSkeleton S →
      regularMinimum S.card ≤ skeletonCost regularSkeleton S) ∧
    (∀ k : Fin 6, ∃ S : Finset (Fin 5), S.card = k.val ∧
      skeletonClosed regularSkeleton S ∧ skeletonCost regularSkeleton S = regularMinimum k.val) := by
  unfold skeletonClosed
  decide

end RegularCubic
