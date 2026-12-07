module

public import RegularCubic.Counts
public import RegularCubic.Obstruction
public import RegularCubic.Proof
public import RegularCubic.Ranges
public import RegularCubic.Skeleton
public import RegularCubic.Witnesses

@[expose] public section

namespace RegularCubicChallenge

open RegularCubic

theorem arities :
    WellFormed binaryParents 2 ∧ ∀ d ≥ 3, WellFormed (regularParents d) d := by
  exact RegularCubic.arities

theorem face_characterization {edges : ℕ} (parent : Parents edges) (σ : State edges) :
    column parent σ 1 = 0 ↔ ∀ e, σ e.succ = 1 → σ (parent e) = 1 := by
  exact RegularCubic.face_characterization parent σ

theorem face_child_count {edges : ℕ} (parent : Parents edges) (σ : State edges)
    (hf : column parent σ 1 = 0) :
    column parent σ 3 = (Finset.univ.filter fun e : Fin edges => σ e.succ = 1).card := by
  exact RegularCubic.face_child_count parent σ hf

theorem parent_one_count {edges : ℕ} (parent : Parents edges) (σ : State edges) :
    column parent σ 2 + column parent σ 3 =
      (Finset.univ.filter fun e : Fin edges => σ (parent e) = 1).card := by
  exact RegularCubic.parent_one_count parent σ

theorem binary_skeleton_minima :
    (∀ S : Finset (Fin 9), skeletonClosed binarySkeleton S →
      binaryMinimum S.card ≤ skeletonCost binarySkeleton S) ∧
    (∀ k : Fin 10, ∃ S : Finset (Fin 9), S.card = k.val ∧
      skeletonClosed binarySkeleton S ∧ skeletonCost binarySkeleton S = binaryMinimum k.val) := by
  exact RegularCubic.binary_skeleton_minima

theorem regular_skeleton_minima :
    (∀ S : Finset (Fin 5), skeletonClosed regularSkeleton S →
      regularMinimum S.card ≤ skeletonCost regularSkeleton S) ∧
    (∀ k : Fin 6, ∃ S : Finset (Fin 5), S.card = k.val ∧
      skeletonClosed regularSkeleton S ∧ skeletonCost regularSkeleton S = regularMinimum k.val) := by
  exact RegularCubic.regular_skeleton_minima

theorem binary_face_witnesses :
    faceColumn binaryParents 2 (0, 0) ∧
    faceColumn binaryParents 2 (2, 3) ∧
    faceColumn binaryParents 2 (6, 9) := by
  exact RegularCubic.binary_face_witnesses

theorem ternary_face_witnesses :
    faceColumn (regularParents 3) 3 (0, 0) ∧
    faceColumn (regularParents 3) 3 (3, 8) ∧
    faceColumn (regularParents 3) 3 (4, 9) ∧
    faceColumn (regularParents 3) 3 (5, 15) := by
  exact RegularCubic.ternary_face_witnesses

theorem binary_fiber_from_ranges
    (hColumns : ∀ u, faceColumn binaryParents 2 u ↔ inColumnRange 9 binaryUpper u) :
    cubicFiber binaryParents 2 6 9 =
      {((0, 0), (0, 0), (6, 9)), ((2, 3), (2, 3), (2, 3))} := by
  exact RegularCubic.binary_fiber_from_ranges hColumns

theorem regular_fiber_from_ranges (d : ℕ) (hd : 3 ≤ d)
    (hColumns : ∀ u, faceColumn (regularParents d) d u ↔ inColumnRange 5 (regularUpper d) u) :
    cubicFiber (regularParents d) d 9 (9 * d - 3) =
      {t | t = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
        ∃ r : ℕ, r ≤ 2 ∧ t = ((0, 0), (4, 4*d-3+r), (5, 5*d-r))} := by
  exact RegularCubic.regular_fiber_from_ranges d hd hColumns

theorem toric_obstruction_given_grades {edges : ℕ} (parent : Parents edges)
    (𝕜 : Type*) [Field 𝕜] (target : Fin 4 →₀ ℕ)
    (hiso : ∀ m : State edges →₀ ℕ, exponentDegree m ≤ 2 → ∀ k ≤ 2,
      exponentGrade (columnExponent parent) m = k • target →
        onlyGrade (columnExponent parent) target m ∧ exponentDegree m = k)
    (x y : State edges →₀ ℕ)
    (hsame : exponentGrade (columnExponent parent) x = exponentGrade (columnExponent parent) y)
    (hx : onlyGrade (columnExponent parent) target x)
    (hy : ¬onlyGrade (columnExponent parent) target y) :
    Ideal.span (lowDegree parent 𝕜) ≠ toricIdeal parent 𝕜 := by
  exact RegularCubic.toric_obstruction_given_grades parent 𝕜 target hiso x y hsame hx hy

end RegularCubicChallenge
