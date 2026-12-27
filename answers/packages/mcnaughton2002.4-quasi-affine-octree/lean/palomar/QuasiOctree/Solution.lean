module

public import QuasiOctree.Main

public section

open scoped BigOperators
open QuasiOctree

namespace QuasiOctreeChallenge

noncomputable section

theorem suffix_attained {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) (hx : boundedOn P T x) :
    ∃ path, completion P T x path ∧ suffix P T x p = cost P T x p path := by
  exact QuasiOctree.suffix_attained P T x p hx

theorem empty_predecessor {k : ℕ} (P : Problem k) (T : Mask k) (x : Coordinate k)
    (p : Mask k) (hx : boundedOn P T x) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    suffix P T x p ≤ suffix P T x ∅ := by
  exact QuasiOctree.empty_predecessor P T x p hx hopen hw

theorem projected_consistency {k : ℕ} (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p a : Mask k)
    (hx : boundedOn P Finset.univ x) (ha : legal P Finset.univ x a)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    suffix P T x (p ∩ T) ≤
      column P T x p a + suffix P T (advance x a) (a ∩ T) := by
  exact QuasiOctree.projected_consistency P T x p a hx ha hopen hw

theorem partition_consistency {k : ℕ} (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p a : Mask k) (hg : pairPartition groups)
    (hx : boundedOn P Finset.univ x) (ha : legal P Finset.univ x a)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    bound P groups x p ≤ column P Finset.univ x p a + bound P groups (advance x a) a := by
  exact QuasiOctree.partition_consistency P groups x p a hg hx ha hopen hw

theorem bound_admissible {k : ℕ} (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (hg : pairPartition groups)
    (hx : boundedOn P Finset.univ x) (hopen : 0 ≤ P.opening)
    (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    bound P groups x p ≤ suffix P Finset.univ x p := by
  exact QuasiOctree.bound_admissible P groups x p hg hx hopen hw

theorem triplet_dominates_pairs {k : ℕ} (P : Problem k) (T : Mask k)
    (x : Coordinate k) (p : Mask k) (hx : boundedOn P T x)
    (hopen : 0 ≤ P.opening) (hw : ∀ i j, i < j → 0 ≤ P.weight i j) :
    (∑ ij ∈ pairs T, suffix P {ij.1, ij.2} x p) ≤ suffix P T x p := by
  exact QuasiOctree.triplet_dominates_pairs P T x p hx hopen hw

theorem terminal_order_preserved {k : ℕ} (P : Problem k) (groups : Finset (Mask k))
    (x : Coordinate k) (p : Mask k) (left right : List (Mask k))
    (hl : completion P Finset.univ x left) (hr : completion P Finset.univ x right) :
    reducedCost P groups x p left ≤ reducedCost P groups x p right ↔
      cost P Finset.univ x p left ≤ cost P Finset.univ x p right := by
  exact QuasiOctree.terminal_order_preserved P groups x p left right hl hr

theorem fresh_suffix_counterexample :
    suffix boundaryInstance Finset.univ ![1, 0] ∅ = 12 ∧
      suffix boundaryInstance Finset.univ ![1, 0] {0} = 7 := by
  exact QuasiOctree.fresh_suffix_counterexample

theorem free_first_counterexample :
    freeFirst boundaryInstance Finset.univ ![1, 0] = 7 ∧
      freeFirst boundaryInstance Finset.univ ![2, 0] = 1 ∧
      column boundaryInstance Finset.univ ![1, 0] {0} {0} = 1 := by
  exact QuasiOctree.free_first_counterexample

theorem dependency_in_block_or_halo (P : Problem 3) (B : Box)
    (x : Coordinate 3) (a : Mask 3)
    (hx : B.contains x) (ha : legal P Finset.univ x a) :
    B.contains (advance x a) ∨ B.halo P (advance x a) := by
  exact QuasiOctree.dependency_in_block_or_halo P B x a hx ha

theorem suffix_bellman (P : Problem 3) (B : Box) :
    BellmanOn P B (suffix P Finset.univ) := by
  exact QuasiOctree.suffix_bellman P B

theorem regeneration_unique (P : Problem 3) (B : Box)
    (first second : Coordinate 3 → Mask 3 → ℝ)
    (hf : BellmanOn P B first) (hs : BellmanOn P B second)
    (hh : ∀ x p, B.halo P x → first x p = second x p) :
    ∀ x p, B.contains x → boundedOn P Finset.univ x → first x p = second x p := by
  exact QuasiOctree.regeneration_unique P B first second hf hs hh

theorem retained_surface_bound (L levels : ℕ) (hL : 1 ≤ L) (hn : levels ≤ L) :
    (∑ j ∈ Finset.range (levels + 1), (extentAt L j + 1) ^ 2) ≤ 36 * L ^ 2 := by
  exact QuasiOctree.retained_surface_bound L levels hL hn

end

end QuasiOctreeChallenge
