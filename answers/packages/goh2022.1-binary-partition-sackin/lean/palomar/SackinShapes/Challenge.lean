module

public import SackinShapes.Defs

public section

namespace SackinShapes

open scoped BigOperators

theorem leaves_positive (t : Shape) : 0 < t.leaves := by
  sorry

theorem height_lt_leaves (t : Shape) : t.height < t.leaves := by
  sorry

theorem canonical_idempotent (t : Shape) : t.canonical.canonical = t.canonical := by
  sorry

theorem height_enumeration (k : ℕ) (t : Shape) :
    t ∈ treesThroughHeight k ↔ t.canonical = t ∧ t.height ≤ k := by
  sorry

theorem shapes_exact (n : ℕ) (t : Shape) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := by
  sorry

theorem depth_support (t : Shape) (d : ℕ) (large : t.height < d) :
    atDepth t d = 0 := by
  sorry

theorem leaf_histogram_count (t : Shape) (bound : ℕ) (large : t.height < bound) :
    (∑ d ∈ Finset.range bound, atDepth t d) = t.leaves := by
  sorry

theorem leaf_histogram_moment (t : Shape) (bound : ℕ) (large : t.height < bound) :
    (∑ d ∈ Finset.range bound, d * atDepth t d) = t.sackin := by
  sorry

theorem total_from_profile (n : ℕ) :
    (∑ d ∈ Finset.range n, d * actualProfile n d) = actualTotal n := by
  sorry

theorem parameter_step (h : ℕ → ℤ) (m : ℕ → ℕ) (i : ℕ) :
    parameter h m (i + 1) = h (i + 1) + parameter h m i / 2 + m i := by
  sorry

end SackinShapes
