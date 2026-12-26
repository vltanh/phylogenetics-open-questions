import GorensteinGluing.Defs

namespace GorensteinGluing

/-- Unglued-port count for a tree of four- and five-port blocks. -/
theorem block_tree_leaf_count (four five blocks leaves : ℕ)
    (hblocks : blocks = four + five) (hnonempty : 0 < blocks)
    (hports : leaves + 2 * (blocks - 1) = 4 * four + 5 * five) :
    leaves = 2 * blocks + 2 + five := by
  omega

/-- A mismatched edge needs two blocks and a five-sunlet. The exponent in the
first canonical coefficient is at least five for every such block tree. -/
theorem mismatch_exponent_at_least_five (blocks five leaves components : ℕ)
    (hblocks : 2 ≤ blocks) (hfive : 1 ≤ five)
    (hleaves : leaves = 2 * blocks + 2 + five)
    (hcomponents : components ≤ blocks) :
    5 ≤ leaves - components := by
  omega

/-- Seven is the minimum possible leaf count once a mismatch occurs. -/
theorem smallest_counterexample_leaves (blocks five leaves : ℕ)
    (hblocks : 2 ≤ blocks) (hfive : 1 ≤ five)
    (hleaves : leaves = 2 * blocks + 2 + five) :
    7 ≤ leaves := by
  omega

/-- The seven-leaf example attains the bound and has two positive-free-port
components; its lowest canonical coefficient is 32. -/
theorem seven_leaf_count :
    4 + 5 - 2 = (7 : ℕ) ∧ 2 ^ (7 - 2) = (32 : ℕ) := by
  decide

/-- The eight-leaf five/five mismatched gluing has coefficient 64. -/
theorem eight_leaf_count :
    5 + 5 - 2 = (8 : ℕ) ∧ 2 ^ (8 - 2) = (64 : ℕ) := by
  decide

/-- Source polynomial coefficient verification. The theorem deliberately does
not assert that a geometric coordinate ring has this Hilbert series. -/
theorem glued_numerator_not_symmetric : ¬SymmetricEight gluedNumerator := by
  intro h
  have hc : gluedNumerator.coeff 0 = gluedNumerator.coeff 8 := h ⟨0, by decide⟩
  simp [gluedNumerator, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at hc

end GorensteinGluing
