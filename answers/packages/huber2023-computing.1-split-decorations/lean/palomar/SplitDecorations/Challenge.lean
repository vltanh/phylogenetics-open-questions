module

public import SplitDecorations.Defs

public section

namespace SplitDecorations

open scoped BigOperators

theorem generator_bounds {degrees : List ℕ} {e r : ℕ} (hd : ∀ d ∈ degrees, 3 ≤ d)
    (hs : degrees.sum = 2 * e) (hr : r + degrees.length = e + 1) :
    degrees.length + 2 ≤ 2 * r ∧ e + 3 ≤ 3 * r := by
  sorry

theorem name_injective {k i j l x y : ℕ}
    (equal : name k i j = name l x y) : k = l ∧ i = x ∧ j = y := by
  sorry

theorem theta_multiplicity (d : ℕ) (ports : d = 3) :
    thetaNumber d = 4 := by
  sorry

theorem branch_factors_at_three :
    factor 3 0 = 1 ∧ factor 3 1 = 1 ∧ factor 3 2 = 4 := by
  sorry

theorem elementary_path_step {n : ℕ} (D : Digraph n) (taxon v child height : ℕ)
    (internal : v ≠ taxon) (oneChild : dchildren D v = {child}) :
    paths D taxon (height + 1) v = paths D taxon height child := by
  sorry

theorem two_taxon_coefficient_even (k : ℕ) :
    coefficient 2 ({{1}} : System) (2 * k) = 1 := by
  sorry

theorem two_taxon_coefficient_odd (k : ℕ) :
    coefficient 2 ({{1}} : System) (2 * k + 1) = 0 := by
  sorry

theorem directed_bridge {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} (hd : rooted D)
    (he : e ∈ D.arcs) (hb : ¬ cutReach D e e.1 e.2) :
    cutReach D e D.root e.1 ∧ ∃ i, cutReach D e e.2 (D.lab i) := by
  sorry

end SplitDecorations
