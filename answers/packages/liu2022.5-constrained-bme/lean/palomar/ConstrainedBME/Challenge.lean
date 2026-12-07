import ConstrainedBME.Defs

open scoped BigOperators ENNReal
open MeasureTheory Finset

namespace ConstrainedBME

variable {n : ℕ}

theorem legal_nni_iff (S T T' : PhyloTree n) (central new : Set (Fin n))
    (feasible : T.Refines S) (disjoint : Disjoint (split central) (split new))
    (replaced : T'.splits = (T.splits \ split central) ∪ split new) :
    T'.Refines S ↔ Disjoint S.splits (split central) := by
  sorry

theorem nni_delta (unchanged ab ac ad bc bd cd : ℚ) :
    (unchanged + (ac + bd)/2 + (ab + cd + ad + bc)/4) -
      (unchanged + (ab + cd)/2 + (ac + bd + ad + bc)/4) =
      (ac + bd - ab - cd)/4 := by
  sorry

theorem relative_step_bound (steps : ℕ) (value : ℕ → ℝ) (ε lower upper : ℝ)
    (εpos : 0 < ε) (εsmall : ε < 1) (hlo : 0 < lower) (init : value 0 ≤ upper)
    (bound : ∀ t ≤ steps, lower ≤ value t)
    (decrease : ∀ t < steps, value (t + 1) < (1 - ε) * value t) :
    (steps : ℝ) ≤ Real.log (upper / lower) / ε := by
  sorry

theorem seeded_consistency_event {Sample Topology : Type} [MeasurableSpace Sample]
    (law : Measure Sample) (truth : Topology) (seed output : Sample → Topology)
    (score : Sample → Topology → ℝ)
    (nonincrease : ∀ s, score s (output s) ≤ score s (seed s)) :
    law {s | output s ≠ truth} ≤
      law {s | seed s ≠ truth} + law {s | ∃ T, T ≠ truth ∧ score s T ≤ score s truth} := by
  sorry

theorem maxcut_cost (G : Edges n) (state : Fin n → Bool) (penalty : ℚ) :
    cutScore G state penalty =
      (n : ℚ) * penalty / 4 + (5 * (G.card : ℚ) - (cutSize G state : ℚ)) / 16 := by
  sorry

theorem bad_port_strictly_improvable (limit other before after : ℚ)
    (nonnegativeBefore : 0 ≤ before) (boundedAfter : after ≤ limit) :
    other + (4 * limit + 1) / 4 + after < other + (4 * limit + 1) / 2 + before := by
  sorry

theorem unordered_mass (w : Fin n → Fin n → ℚ) (symm : ∀ x y, w x y = w y x)
    (zero : ∀ x, w x x = 0) (rows : ∀ x, ∑ y, w x y = 1) :
    (∑ x, ∑ y, if x < y then w x y else 0) = (n : ℚ) / 2 := by
  sorry

theorem affine_bme (T : PhyloTree n) (D : Fin n → Fin n → ℚ) (offset scale : ℚ)
    (normalization : (∑ x : Fin n, ∑ y : Fin n,
      if x < y then (1 : ℚ) / (2 : ℚ) ^ T.internode x y else 0) = n / 2) :
    bme (fun x y => offset + scale * D x y) T =
      offset * n / 2 + scale * bme D T := by
  sorry

theorem orbit_replacement {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G]
    (orbit : G ≃ P) (base : P → ℤ) (g₀ : G) (replacement : ℤ) :
    (∑ g, if g = g₀ then replacement else base (orbit g)) =
      (∑ p, base p) + (replacement - base (orbit g₀)) := by
  sorry

end ConstrainedBME
