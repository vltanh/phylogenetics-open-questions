module

public import MultifurcatingDTL.Defs

public noncomputable section

open Finset
open scoped BigOperators

namespace MultifurcatingDTL

variable {G B Taxon : Type} [DecidableEq G] [DecidableEq B] [DecidableEq Taxon]

omit [DecidableEq Taxon] in
theorem shortcuts_same_slice (m : Model G B Taxon) (exitValue : B → Score) (x : B) :
    movePathCost (contemporary m) (m.transfer + m.loss) exitValue x =
      min (exitValue x) (((m.transfer + m.loss : ℕ) : Score) +
        sInf {s | ∃ y, contemporary m x y ∧ s = exitValue y}) := by
  sorry

omit [DecidableEq B] in
theorem binary_species_boundary (profile : B → Finset G → Score) (loss : ℕ)
    {i j : G} {x y : B} (differentChildren : i ≠ j) (_differentDaughters : x ≠ y) :
    daughterPrefix profile loss [x, y] {i, j} =
      min (min (profile x {i, j} + (loss : Score)) (profile y {i, j} + (loss : Score)))
          (min (profile x {i} + profile y {j}) (profile x {j} + profile y {i})) := by
  sorry

theorem subset_operation_count (full : Finset G) :
    ∑ a ∈ full.powerset, a.powerset.card = 3 ^ full.card := by
  sorry

theorem cheapest_attained (costs : ℕ → Prop) (existsCost : ∃ n, costs n) :
    ∃ p, costs p ∧ cheapest costs = (p : Score) ∧ ∀ n, costs n → p ≤ n := by
  sorry

theorem cheapest_infeasible (costs : ℕ → Prop) :
    cheapest costs = ⊤ ↔ ¬∃ n, costs n := by
  sorry

end MultifurcatingDTL
