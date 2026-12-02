module

public import StructurePair.Model

@[expose] public section

open scoped BigOperators

namespace StructurePairChallenge

open StructurePair

variable {C Ω : Type*} [Fintype C] [DecidableEq C] [Fintype Ω]

theorem match_total (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hπ : (∑ a, π a) = 1) (hL : ∀ a, ∑ x, left a x = 1)
    (hR : ∀ a, ∑ x, right a x = 1) :
    (∑ x, ∑ y, matchEmission π left right x y) = 1 := by
  sorry

theorem match_marginal (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hL : ∀ x, singleEmission π left x = π x) (hR : ∀ a, ∑ y, right a y = 1)
    (x : Ω) :
    (∑ y, matchEmission π left right x y) = π x := by
  sorry

theorem forward_reset (ρ : ℝ) (w v : C → ℝ) (d : C) :
    forwardDense ρ w v d = forwardReset ρ w v d := by
  sorry

theorem backward_reset (ρ : ℝ) (w u : C → ℝ) (c : C) :
    backwardDense ρ w u c = backwardReset ρ w u c := by
  sorry

theorem viterbi_reset [Nonempty C] (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (w v : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ c, 0 ≤ v c) (d : C) :
    (Finset.univ.sup' Finset.univ_nonempty fun c => v c * resetMatrix ρ w c d) =
      max ((1 - ρ + ρ * w d) * v d)
        (ρ * w d * Finset.univ.sup' Finset.univ_nonempty v) := by
  sorry

theorem grid_equivalent (S : Stage C) (fuel i j : ℕ) (f : Move) (d : C) :
    grid forwardReset S fuel i j f d = grid forwardDense S fuel i j f d := by
  sorry

theorem path_sum_exact (S : Stage C) (m n : ℕ) :
    alignmentMass S m n = explicitMass S m n := by
  sorry

end StructurePairChallenge
