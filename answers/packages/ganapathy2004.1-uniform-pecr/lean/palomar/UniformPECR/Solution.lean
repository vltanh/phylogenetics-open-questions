import UniformPECR.Defs

open UniformPECR
open scoped BigOperators

namespace UniformPECRChallenge

theorem refinement_envelope (k l : ℕ) :
    refinementCount k * refinementCount l ≤ refinementCount (k + l) := by
  sorry

theorem commuting_output_mass (m r : ℕ) (total : ℚ) (ht : 0 < total) (hr : r ≤ m) :
    (commutingWeight m r : ℚ) / total /
      (m.choose r : ℚ) / (2^r : ℚ) = 1 / total := by
  sorry

theorem interacting_output_mass (m a r marks resolutions : ℕ) (total : ℚ)
    (ht : 0 < total) (hr : 2 ≤ r) (hm : r ≤ m) (ha : 0 < a)
    (hmarks : 0 < marks) (hres : 0 < resolutions) :
    (interactingWeight m a r : ℚ) / total *
      ((marks : ℚ) / ((a : ℚ) * ((m - 2).choose (r - 2) : ℚ))) /
      (resolutions : ℚ) *
      ((resolutions : ℚ) / ((marks : ℚ) * (refinementCount r : ℚ))) = 1 / total := by
  sorry

theorem condition_on_acceptance {T : Type*} [Fintype T] (W : ℚ)
    (hW : 0 < W) (hsize : 0 < Fintype.card T)
    (mass : T → ℚ) (hMass : ∀ t, mass t = 1 / W) (t : T) :
    mass t / (∑ u : T, mass u) = 1 / (Fintype.card T : ℚ) := by
  sorry

theorem attempts_upper_bound {R : Type*} [Fintype R]
    (commuting interacting : R → ℚ) (Z bound : ℚ) (hZ : 0 < Z)
    (hLower : (∑ r : R, commuting r) ≤ Z)
    (hBound : 0 ≤ bound)
    (hWeight : ∀ r, interacting r ≤ bound * commuting r) :
    ((∑ r : R, commuting r) + ∑ r : R, interacting r) / Z ≤ 1 + bound := by
  sorry

end UniformPECRChallenge
