import RadiusNonuniqueness.Finite.Swap0
import RadiusNonuniqueness.Finite.RelabelAction

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RadiusNonuniqueness

/-- Topology closure and coefficient covariance, with no reconstruction promise. -/
private def RelabelSymmetry (π : Equiv.Perm Taxon) : Prop :=
  ∀ t : TreeId, ∃ u : TreeId,
    relabelTopology π (topology t) = topology u ∧
      ∀ p : Coord, mixture u (π p.1, π p.2) = mixture t p

private theorem symmetry_one : RelabelSymmetry 1 := by
  intro t
  refine ⟨t, ?_, ?_⟩
  · fin_cases t <;> decide +kernel
  · intro p
    rfl

private theorem symmetry_mul (π ρ : Equiv.Perm Taxon)
    (hπ : RelabelSymmetry π) (hρ : RelabelSymmetry ρ) :
    RelabelSymmetry (π * ρ) := by
  intro t
  obtain ⟨u, hρtop, hρscore⟩ := hρ t
  obtain ⟨v, hπtop, hπscore⟩ := hπ u
  refine ⟨v, ?_, ?_⟩
  · rw [← relabelTopology_comp, hρtop, hπtop]
  · intro p
    exact (hπscore (ρ p.1, ρ p.2)).trans (hρscore p)

private theorem symmetry_zero_swap (b : Taxon) : RelabelSymmetry (Equiv.swap 0 b) := by
  intro t
  exact ⟨swappedTree 0 b t, swap_topology_0 b t, swap_covariance_0 b t⟩

private theorem symmetry_swap (a b : Taxon) (hab : a ≠ b) :
    RelabelSymmetry (Equiv.swap a b) := by
  by_cases ha : a = 0
  · subst a
    exact symmetry_zero_swap b
  by_cases hb : b = 0
  · subst b
    rw [Equiv.swap_comm a 0]
    exact symmetry_zero_swap a
  have hswap := Equiv.swap_mul_swap_mul_swap (x := b) (y := (0 : Taxon)) (z := a)
    hb (Ne.symm hab)
  rw [Equiv.swap_comm b 0] at hswap
  rw [← hswap]
  exact symmetry_mul _ _ (symmetry_mul _ _ (symmetry_zero_swap a) (symmetry_zero_swap b))
    (symmetry_zero_swap a)

theorem permutation_invariance : PermutationInvariant := by
  have all_symmetries : ∀ π : Equiv.Perm Taxon, RelabelSymmetry π := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact symmetry_one
    | swap_mul π a b hab ih =>
        exact symmetry_mul _ _ (symmetry_swap a b hab) ih
  intro π t p
  obtain ⟨u, htop, hscore⟩ := all_symmetries π t
  rw [htop]
  exact hscore p

end RadiusNonuniqueness
