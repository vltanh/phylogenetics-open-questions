module

public import CircularRadius.Finite.Star4

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

private def RelabelSymmetry (π : Equiv.Perm Taxon) : Prop :=
  ∀ i : SystemId, ∃ j : SystemId,
    system j = relabelSystem π (system i) ∧
    ∀ p : Coord, coefficients j (π p.1, π p.2) = coefficients i p

private theorem symmetry_one : RelabelSymmetry 1 := by
  intro i
  refine ⟨i, ?_, ?_⟩
  · fin_cases i <;> decide +kernel
  · intro p; rfl

private theorem symmetry_star (b : Taxon) : RelabelSymmetry (Equiv.swap 0 b) := by
  intro i
  refine ⟨starIndex b i, ?_, ?_⟩
  · fin_cases b
    · exact (star_certificate_0 i).1
    · exact (star_certificate_1 i).1
    · exact (star_certificate_2 i).1
    · exact (star_certificate_3 i).1
    · exact (star_certificate_4 i).1
  · fin_cases b
    · exact (star_certificate_0 i).2
    · exact (star_certificate_1 i).2
    · exact (star_certificate_2 i).2
    · exact (star_certificate_3 i).2
    · exact (star_certificate_4 i).2

private theorem symmetry_mul (π ρ : Equiv.Perm Taxon)
    (hπ : RelabelSymmetry π) (hρ : RelabelSymmetry ρ) : RelabelSymmetry (π * ρ) := by
  intro i
  obtain ⟨j, hj, hjc⟩ := hρ i
  obtain ⟨k, hk, hkc⟩ := hπ j
  refine ⟨k, ?_, ?_⟩
  · rw [← relabelSystem_comp, ← hj, ← hk]
  · intro p
    exact (hkc (ρ p.1, ρ p.2)).trans (hjc p)

private theorem symmetry_swap (a b : Taxon) (hab : a ≠ b) :
    RelabelSymmetry (Equiv.swap a b) := by
  by_cases ha : a = 0
  · subst a; exact symmetry_star b
  by_cases hb : b = 0
  · subst b; rw [Equiv.swap_comm]; exact symmetry_star a
  have hswap := Equiv.swap_mul_swap_mul_swap (x := b) (y := (0 : Taxon)) (z := a)
    hb (Ne.symm hab)
  rw [Equiv.swap_comm b 0] at hswap
  rw [← hswap]
  exact symmetry_mul _ _ (symmetry_mul _ _ (symmetry_star a) (symmetry_star b)) (symmetry_star a)

theorem relabelling_invariance : RelabellingInvariant coefficients := by
  intro π
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact symmetry_one
  | swap_mul π a b hab ih => exact symmetry_mul _ _ (symmetry_swap a b hab) ih

theorem permutation_closed :
    ∀ (π : Equiv.Perm Taxon) (i : SystemId), ∃ j : SystemId,
      system j = relabelSystem π (system i) := by
  intro π i
  obtain ⟨j, hj, _⟩ := relabelling_invariance π i
  exact ⟨j, hj⟩

end CircularRadius
