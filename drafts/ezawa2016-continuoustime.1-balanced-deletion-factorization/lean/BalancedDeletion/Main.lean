module

public import BalancedDeletion.Boundary

@[expose] public section
namespace BalancedDeletion

theorem factorable_nonlocal_family (e : ℝ) (hl : -1 < e) (hu : e < 1)
    (he : e ≠ 0) :
    Nonnegative (cycleRates e) ∧
    IsForwardSolution (cycleRates e) (iidLaw 3) ∧
    ¬ Local (cycleRates e) ∧
    (∀ S i, i ∈ S → outgoing (cycleRates e) (S.erase i) -
      outgoing (cycleRates e) S = -1) ∧
    (∀ t S, iidLaw 3 t S = noEvent 3 t *
      ∏ i ∈ Sᶜ, (iidLaw 3 t (Finset.univ.erase i) / noEvent 3 t)) := by
  exact ⟨cycle_nonnegative e hl.le hu.le, cycle_exact_factorization e,
    cycle_not_local e he, exit_increment _ (cycle_balanced e),
    factorization_from_isolated_histories⟩

end BalancedDeletion
