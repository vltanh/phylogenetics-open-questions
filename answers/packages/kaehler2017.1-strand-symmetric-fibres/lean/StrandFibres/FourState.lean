module

public import StrandFibres.Interior

@[expose] public section

namespace StrandFibres

/-- `lem:collision` A positive DNA vector fails asymmetry precisely at a collision. -/
theorem collision_iff_not_asymmetric (p : DNA → ℝ) (hp : ∀ i, 0 < p i) :
    Collision p ↔ ¬ CompositionallyAsymmetric p := by
  classical
  simp only [Collision, CompositionallyAsymmetric, not_and_or, not_not]
  rw [div_eq_div_iff (ne_of_gt (hp 3)) (ne_of_gt (hp 2)),
    div_eq_div_iff (ne_of_gt (hp 3)) (ne_of_gt (hp 1))]

/-- `lem:collision` Each collision supplies a nontrivial involution commuting with complementation. -/
theorem collision_involution (p : DNA → ℝ) (hc : Collision p) :
    ∃ σ : Equiv.Perm DNA,
      Function.Involutive σ ∧ (∀ i, σ (complement i) = complement (σ i)) ∧
      RatioCompatible complement σ p ∧ (∃ i, σ i ≠ i) := by
  rcases hc with h | h | h | h
  · refine ⟨swapAT, by intro i; fin_cases i <;> decide, by decide, ?_, 0, by decide⟩
    intro i
    fin_cases i <;>
      norm_num [swapAT, complement, Equiv.swap_apply_def] <;> rw [h]
  · refine ⟨swapCG, by intro i; fin_cases i <;> decide, by decide, ?_, 1, by decide⟩
    intro i
    fin_cases i <;>
      norm_num [swapCG, complement, Equiv.swap_apply_def] <;> rw [h]
  · refine ⟨swapParallel, by intro i; fin_cases i <;> decide, by decide, ?_, 0, by decide⟩
    intro i
    fin_cases i <;>
      norm_num [swapParallel, complement, Equiv.swap_apply_def] <;> nlinarith [h]
  · refine ⟨swapCrossed, by intro i; fin_cases i <;> decide, by decide, ?_, 0, by decide⟩
    intro i
    fin_cases i <;>
      norm_num [swapCrossed, complement, Equiv.swap_apply_def] <;> nlinarith [h]


/-- `thm:exception` Every exceptional interior fit has arbitrarily close inequivalent alternatives. -/
theorem exceptional_family (M : Model DNA) (hM : Interior complement M)
    (hc : Collision M.root) :
    ∃ (σ : Equiv.Perm DNA) (m : ℝ),
      Function.Involutive σ ∧ InteriorBudget M m ∧
      (∀ t, SmallParameter m t →
        Interior complement (perturb σ t M) ∧
          ∀ j k, observation (perturb σ t M) j k = observation M j k) ∧
      (∀ s t, SmallParameter m s → SmallParameter m t → s ≠ t →
        ¬ Relabelled (perturb σ t M) (perturb σ s M)) ∧
      (∀ t, SmallParameter m t → ¬ Relabelled (perturb σ t M) M) ∧
      (∀ η, 0 < η → ∃ t, SmallParameter m t ∧ t < η) := by
  rcases collision_involution M.root hc with ⟨σ, hσ, hcomm, hcompat, hmoved⟩
  rcases interior_budget_exists complement M hM with ⟨m, hb⟩
  refine ⟨σ, m, hσ, hb, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact perturb_interior complement σ hσ hcomm M hM hcompat m t hb ht
  · intro s t hs ht hne
    exact perturb_not_relabelled σ hσ hmoved M hM.2.2.2.2.2.1
      s t hs.2.1 ht.2.1 hne
  · intro t ht
    classical
    rintro ⟨ρ, _, hrows, _⟩
    rcases hmoved with ⟨i, hi⟩
    apply mixed_row_not_original σ hM.2.2.2.2.2.1 i hi t
      (ne_of_gt ht.1) (by linarith [ht.2.1]) (ρ i)
    exact hrows i
  · intro η hη
    exact small_parameter_exists m η hb.1 hη

end StrandFibres
