import DrMLFlow.Uncrossing

set_option autoImplicit false

namespace DrMLFlow.Input

variable {n : ℕ} (I : Input n)

/-- Every feasible interval assignment has a genuine DLS reconciliation with
exactly the same duplication count at every species vertex. -/
theorem interval_assignment_uncrossing {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    {f : Fin n → Path} (hf : I.Relaxed specs f) :
    ∃ h, I.Reconciles specs h ∧ I.SameCounts specs h f := by
  classical
  let P : ℕ → Prop := fun k => ∃ h, I.Relaxed specs h ∧ I.SameCounts specs h f ∧ I.potential h = k
  have hex : ∃ k, P k := ⟨I.potential f, f, hf, fun _ => rfl, rfl⟩
  obtain ⟨h, hh, hc, hp⟩ := Nat.find_spec hex
  have ho : I.Ordered h := by
    intro u v huv
    by_contra hinv
    have hr := I.inversion_swap_relaxed hh huv hinv
    obtain ⟨hu, hv, _, _, _⟩ := I.inversion_facts hh huv hinv
    have hsame : I.SameCounts specs (swapped h u v) f := by
      intro s
      exact (I.swap_preserves_counts h hu hv s).trans (hc s)
    have hP : P (I.potential (swapped h u v)) := ⟨swapped h u v, hr, hsame, rfl⟩
    have hmin := Nat.find_min' hex hP
    have hdrop := I.inversion_lowers_potential hh huv hinv
    omega
  exact ⟨h, I.relaxed_ordered_reconciles hSpecs hh ho, hc⟩

theorem exact_count_feasibility {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    (c : Path → ℕ) : I.HasReconciliationCounts specs c ↔ I.HasIntervalCounts specs c := by
  constructor
  · rintro ⟨f, hf, hc⟩
    exact ⟨f, I.reconciles_relaxed hSpecs hf, hc⟩
  · rintro ⟨f, hf, hc⟩
    obtain ⟨h, hh, heq⟩ := I.interval_assignment_uncrossing hSpecs hf
    refine ⟨h, hh, ?_⟩
    exact (funext heq).trans hc

theorem objective_value_preserved {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    {R : Type*} (objective : (Path → ℕ) → R) {f : Fin n → Path}
    (hf : I.Relaxed specs f) :
    ∃ h, I.Reconciles specs h ∧ I.Score specs objective h = I.Score specs objective f := by
  obtain ⟨h, hh, heq⟩ := I.interval_assignment_uncrossing hSpecs hf
  exact ⟨h, hh, congrArg objective (funext heq)⟩

theorem fixed_event_optimum {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    {R : Type*} [Preorder R] (objective : (Path → ℕ) → R) {f : Fin n → Path}
    (hf : I.AttainsRelaxedMaximum specs objective f) :
    ∃ h, I.AttainsReconciliationMaximum specs objective h ∧
      I.Score specs objective h = I.Score specs objective f := by
  obtain ⟨h, hh, heq⟩ := I.objective_value_preserved hSpecs objective hf.1
  refine ⟨h, ⟨hh, ?_⟩, heq⟩
  intro g hg
  rw [heq]
  exact hf.2 g (I.reconciles_relaxed hSpecs hg)

end DrMLFlow.Input
