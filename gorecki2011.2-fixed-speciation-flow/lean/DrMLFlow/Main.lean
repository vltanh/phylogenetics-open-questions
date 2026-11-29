import DrMLFlow.Uncrossing

set_option autoImplicit false

namespace DrMLFlow.Input

variable {n : ℕ} (I : Input n)

/-- Every feasible interval assignment has a genuine DLS reconciliation with
exactly the same duplication count at every species vertex. -/
theorem interval_assignment_uncrossing {Σ : Finset (Fin n)} (hΣ : I.ValidSpecs Σ)
    {f : Fin n → Path} (hf : I.Relaxed Σ f) :
    ∃ h, I.Reconciles Σ h ∧ I.SameCounts Σ h f := by
  classical
  let P : ℕ → Prop := fun k => ∃ h, I.Relaxed Σ h ∧ I.SameCounts Σ h f ∧ I.potential h = k
  have hex : ∃ k, P k := ⟨I.potential f, f, hf, fun _ => rfl, rfl⟩
  obtain ⟨h, hh, hc, hp⟩ := Nat.find_spec hex
  have ho : I.Ordered h := by
    intro u v huv
    by_contra hinv
    have hr := I.inversion_swap_relaxed hh huv hinv
    obtain ⟨hu, hv, _, _, _⟩ := I.inversion_facts hh huv hinv
    have hsame : I.SameCounts Σ (swapped h u v) f := by
      intro s
      exact (I.swap_preserves_counts h hu hv s).trans (hc s)
    have hP : P (I.potential (swapped h u v)) := ⟨swapped h u v, hr, hsame, rfl⟩
    have hmin := Nat.find_min' hex hP
    have hdrop := I.inversion_lowers_potential hh huv hinv
    omega
  exact ⟨h, I.relaxed_ordered_reconciles hΣ hh ho, hc⟩

theorem exact_count_feasibility {Σ : Finset (Fin n)} (hΣ : I.ValidSpecs Σ)
    (c : Path → ℕ) : I.HasReconciliationCounts Σ c ↔ I.HasIntervalCounts Σ c := by
  constructor
  · rintro ⟨f, hf, hc⟩
    exact ⟨f, I.reconciles_relaxed hΣ hf, hc⟩
  · rintro ⟨f, hf, hc⟩
    obtain ⟨h, hh, heq⟩ := I.interval_assignment_uncrossing hΣ hf
    refine ⟨h, hh, ?_⟩
    exact (funext heq).trans hc

theorem objective_value_preserved {Σ : Finset (Fin n)} (hΣ : I.ValidSpecs Σ)
    {R : Type*} (objective : (Path → ℕ) → R) {f : Fin n → Path}
    (hf : I.Relaxed Σ f) :
    ∃ h, I.Reconciles Σ h ∧ I.Score Σ objective h = I.Score Σ objective f := by
  obtain ⟨h, hh, heq⟩ := I.interval_assignment_uncrossing hΣ hf
  exact ⟨h, hh, congrArg objective (funext heq)⟩

theorem fixed_event_optimum {Σ : Finset (Fin n)} (hΣ : I.ValidSpecs Σ)
    {R : Type*} [Preorder R] (objective : (Path → ℕ) → R) {f : Fin n → Path}
    (hf : I.AttainsRelaxedMaximum Σ objective f) :
    ∃ h, I.AttainsReconciliationMaximum Σ objective h ∧
      I.Score Σ objective h = I.Score Σ objective f := by
  obtain ⟨h, hh, heq⟩ := I.objective_value_preserved hΣ objective hf.1
  refine ⟨h, ⟨hh, ?_⟩, heq⟩
  intro g hg
  rw [heq]
  exact hf.2 g (I.reconciles_relaxed hΣ hg)

end DrMLFlow.Input
