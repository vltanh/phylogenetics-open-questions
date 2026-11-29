import DrMLFlow

set_option autoImplicit false

open DrMLFlow

namespace DrMLFlowChallenge

theorem source_interval_equivalence {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    (hΣ : I.ValidSpecs Σ) (f : Fin n → Path) :
    I.Reconciles Σ f ↔ I.Relaxed Σ f ∧ I.Ordered f := by
  exact I.source_interval_equivalence hΣ f

theorem count_preserving_uncrossing {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    (hΣ : I.ValidSpecs Σ) {f : Fin n → Path} (hf : I.Relaxed Σ f) :
    ∃ h, I.Reconciles Σ h ∧ I.SameCounts Σ h f := by
  exact I.interval_assignment_uncrossing hΣ hf

theorem exact_count_feasibility {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    (hΣ : I.ValidSpecs Σ) (c : Path → ℕ) :
    I.HasReconciliationCounts Σ c ↔ I.HasIntervalCounts Σ c := by
  exact I.exact_count_feasibility hΣ c

theorem objective_value_transfer {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    (hΣ : I.ValidSpecs Σ) {R : Type*} (objective : (Path → ℕ) → R)
    {f : Fin n → Path} (hf : I.Relaxed Σ f) :
    ∃ h, I.Reconciles Σ h ∧ I.Score Σ objective h = I.Score Σ objective f := by
  exact I.objective_value_preserved hΣ objective hf

theorem fixed_event_optimum {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    (hΣ : I.ValidSpecs Σ) {R : Type*} [Preorder R] (objective : (Path → ℕ) → R)
    {f : Fin n → Path} (hf : I.AttainsRelaxedMaximum Σ objective f) :
    ∃ h, I.AttainsReconciliationMaximum Σ objective h ∧
      I.Score Σ objective h = I.Score Σ objective f := by
  exact I.fixed_event_optimum hΣ objective hf

theorem inversion_potential_decrease {n : ℕ} (I : Input n) {Σ : Finset (Fin n)}
    {f : Fin n → Path} (hf : I.Relaxed Σ f) {u v : Fin n}
    (huv : I.Anc u v) (hinv : ¬Prefix (f u) (f v)) :
    I.potential (Input.swapped f u v) < I.potential f := by
  exact I.inversion_lowers_potential hf huv hinv

theorem prefix_slots_dominate (q : ℕ → ℚ) (hq : Antitone q) (hpos : ∀ i, 0 ≤ q i)
    {d : ℕ} (slot : Fin d → ℕ) (hs : StrictMono slot) :
    (∏ i : Fin d, q (slot i)) ≤ ratioProduct q d := by
  exact DrMLFlow.prefix_slots_dominate q hq hpos slot hs

theorem poisson_weights (theta : ℚ) (htheta : 0 ≤ theta) :
    Antitone (poissonRatio theta) ∧
      ∀ d, ratioProduct (poissonRatio theta) d = theta ^ d / (d.factorial : ℚ) := by
  exact ⟨poisson_ratios_antitone theta htheta, poisson_ratio_product theta⟩

theorem residual_cycle_certificate {V : Type*} (C : ResidualCertificate V) (path : ℕ → V)
    (length : ℕ) (hwalk : IsResidualWalk C path length) (hclosed : path length = path 0) :
    WalkGain C path length ≤ 1 := by
  exact residual_cycle_bound C path length hwalk hclosed

end DrMLFlowChallenge
