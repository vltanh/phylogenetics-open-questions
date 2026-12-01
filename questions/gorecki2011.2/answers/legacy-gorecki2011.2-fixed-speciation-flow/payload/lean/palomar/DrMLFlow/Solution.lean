import DrMLFlow

set_option autoImplicit false

open DrMLFlow

namespace DrMLFlowChallenge

theorem source_interval_equivalence {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    (hSpecs : I.ValidSpecs specs) (f : Fin n → Path) :
    I.Reconciles specs f ↔ I.Relaxed specs f ∧ I.Ordered f := by
  exact I.source_interval_equivalence hSpecs f

theorem count_preserving_uncrossing {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    (hSpecs : I.ValidSpecs specs) {f : Fin n → Path} (hf : I.Relaxed specs f) :
    ∃ h, I.Reconciles specs h ∧ I.SameCounts specs h f := by
  exact I.interval_assignment_uncrossing hSpecs hf

theorem exact_count_feasibility {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    (hSpecs : I.ValidSpecs specs) (c : Path → ℕ) :
    I.HasReconciliationCounts specs c ↔ I.HasIntervalCounts specs c := by
  exact I.exact_count_feasibility hSpecs c

theorem objective_value_transfer {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    (hSpecs : I.ValidSpecs specs) {R : Type*} (objective : (Path → ℕ) → R)
    {f : Fin n → Path} (hf : I.Relaxed specs f) :
    ∃ h, I.Reconciles specs h ∧ I.Score specs objective h = I.Score specs objective f := by
  exact I.objective_value_preserved hSpecs objective hf

theorem fixed_event_optimum {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    (hSpecs : I.ValidSpecs specs) {R : Type*} [Preorder R] (objective : (Path → ℕ) → R)
    {f : Fin n → Path} (hf : I.AttainsRelaxedMaximum specs objective f) :
    ∃ h, I.AttainsReconciliationMaximum specs objective h ∧
      I.Score specs objective h = I.Score specs objective f := by
  exact I.fixed_event_optimum hSpecs objective hf

theorem inversion_potential_decrease {n : ℕ} (I : Input n) {specs : Finset (Fin n)}
    {f : Fin n → Path} (hf : I.Relaxed specs f) {u v : Fin n}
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
