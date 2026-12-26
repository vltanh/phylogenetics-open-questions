module
public import CherryUncertainty.Defs
@[expose] public section

namespace CherryUncertainty

/-- The robust rejection event can occur only when the underlying exact test
rejects or the candidate set fails to cover the true statistic. No independence
between tree reconstruction and the test is assumed. -/
theorem robust_event_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) :
    eventMass w (robustReject candidate reject) ≤
      eventMass w (fun ω => reject (truth ω)) +
      eventMass w (fun ω => truth ω ∉ candidate ω) := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω hω
  by_cases hr : robustReject candidate reject ω
  · by_cases hc : truth ω ∈ candidate ω
    · have hb : reject (truth ω) := hr (truth ω) hc
      simp [hr, hc, hb]
    · by_cases hb : reject (truth ω) <;> simp [hr, hc, hb] <;> linarith [hw ω]
  · by_cases hc : truth ω ∈ candidate ω <;>
      by_cases hb : reject (truth ω) <;> simp [hr, hc, hb] <;> linarith [hw ω]

/-- Paper Theorem 5: a base rejection region of mass at most alpha, together with
coverage failure at most delta, gives robust type-I error at most alpha+delta. -/
theorem robust_level {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha + delta := by
  have h := robust_event_bound w hw truth candidate reject
  linarith

/-- Reserving delta from the nominal size alpha gives an alpha-level test. -/
theorem robust_level_reserved {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha - delta)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha := by
  have h := robust_level w hw truth candidate reject (alpha - delta) delta base coverage
  linarith

end CherryUncertainty
