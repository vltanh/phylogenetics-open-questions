module
public import CherryUncertainty.Main
@[expose] public section

namespace CherryUncertaintyChallenge
open CherryUncertainty

theorem refinement_iff (s t a : ℕ) (hsize : 2 ≤ s + t) :
    (∃ m : Macro, m.singles = s ∧ m.blocks = t ∧ m.cherries = a) ↔
      Admissible s t a := by
  exact CherryUncertainty.refinement_iff s t a hsize

theorem expansion_cherries {m : Macro} {t : Shape} {a : ℕ} (h : Expansion m t a) :
    t.cherries = m.cherries + a := by
  exact CherryUncertainty.expansion_cherries h

theorem states_iff (k : ℕ) (t : Shape) (q : Profile) :
    q ∈ states k t ↔ Certificate t q ∧ q.cost ≤ k := by
  exact CherryUncertainty.states_iff k t q

theorem possible_iff (k : ℕ) (t : Shape) (c : ℕ) :
    c ∈ possible k t ↔ ∃ d, d ≤ k ∧ Complete t c d := by
  exact CherryUncertainty.possible_iff k t c

theorem state_bounds {k : ℕ} {t : Shape} {q : Profile} (h : q ∈ states k t) :
    q.cost ≤ k ∧ 1 ≤ q.singles + q.blocks ∧
      q.singles + q.blocks ≤ q.cost + 1 ∧ q.singles + q.blocks ≤ k + 1 ∧
      2 * q.fixed + q.singles ≤ t.leaves := by
  exact CherryUncertainty.state_bounds h

theorem robust_event_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) :
    eventMass w (robustReject candidate reject) ≤
      eventMass w (fun ω => reject (truth ω)) +
      eventMass w (fun ω => truth ω ∉ candidate ω) := by
  exact CherryUncertainty.robust_event_bound w hw truth candidate reject

theorem robust_level {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha + delta := by
  exact CherryUncertainty.robust_level w hw truth candidate reject alpha delta base coverage

theorem robust_level_reserved {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (truth : Ω → ℕ) (candidate : Ω → Finset ℕ)
    (reject : ℕ → Prop) (alpha delta : ℝ)
    (base : eventMass w (fun ω => reject (truth ω)) ≤ alpha - delta)
    (coverage : eventMass w (fun ω => truth ω ∉ candidate ω) ≤ delta) :
    eventMass w (robustReject candidate reject) ≤ alpha := by
  exact CherryUncertainty.robust_level_reserved w hw truth candidate reject alpha delta base coverage

end CherryUncertaintyChallenge
