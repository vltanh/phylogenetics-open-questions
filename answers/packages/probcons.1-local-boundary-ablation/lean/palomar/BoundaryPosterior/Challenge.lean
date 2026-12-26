import BoundaryPosterior.Defs

open scoped BigOperators
open BoundaryPosterior

namespace BoundaryPosteriorChallenge

variable {S : Type} [Fintype S] [DecidableEq S]

theorem forward_recurrence (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (p : Point) (k : S) (hlegal : canEnd model n m p k) :
    forward model bound n m p k = emit model n m p k *
      (start model bound (before model p k) k +
        ∑ h, forward model bound n m (before model p k) h * model.transition h k) := by
  sorry

theorem backward_recurrence (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (p : Point) (k : S) (hinside : inside n m p) :
    backward model bound n m p k = stop model bound p k +
      ∑ h, model.transition k h * emit model n m (step model p h) h *
        backward model bound n m (step model p h) h := by
  sorry

theorem terminal_sum (model : CoreModel S) (bound : Boundaries) (n m : ℕ) :
    normalizer model bound n m =
      ∑ p ∈ grid n m, ∑ k, forward model bound n m p k * stop model bound p k := by
  sorry

theorem marked_match_factor (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (p : Point) (hinside : inside n m p) :
    matchedMass model bound n m p =
      forward model bound n m p model.matchState * backward model bound n m p model.matchState := by
  sorry

theorem match_posterior (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (p : Point) (hinside : inside n m p) (hpos : 0 < normalizer model bound n m) :
    matchedMass model bound n m p / normalizer model bound n m =
      forward model bound n m p model.matchState * backward model bound n m p model.matchState /
        normalizer model bound n m := by
  sorry

theorem same_full_length_history (model : CoreModel S) (n m : ℕ) (path : List S)
    (hfull : endpoint model (0, 0) path = (n, m)) :
    historyMass model (globalBounds n m) n m (0, 0) path =
      historyMass model localBounds n m (0, 0) path := by
  sorry

theorem global_weight_off_boundary_zero (model : CoreModel S) (n m : ℕ)
    (p : Point) (path : List S)
    (hboundary : p ≠ (0, 0) ∨ endpoint model p path ≠ (n, m)) :
    historyMass model (globalBounds n m) n m p path = 0 := by
  sorry

end BoundaryPosteriorChallenge
