import ThreeNeighbor.Defs

set_option autoImplicit false

noncomputable section

namespace ThreeNeighborChallenge

open ThreeNeighbor

/-- The gap-block orientation sends compatible traces to compatible transposes. -/
theorem dagger_compatible {A : Type} (x y : List A) (path : List PairStep)
    (h : compatible x y path) :
    compatible y x (dagger path) := by
  sorry

/-- Applying the same gap operation returns the full ordered pair trace. -/
theorem dagger_involutive (path : List PairStep) :
    dagger (dagger path) = path := by
  sorry

/-- Equation (3) of the draft, in its jointly normalized pair-weight representation. -/
theorem ordered_edge_balance {A : Type} (e : BranchTable)
    (pi : A → ℝ) (subst : A → A → ℝ) (x y : List A) (path : List PairStep)
    (hs : e.survival < 1) (hpair : compatible x y path)
    (hrev : ∀ a b, pi a * subst a b = pi b * subst b a) :
    pairWeight e pi subst x y path = pairWeight e pi subst y x (dagger path) := by
  sorry

/-- The incoming factor can be scored outward with a fixed positive multiplier. -/
theorem outward_center_factor {A : Type} (e : BranchTable)
    (pi : A → ℝ) (subst : A → A → ℝ) (parent center : List A) (path : List PairStep)
    (outside incident : ℝ)
    (hs : e.survival < 1) (hpair : compatible parent center path)
    (hrev : ∀ a b, pi a * subst a b = pi b * subst b a)
    (hp : 0 < stationary e.rho pi parent) (hc : 0 < stationary e.rho pi center) :
    outside * conditional e pi subst parent center path * incident =
      (outside / stationary e.rho pi parent) *
        (stationary e.rho pi center * conditional e pi subst center parent (dagger path) *
          incident) := by
  sorry

/-- The same-prefix self-loop of Equation (5) has strictly subunit weight. -/
theorem silent_transition_bound (rho : ℝ) (branch : Fin 3 → BranchTable) (piMax : ℝ)
    (hrho0 : 0 < rho) (hrho1 : rho < 1) (hp0 : 0 ≤ piMax) (hp1 : piMax ≤ 1)
    (hs0 : ∀ i, 0 ≤ (branch i).survival) (hs1 : ∀ i, (branch i).survival < 1)
    (ha0 : ∀ i, 0 ≤ (branch i).extinct)
    (ha1 : ∀ i, (branch i).extinct ≤ 1 - (branch i).survival) :
    0 ≤ starAdvanceCenter rho branch silentState (fun _ => false) * piMax ∧
      starAdvanceCenter rho branch silentState (fun _ => false) * piMax ≤ rho := by
  sorry

/-- The two values in Equation (6) optimize all possible numbers of silent steps. -/
theorem one_silent_step (direct enter loop leave : ℝ)
    (he : 0 ≤ enter) (hl0 : 0 ≤ loop) (hl1 : loop < 1) (hr : 0 ≤ leave) :
    (∀ repeats, silentCandidate direct enter loop leave repeats ≤ max direct (enter * leave)) ∧
      (∃ repeats, silentCandidate direct enter loop leave repeats = max direct (enter * leave)) := by
  sorry

/-- Every accepted change increases the global likelihood by the fixed block factor. -/
theorem strict_block_gain (outside old next : ℝ) (ho : 0 < outside) (h : old < next) :
    outside * old < outside * next := by
  sorry

/-- The countable-state mass bound in the proof of monotone termination. -/
theorem visited_state_bound {A : Type} (weight : A → ℝ) (initial : ℝ)
    (n : ℕ) (states : Fin n ↪ A)
    (hw : ∀ a, 0 ≤ weight a) (hs : Summable weight) (hi : 0 < initial)
    (hvisited : ∀ i, initial ≤ weight (states i)) :
    (n : ℝ) * initial ≤ ∑' a, weight a := by
  sorry

end ThreeNeighborChallenge
