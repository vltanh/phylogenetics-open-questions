module

public import RareDiscordance.Triples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

/-- `prop:minimum` The rational dominance equivalence holds throughout the unit interval. -/
theorem mixture_dominance {m : ℕ} (p r : Law m) (eps : ℚ)
    (hp : IsLaw p) (hr : IsLaw r) (h : 0 ≤ eps ∧ eps ≤ 1) :
    Fits eps p r ↔ ∀ g, (1 - eps) * p g ≤ r g := by
  exact dominance p r eps hp hr h.1

/-- `prop:minimum` The rational cutoff attains the minimum. -/
theorem least_affected_mass {m : ℕ} (p r : Law m) (cutoff : ℚ)
    (hp : IsLaw p) (hr : IsLaw r)
    (hmax : IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} cutoff) :
    IsLeast {eps | 0 ≤ eps ∧ eps ≤ 1 ∧ Fits eps p r} cutoff := by
  exact least_mass p r cutoff hp hr hmax

/-- `thm:overlap` The rational overlap criterion covers budgets below one. -/
theorem overlap_threshold {m : ℕ} (p q : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps < 1) :
    (∃ r : Law m, IsLaw r ∧ Fits eps p r ∧ Fits eps q r) ↔
      (1 - eps) * tv p q ≤ eps := by
  exact intersection p q eps hp hq ⟨he.1, he.2.le⟩

/-- `thm:overlap` The rational event gap holds at both endpoints. -/
theorem event_separation {m : ℕ} (p q r s : Law m) (eps : ℚ)
    (hp : IsLaw p) (hq : IsLaw q) (he : 0 ≤ eps ∧ eps ≤ 1)
    (hr : Fits eps p r) (hs : Fits eps q s) :
    (1 - eps) * tv p q - eps ≤
      eventMass r (favored p q) - eventMass s (favored p q) := by
  exact robust_gap p q r s eps hp hq he.1 hr hs

/-- `thm:sharp` The rational triple minimum is attained. -/
theorem triple_minimum_distance (i j : Fin 3) (survivalBound : ℚ)
    (hij : i ≠ j) (hb : 0 ≤ survivalBound ∧ survivalBound ≤ 1) :
    IsLeast {d | ∃ x y, 0 ≤ x ∧ x ≤ survivalBound ∧
      0 ≤ y ∧ y ≤ survivalBound ∧ d = tv (tripleLaw i x) (tripleLaw j y)}
      (1 - survivalBound) := by
  exact triple_distance i j survivalBound hij hb

end RareDiscordance
