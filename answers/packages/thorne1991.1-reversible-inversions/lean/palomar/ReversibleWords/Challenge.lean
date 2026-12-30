module
public import ReversibleWords.Defs
public section

open Finset BigOperators

namespace ReversibleWordsChallenge
open ReversibleWords

variable {Letter State : Type*}

theorem insertion_flux (c d : ℚ) (π : Letter → ℚ) (left block right : List Letter) :
    wordWeight c π (left ++ right) * (c ^ block.length * d * letterWeight π block) =
      wordWeight c π (left ++ block ++ right) * d := by
  sorry

theorem substitution_flux (c multiplier : ℚ) (π : Letter → ℚ) (q : Letter → Letter → ℚ)
    (left right : List Letter) (a b : Letter) (balance : π a * q a b = π b * q b a) :
    wordWeight c π (left ++ a :: right) * (q a b * multiplier) =
      wordWeight c π (left ++ b :: right) * (q b a * multiplier) := by
  sorry

theorem inversion_involutive (flip : Letter → Letter) (inv : Function.Involutive flip)
    (block : List Letter) :
    reverseSymbols flip (reverseSymbols flip block) = block := by
  sorry

theorem inversion_flux (c v : ℚ) (π : Letter → ℚ) (flip : Letter → Letter)
    (preserves : ∀ l, π (flip l) = π l) (left block right : List Letter) :
    wordWeight c π (left ++ block ++ right) * v =
      wordWeight c π (left ++ reverseSymbols flip block ++ right) * v := by
  sorry

theorem metropolis_flux (a b v : ℚ) (ha : 0 < a) (hb : 0 < b) :
    a * (v * accept a b) = b * (v * accept b a) := by
  sorry

theorem sum_flux {Event : Type*} (events : Finset Event) (a b : ℚ) (q r : Event → ℚ)
    (matched : ∀ e ∈ events, a * q e = b * r e) :
    a * (∑ e ∈ events, q e) = b * (∑ e ∈ events, r e) := by
  sorry

theorem restrict_flux {Small : Type*} (ρ : State → ℚ) (q : Matrix State State ℚ)
    (balanced : Balanced ρ q) (includeState : Small → State) :
    Balanced (ρ ∘ includeState) (q.submatrix includeState includeState) := by
  sorry

variable [DecidableEq State]

theorem uniformized_flux (ρ : State → ℚ) (q : Matrix State State ℚ) (balanced : Balanced ρ q)
    (scale : ℚ) : Balanced ρ (1 + scale • q) := by
  sorry

variable [Fintype State]

theorem powers_flux (ρ : State → ℚ) (q : Matrix State State ℚ) (balanced : Balanced ρ q)
    (steps : ℕ) : Balanced ρ (q ^ steps) := by
  sorry

theorem event_bounds (event : Finset State) (inside full : State → ℚ)
    (less : ∀ x, inside x ≤ full x) (normalized : ∑ x, full x = 1) :
    (∑ x ∈ event, inside x) ≤ (∑ x ∈ event, full x) ∧
      (∑ x ∈ event, full x) ≤ 1 - ∑ x ∈ eventᶜ, inside x := by
  sorry

end ReversibleWordsChallenge
