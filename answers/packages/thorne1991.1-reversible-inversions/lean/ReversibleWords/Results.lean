module

public import ReversibleWords.Defs
import Mathlib.Tactic

public section

namespace ReversibleWords
open Finset BigOperators

variable {Letter State : Type*}

theorem insertion_flux (c d : ℚ) (π : Letter → ℚ) (left block right : List Letter) :
    wordWeight c π (left ++ right) * (c ^ block.length * d * letterWeight π block) =
      wordWeight c π (left ++ block ++ right) * d := by
  simp [wordWeight, letterWeight, pow_add]
  ring

theorem substitution_flux (c multiplier : ℚ) (π : Letter → ℚ) (q : Letter → Letter → ℚ)
    (left right : List Letter) (a b : Letter) (balance : π a * q a b = π b * q b a) :
    wordWeight c π (left ++ a :: right) * (q a b * multiplier) =
      wordWeight c π (left ++ b :: right) * (q b a * multiplier) := by
  simp only [wordWeight, letterWeight, List.length_append, List.length_cons, List.map_append,
    List.map_cons, List.prod_append, List.prod_cons]
  linear_combination ((1 - c) * c ^ (left.length + (right.length + 1)) *
    ((left.map π).prod * (right.map π).prod) * multiplier) * balance

theorem inversion_involutive (flip : Letter → Letter) (inv : Function.Involutive flip)
    (block : List Letter) :
    reverseSymbols flip (reverseSymbols flip block) = block := by
  simp only [reverseSymbols, List.map_reverse, List.reverse_reverse, List.map_map]
  have eq : flip ∘ flip = id := funext inv
  simp [eq]

theorem inversion_flux (c v : ℚ) (π : Letter → ℚ) (flip : Letter → Letter)
    (preserves : ∀ l, π (flip l) = π l) (left block right : List Letter) :
    wordWeight c π (left ++ block ++ right) * v =
      wordWeight c π (left ++ reverseSymbols flip block ++ right) * v := by
  have eq : π ∘ flip = π := funext preserves
  simp [wordWeight, letterWeight, reverseSymbols, List.map_reverse, List.map_map, eq]

theorem metropolis_flux (a b v : ℚ) (ha : 0 < a) (hb : 0 < b) :
    a * (v * accept a b) = b * (v * accept b a) := by
  have weighted (x y : ℚ) (hx : 0 < x) : x * accept x y = min x y := by
    unfold accept
    rw [mul_min_of_nonneg _ _ hx.le, mul_one]
    field_simp
  calc
    a * (v * accept a b) = v * min a b := by rw [← weighted _ _ ha]; ring
    _ = b * (v * accept b a) := by rw [min_comm a b, ← weighted _ _ hb]; ring

theorem sum_flux {Event : Type*} (events : Finset Event) (a b : ℚ) (q r : Event → ℚ)
    (matched : ∀ e ∈ events, a * q e = b * r e) :
    a * (∑ e ∈ events, q e) = b * (∑ e ∈ events, r e) := by
  simp only [mul_sum]
  exact sum_congr rfl matched

theorem restrict_flux {Small : Type*} (ρ : State → ℚ) (q : Matrix State State ℚ)
    (balanced : Balanced ρ q) (includeState : Small → State) :
    Balanced (ρ ∘ includeState) (q.submatrix includeState includeState) := by
  intro x y
  exact balanced (includeState x) (includeState y)

variable [DecidableEq State]

theorem uniformized_flux (ρ : State → ℚ) (q : Matrix State State ℚ) (balanced : Balanced ρ q)
    (scale : ℚ) : Balanced ρ (1 + scale • q) := by
  intro x y
  by_cases eq : x = y
  · subst y; rfl
  · simp [Matrix.add_apply, Matrix.smul_apply, eq, Ne.symm eq]
    calc
      ρ x * (scale * q x y) = scale * (ρ x * q x y) := by ring
      _ = scale * (ρ y * q y x) := by rw [balanced x y]
      _ = ρ y * (scale * q y x) := by ring

variable [Fintype State]

theorem powers_flux (ρ : State → ℚ) (q : Matrix State State ℚ) (balanced : Balanced ρ q)
    (steps : ℕ) : Balanced ρ (q ^ steps) := by
  have swap (p r : Matrix State State ℚ) (hp : Balanced ρ p) (hr : Balanced ρ r)
      (x y : State) : ρ x * (p * r) x y = ρ y * (r * p) y x := by
    simp only [Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro i hi
    calc
      ρ x * (p x i * r i y) = (ρ x * p x i) * r i y := by ring
      _ = (ρ i * r i y) * p i x := by rw [hp x i]; ring
      _ = ρ y * (r y i * p i x) := by rw [hr i y]; ring
  induction steps with
  | zero =>
      intro x y
      by_cases eq : x = y
      · subst y; rfl
      · simp [pow_zero, eq, Ne.symm eq]
  | succ steps ih =>
      intro x y
      have commute : q ^ steps * q = q * q ^ steps := by rw [← pow_succ, ← pow_succ']
      simpa only [pow_succ, ← commute] using swap (q ^ steps) q ih balanced x y

theorem event_bounds (event : Finset State) (inside full : State → ℚ)
    (less : ∀ x, inside x ≤ full x) (normalized : ∑ x, full x = 1) :
    (∑ x ∈ event, inside x) ≤ (∑ x ∈ event, full x) ∧
      (∑ x ∈ event, full x) ≤ 1 - ∑ x ∈ eventᶜ, inside x := by
  have complement := sum_le_sum (s := eventᶜ) (fun x _ => less x)
  have partition := sum_add_sum_compl event full
  rw [normalized] at partition
  exact ⟨sum_le_sum (fun x _ => less x), by linarith⟩

end ReversibleWords
