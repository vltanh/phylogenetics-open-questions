module

public import SelectiveQuartets.Defs

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace SelectiveQuartets

abbrev Observation (A B C : Type) := A ⊕ B ⊕ C
abbrev ChoiceRow (A B C : Type) := A ⊕ (A × B × C)

/-- Nonnegative weights with ordered quartet totals. Setting `star` requires all totals equal. -/
def quartetNull {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (star : Bool) (q : Observation A B C → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧
    (∑ b, q (.inr (.inl b))) = (∑ c, q (.inr (.inr c))) ∧
    (∑ b, q (.inr (.inl b))) ≤ (∑ a, q (.inl a)) ∧
    (star = true → (∑ b, q (.inr (.inl b))) = (∑ a, q (.inl a)))

/-- A major singleton (disabled under the star), or a triple of possible locus records. -/
def rowMass {A B C : Type} (star : Bool) : ChoiceRow A B C → Observation A B C → ℝ
  | .inl a, .inl x => if star then 0 else if a = x then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (a, _, _), .inl x => if a = x then 1 else 0
  | .inr (_, b, _), .inr (.inl y) => if b = y then 1 else 0
  | .inr (_, _, c), .inr (.inr z) => if c = z then 1 else 0

def rowCoeff {A B C : Type} [Fintype A] [Fintype B] (q : Observation A B C → ℝ) :
    ChoiceRow A B C → ℝ
  | .inl a => (1 - (∑ b, q (.inr (.inl b))) / (∑ x, q (.inl x))) * q (.inl a)
  | .inr (a,b,c) => q (.inl a) * q (.inr (.inl b)) * q (.inr (.inr c)) /
      ((∑ x, q (.inl x)) * (∑ y, q (.inr (.inl y))))

def productMass {n : ℕ} {Ω : Type} (q : Fin n → Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  ∏ i, q i (x i)

def component {A B C : Type} {n : ℕ} (star : Bool) (r : Fin n → ChoiceRow A B C)
    (x : Fin n → Observation A B C) : ℝ := productMass (fun i => rowMass star (r i)) x

/-- Maximum retained tail over components containing the observation, with zero for empty support. -/
def selectiveTail {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ} (star : Bool)
    (stat : (Fin n → Observation A B C) → ℝ) (E : Finset (Fin n → Observation A B C))
    (x : Fin n → Observation A B C) : ℝ :=
  sSup (insert 0 ((fun r => fairTail (component star r) stat E x) ''
    {r | 0 < component star r x}))

end SelectiveQuartets
