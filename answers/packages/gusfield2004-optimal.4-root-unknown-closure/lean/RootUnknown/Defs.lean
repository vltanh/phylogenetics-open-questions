import Mathlib

namespace RootUnknown

universe u v

def Optimal {A : Type u} (P : A → Prop) (cost : A → ℕ) : Option A → Prop
  | none => ∀ x, ¬ P x
  | some x => P x ∧ ∀ y, P y → cost x ≤ cost y

def chooseBest {A : Type u} (cost : A → ℕ) : Option A → Option A → Option A
  | none, b => b
  | a, none => a
  | some a, some b => if cost a ≤ cost b then some a else some b

def scan {R : Type u} {N : Type v}
    (cost : R × N → ℕ) (solve : R → Option (R × N)) :
    List R → Option (R × N)
  | [] => none
  | r :: rs => chooseBest cost (solve r) (scan cost solve rs)

def GlobalSpec {A : Type u} (G W : A → Prop) (cost : A → ℕ) : Option A → Prop
  | none => ∀ x, ¬ G x
  | some x => G x ∧ ∀ y, W y → cost x ≤ cost y

end RootUnknown
