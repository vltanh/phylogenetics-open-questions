module

public import SelectiveQuartets.ComponentDefs

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace SelectiveQuartets

def quartet {A B C : Type} : Observation A B C → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def labels {A B C : Type} {n : ℕ} (x : Fin n → Observation A B C) (i : Fin n) : Fin 3 :=
  quartet (x i)

def compatible {n : ℕ} (star : Bool) (z : Fin n → Fin 3) (F : Fin n → Bool) : Prop :=
  ∀ i, F i = true → star = false ∧ z i = 0

def wordMass {n : ℕ} (F : Fin n → Bool) (z : Fin n → Fin 3) : ℝ :=
  if ∀ i, F i = true → z i = 0 then 1 else 0

def changes {n : ℕ} {A : Type} [DecidableEq A] (x y : Fin n → A) : ℕ :=
  (univ.filter (fun i => x i ≠ y i)).card

end SelectiveQuartets
