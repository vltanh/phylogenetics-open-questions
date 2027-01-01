module

public import EditRadius.Model

@[expose] public noncomputable section

namespace EditRadius

open Finset

inductive RunOf {α : Type} (x : α → ℕ) (d : ℕ) : α → α → List α → Prop
  | one (a) : RunOf x d a a [a]
  | step {a b c m} : x a ≤ x b → x b ≤ x a+2*d → RunOf x d b c (b::m) →
      RunOf x d a c (a::b::m)

theorem RunOf.ends {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) : a ∈ m ∧ b ∈ m ∧ (∀ e ∈ m, x a ≤ x e ∧ x e ≤ x b) ∧
      x b ≤ x a + 2*d*m.length := by
  sorry

theorem RunOf.dense {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) (i : ℕ) (lo : x a ≤ i+d) (hi : i ≤ x b+d) :
    ∃ e ∈ m, x e ≤ i+d ∧ i ≤ x e+d := by
  sorry

theorem RunOf.constant {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) (R : α → α → Prop) (rel : m.Pairwise R) (P : α → Prop)
    (step : ∀ e ∈ m, ∀ f ∈ m, R e f → x f ≤ x e+2*d → (P e ↔ P f)) :
    ∀ e ∈ m, P a ↔ P e := by
  sorry

end EditRadius
