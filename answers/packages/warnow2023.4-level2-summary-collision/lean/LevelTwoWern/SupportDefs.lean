module
public import LevelTwoWern.Defs
@[expose] public noncomputable section
namespace LevelTwoWern
open Relation

def Supports (N : Network) (S : Finset ℕ) (tip : ℕ → ℕ) : Prop :=
  ∃ (h : History) (state : ℕ → ℕ),
    (∀ x ∈ S, state x = tip x) ∧
    (∀ c ∈ N.contacts, h c ≠ .zero → state c.1 = state c.2) ∧
    ∀ x ∈ N.vertices, ∀ y ∈ N.vertices, state x = state y →
      ReflTransGen (fun a b => (Switch N h a b ∨ Switch N h b a) ∧ state a = state b) x y

def Repeated (S : Finset ℕ) (tip : ℕ → ℕ) : Finset ℕ :=
  (S.image tip).filter fun i => 2 ≤ (S.filter fun x => tip x = i).card

end LevelTwoWern
