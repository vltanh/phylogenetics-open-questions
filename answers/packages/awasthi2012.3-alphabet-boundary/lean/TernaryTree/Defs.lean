module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace TernaryTree
open Finset

abbrev Block := Finset ℕ
abbrev Family := Finset Block

def Lam (a b : Block) : Prop := a ⊆ b ∨ b ⊆ a ∨ a ∩ b = ∅

def Tree (f : Family) : Prop := ∀ a ∈ f, ∀ b ∈ f, Lam a b

def Touch (s a : Block) : Prop := ∃ i ∈ s, i ∈ a

def Straddles (s a b : Block) : Prop := Touch s a ∧ Touch s b

def Cross (s d : Block) : Prop :=
  Touch s d ∧ (∃ i ∈ s, i ∉ d) ∧ (∃ i ∈ d, i ∉ s)

def Gap (t f : Family) (s : Block) : Prop :=
  ∃ p ∈ t, ∃ q ∈ t, q ⊆ p ∧ s = p \ q ∧ (p ∈ f ∨ q ∈ f)

def Group (t f : Family) (s a b : Block) : Prop :=
  a ∈ t ∧ b ∈ t ∧ a ∩ b = ∅ ∧ s = a ∪ b ∧ (a ∈ f ∨ b ∈ f)

def Forced (t f : Family) (s : Block) : Prop :=
  ∃ a b, Group t f s a b ∧ ∃ w ∈ f, w ⊂ s ∧ Straddles w a b

def Reduced (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∈ bad ∨ s ∈ t ∨ Gap t f s ∨ Forced t f s

def Hits (f : Family) (d : Block) (m : Family) : Prop :=
  ∀ s ∈ f, ∀ x ∈ s, ∀ y ∈ s, x ∈ d → y ∉ d →
    ∃ w ∈ m, w ⊆ s ∧ (x ∈ w ∨ y ∈ w)

def mixed {P : Type} [DecidableEq P] (bag s : Finset P) : ℕ :=
  if (bag ∩ s).Nonempty ∧ (bag \ s).Nonempty then 1 else 0

def cost {P B : Type} [DecidableEq P] [Fintype B]
    (bags : B → Finset P) (s : Finset P) := ∑ v, mixed (bags v) s

structure Least {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (term colour side : Finset P) : Prop where
  agrees : side ∩ term = colour
  optimal : ∀ t, t ∩ term = colour → cost bags side ≤ cost bags t
  minimal : ∀ t, t ∩ term = colour → cost bags t ≤ cost bags side → side ⊆ t

def Child (f : Family) (v u : Block) : Prop :=
  v ∈ f ∧ v ⊂ u ∧ ∀ w ∈ f, v ⊂ w → w ⊂ u → False

def Incident (f : Family) (u : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => u = {x}
  | .inr v => v = u ∨ Child f v u

def Inside (w : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => x ∈ w
  | .inr v => v ⊂ w

def Below (w : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => x ∈ w
  | .inr v => v ⊆ w

def Adj (f m : Family) (p q : ℕ ⊕ Block) : Prop :=
  ∃ v ∈ f, v ∉ m ∧ Incident f v p ∧ Incident f v q

def Plan (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∉ bad → s ∉ t → ¬ Gap t f s →
    ∃ replacements : Family,
      (∀ a ∈ replacements, ∃ b, Group t f s a b) ∧
      ¬Tree ((f.erase s) ∪ replacements)

def Displays (f : Family) (a b : Block) : Prop :=
  (a ∈ f ∧ b ∈ f) ∨ (a ∪ b ∈ f ∧ (a ∈ f ∨ b ∈ f))

def Options (t f : Family) (s : Block) (r : Family) : Prop :=
  ∀ a ∈ r, ∃ b, a ∩ b = ∅ ∧ s = a ∪ b ∧ Displays t a b ∧ Displays f a b

def Stable (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∈ bad ∨ s ∈ t ∨
    (∃ b, s ∩ b = ∅ ∧ Displays t s b ∧ (b ∈ f ∨ s ∪ b ∈ f)) ∨
    (∃ r, Options t f s r ∧ ¬ Tree ((f.erase s) ∪ r))

def Hamming {I A : Type} [Fintype I] [DecidableEq A] (x y : I → A) :=
  ∑ i, if x i = y i then 0 else (1 : ℕ)

end TernaryTree
