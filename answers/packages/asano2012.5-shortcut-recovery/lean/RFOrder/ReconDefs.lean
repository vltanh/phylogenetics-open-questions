module

public import RFOrder.Defs

@[expose] public section

namespace RFOrder

open Finset Relation

def Realizes {V L : Type} (G : Net V L) (c : V → Finset L) : Prop :=
  ∀ v i, i ∈ c v ↔ v = G.tip i ∨ ∃ u, G.arc v u ∧ i ∈ c u

def Strict {V L : Type} (G : Net V L) (x y : V) : Prop :=
  reach G x y ∧ x ≠ y

def ClockCover {V L : Type} (G : Net V L) (h : V → Prop) (t : V → ℕ) : Prop :=
  ∀ x y, cover G x y → (h y → t x = t y) ∧ (¬h y → t x < t y)

def Free {V L : Type} (G : Net V L) (h : V → Prop) (t : V → ℕ) (a b : V) : Prop :=
  Strict G a b ∧ ¬ cover G a b ∧ h b ∧ t a = t b

def TwoIn {V : Type} (e : V → V → Prop) (x : V) : Prop :=
  ∃ a b, e a x ∧ e b x ∧ a ≠ b

def SplitEvents {V L : Type} (G : Net V L) (h : V → Prop) : Prop :=
  (∀ x, (∃ i, G.tip i = x) ∨ ∃ y, cover G x y ∧ ¬ h y) ∧
  (∀ x, (∃! y, cover G x y) → h x)

structure Choice {V L : Type} (G : Net V L) (h : V → Prop) (t : V → ℕ)
    (e : V → V → Prop) : Prop where
  clocks : ClockCover G h t
  exits : SplitEvents G h
  inOut : ∀ a b, (cover G a b → e a b) ∧ (e a b → cover G a b ∨ Free G h t a b)
  count : ∀ x, h x ↔ TwoIn e x

end RFOrder
