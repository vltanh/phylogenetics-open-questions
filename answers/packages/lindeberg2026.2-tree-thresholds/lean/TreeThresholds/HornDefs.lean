module

public import TreeThresholds.Model

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X : Type*} [DecidableEq X]

inductive Derive (i : Input X) (h : ℕ) (e : Thresholds X) : ℕ → X → X → Prop
  | keep {t x y} : e t x y → Derive i h e t x y
  | refl {t x} : Derive i h e t x x
  | top {t x y} : h ≤ t → Derive i h e t x y
  | reverse {t x y} : e t y x → Derive i h e t x y
  | chain {t x y z} : e t x y → e t y z → Derive i h e t x z
  | nest {t x y} : e t x y → Derive i h e (t+1) x y
  | contain {t p q x y} : Raw i p q → At e t q → x ∈ p.val → y ∈ q.val →
      Derive i h e t x y
  | equal {t p q x y} : Raw i p q → Returning i p q → At e t p → x ∈ q.val →
      y ∈ q.val → Derive i h e t x y
  | strict {t p q x y} : Raw i p q → ¬ Returning i p q → At e (t+1) q → x ∈ p.val →
      y ∈ p.val → Derive i h e t x y
  | apart {t p q x y a b} : (p,q) ∈ i.incomparable → x ∈ p.val → y ∈ q.val →
      e (t+1) x y → (a ∈ p.val ∧ b ∈ p.val ∨ a ∈ q.val ∧ b ∈ q.val) → Derive i h e t a b
  | compare {t p q x y} : (p,q) ∈ i.comparable → At e t p → At e t q →
      x ∈ p.val → y ∈ q.val → Derive i h e t x y

def Round (i : Input X) (h : ℕ) : ℕ → Thresholds X
  | 0 => fun t x y => x = y ∨ h ≤ t
  | n+1 => Derive i h (Round i h n)

def Safe (i : Input X) (e : Thresholds X) : Prop :=
  (∀ x y, e 0 x y → x = y) ∧
  (∀ p q, Raw i p q → ¬ Returning i p q → ¬ At e 0 q) ∧
  ∀ p q, (p,q) ∈ i.incomparable → ∀ x ∈ p.val, ∀ y ∈ q.val, ¬ e 0 x y

def Saturated [Fintype X] (i : Input X) (h : ℕ) : Thresholds X :=
  Round i h ((h+1) * (Fintype.card X * Fintype.card X))

def Proof.Encodes [Fintype X] (T : RankedTree X) (d : X → X → ℕ) : Prop :=
  ∀ x y t, d x y ≤ t ↔ ∃ c ∈ T.clusters, x ∈ c ∧ y ∈ c ∧ T.rank c ≤ t

end TreeThresholdsDraft
