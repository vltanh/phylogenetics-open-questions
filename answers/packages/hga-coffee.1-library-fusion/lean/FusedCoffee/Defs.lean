module

public import Mathlib

@[expose] public section

namespace FusedCoffee

open scoped BigOperators

structure Atom (α : Type*) where
  mass : ℚ
  pairs : Finset α

def Mass {α : Type*} (A : List (Atom α)) : ℚ :=
  (A.map Atom.mass).sum

def Marginal {α : Type*} [DecidableEq α] (A : List (Atom α)) (p : α) : ℚ :=
  (A.map (fun s => if p ∈ s.pairs then s.mass else 0)).sum / Mass A

@[ext] structure Triple where
  g : ℚ
  l : ℚ
  d : ℚ

def Triple.add (x y : Triple) : Triple := ⟨x.g + y.g, x.l + y.l, x.d + y.d⟩

def Triple.save (x y : Triple) : Triple := ⟨x.g + y.g, x.l + y.l, x.d - y.d⟩

def Triple.mix (θ : ℚ) (x : Triple) : ℚ := (1 - θ) * x.g + θ * x.l

def Triple.ratio (θ : ℚ) (x : Triple) : ℚ := x.mix θ / x.d

def Triple.dominates (x y : Triple) : Prop := y.g ≤ x.g ∧ y.l ≤ x.l ∧ y.d ≤ x.d

abbrev Column (n : ℕ) := Fin n → ℕ
abbrev PairWeight (n : ℕ) := Fin n → Fin n → ℚ
abbrev Library (n : ℕ) := Fin n → ℕ → Fin n → ℕ → ℚ

def mergeColumn {n : ℕ} (a b : Column n) : Column n :=
  fun i => if a i = 0 then b i else a i

def DisjointColumns {n : ℕ} (a b : Column n) : Prop :=
  ∀ i, a i = 0 ∨ b i = 0

def Support {n : ℕ} (w : PairWeight n) (p : Library n) (c : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ c i ≠ 0 ∧ c j ≠ 0 then w i j * p i (c i) j (c j) else 0

def Length {n : ℕ} (w : PairWeight n) (c : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ (c i ≠ 0 ∨ c j ≠ 0) then w i j else 0

abbrev Cross {n : ℕ} (a b : Column n) (i j : Fin n) : Prop :=
  (a i ≠ 0 ∧ b j ≠ 0) ∨ (b i ≠ 0 ∧ a j ≠ 0)

def CrossSupport {n : ℕ} (w : PairWeight n) (p : Library n) (a b : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ Cross a b i j then
    w i j * p i (mergeColumn a b i) j (mergeColumn a b j) else 0

def Saving {n : ℕ} (w : PairWeight n) (a b : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ Cross a b i j then w i j else 0

def MatchGain {n : ℕ} (w : PairWeight n) (p q : Library n) (a b : Column n) : Triple :=
  ⟨CrossSupport w p a b, CrossSupport w q a b, Saving w a b⟩

def ColumnScore {n : ℕ} (w : PairWeight n) (p q : Library n) (a : Column n) : Triple :=
  ⟨Support w p a, Support w q a, Length w a⟩

def Total {α : Type*} (score : α → Triple) : List α → Triple
  | [] => ⟨0, 0, 0⟩
  | x :: xs => (score x).add (Total score xs)

def Slack (θ r : ℚ) (base delta : Triple) : ℚ :=
  base.mix θ - r * base.d + delta.mix θ + r * delta.d

abbrev Cell := ℕ × ℕ

def Increasing (C : Finset Cell) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    (x.1 < y.1 ∧ x.2 < y.2) ∨ (y.1 < x.1 ∧ y.2 < x.2)

def InGrid (n m : ℕ) (C : Finset Cell) : Prop :=
  ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ m

def Slot (i : ℕ) (right : Bool) : Cell :=
  (i, 2 * i - 1 + if right then 1 else 0)

def Selected (n : ℕ) (C : Finset Cell) (right : Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i => Slot i right ∈ C

def PartitionScore (n Cmax : ℕ) (weights : ℕ → ℕ) (C : Finset Cell) (right : Bool) : ℚ :=
  (∑ i ∈ Selected n C right, (weights i : ℚ)) / ((Cmax : ℚ) * (3 * (n : ℚ) - C.card))

end FusedCoffee
