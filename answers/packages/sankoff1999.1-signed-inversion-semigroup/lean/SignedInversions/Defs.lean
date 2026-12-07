module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SignedInversionsChallenge

noncomputable section

abbrev Location (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)
abbrev Cuts (n : ℕ) := Fin n × Fin n

def events (n : ℕ) : Finset (Cuts n) :=
  Finset.univ.filter (fun cut => cut.1 ≤ cut.2)

def inside {n : ℕ} (cut : Cuts n) (i : Fin n) : Prop :=
  cut.1 ≤ i ∧ i ≤ cut.2

instance {n : ℕ} (cut : Cuts n) (i : Fin n) : Decidable (inside cut i) :=
  inferInstanceAs (Decidable (cut.1 ≤ i ∧ i ≤ cut.2))

def reversePosition {n : ℕ} (cut : Cuts n) (i : Fin n) : Fin n :=
  if h : inside cut i then
    ⟨cut.1.val + cut.2.val - i.val, by
      have lower : cut.1.val ≤ i.val := h.1
      have upper : cut.2.val < n := cut.2.isLt
      omega⟩
  else i

def reverseOrientation {n : ℕ} (cut : Cuts n) (i : Fin n) (sign : Bool) : Bool :=
  if inside cut i then Bool.not sign else sign

def moveTag {n : ℕ} (cut : Cuts n) (x : Location n) : Location n :=
  (reversePosition cut x.1, reverseOrientation cut x.1 x.2)

def relocateWord {n : ℕ} (word : Word n) (cut : Cuts n) (after : Fin n) : Location n :=
  let before := reversePosition cut after
  (word.1 before, reverseOrientation cut after (word.2 before))

def findLabel {n : ℕ} (word : Word n) (label : Fin n) : Location n :=
  let i := word.1.symm label
  (i, word.2 i)

def originSuccessor {n : ℕ} (word : Word n) (first : Fin n) : Location n :=
  (word.1 first, word.2 first)

def changesTo {n : ℕ} (word : Word n) (first : Fin n) (outcome : Location n) : ℕ :=
  ((events n).filter (fun cut => relocateWord word cut first = outcome)).card

def startingWith {n : ℕ} (first : Fin n) (initial : Location n) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun word => originSuccessor word first = initial)

def switchRate (n : ℕ) : ℝ := (1 : ℝ) / (Nat.choose (n + 1) 2 : ℝ)

def stationaryRate {n : ℕ} (first : Fin n) (initial outcome : Location n) : ℝ :=
  switchRate n *
    ((∑ word ∈ startingWith first initial, (changesTo word first outcome : ℝ)) /
      ((startingWith first initial).card : ℝ))

def depth {n : ℕ} (i : Fin n) : ℕ := min (i.val + 1) (n - i.val)

def reflectionCount {n : ℕ} (i j : Fin n) : ℕ :=
  ((events n).filter (fun cut => inside cut i ∧ reversePosition cut i = j)).card

def wMatrix {n : ℕ} (i j : Fin n) : ℝ := (min (depth i) (depth j) : ℕ)

def coveringCount {n : ℕ} (i : Fin n) : ℕ := (i.val + 1) * (n - i.val)

def oddReversalGenerator {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  switchRate n * ∑ cut ∈ events n,
    (if inside cut i then -f (reversePosition cut i) - f i else 0)

def rowLoss (m : ℕ) (d y : ℝ) : ℝ :=
  (|d - y| + (m : ℝ) * |y| + |d - (m + 1 : ℝ) * y|) / 2

def crossover {k : ℕ} (n : ℕ) (weights offsets : Fin k → ℝ) (u : ℝ) : ℝ :=
  1/2 - (2 * (n : ℝ) - 1) * u + (4 * (n : ℝ) - 3) * ∑ j, weights j * Real.rpow u (offsets j)

def orientationSign (s : Bool) : ℝ := if s then 1 else -1

def twoRate {n : ℕ} (even odd : ℝ) (x y : Location n) : ℝ :=
  (1 - even) / (2 * (n : ℝ)) +
    if x.1 = y.1 then (even + orientationSign x.2 * orientationSign y.2 * odd) / 2 else 0

def equalInput {n : ℕ} (off : ℝ) (x y : Location n) : ℝ :=
  if x = y then 1 - (2 * (n : ℝ) - 1) * off else off

def pairing {n : ℕ} (even odd : ℝ) (left right : Location n → ℝ) : ℝ :=
  (∑ x, ∑ y, twoRate even odd x y * left x * right y) / (2 * (n : ℝ))

def squareMean {n : ℕ} (f : Fin n → ℝ) : ℝ := (∑ i, f i ^ 2) / (n : ℝ)

def tv {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

end

end SignedInversionsChallenge
