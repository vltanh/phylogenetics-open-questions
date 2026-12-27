import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AnnealScore

abbrev Edge (m n : ℕ) := Fin m × Fin n

def compatible {m n : ℕ} (a b : Edge m n) : Prop :=
  (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

def chain {m n : ℕ} (S : Finset (Edge m n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → compatible a b

def gain (γ p leftGap rightGap : ℝ) : ℝ :=
  2 * p - γ * (leftGap + rightGap)

def score {E : Type} (w : E → ℝ) (S : Finset E) : ℝ := ∑ a ∈ S, w a

abbrev PairLaw (m n : ℕ) := Finset (Edge m n) → ℝ

def isPairLaw {m n : ℕ} (p : PairLaw m n) : Prop :=
  (∀ S, 0 ≤ p S ∧ (0 < p S → chain S)) ∧ (∑ S, p S) = 1

def matchMass {m n : ℕ} (p : PairLaw m n) (a : Edge m n) : ℝ :=
  ∑ S, if a ∈ S then p S else 0

def leftGap {m n : ℕ} (p : PairLaw m n) (i : Fin m) : ℝ :=
  1 - ∑ j : Fin n, matchMass p (i, j)

def rightGap {m n : ℕ} (p : PairLaw m n) (j : Fin n) : ℝ :=
  1 - ∑ i : Fin m, matchMass p (i, j)

def pairWeight {m n : ℕ} (γ : ℝ) (p : PairLaw m n) (a : Edge m n) : ℝ :=
  gain γ (matchMass p a) (leftGap p a.1) (rightGap p a.2)

def priorityRatio {m n : ℕ} (p : PairLaw m n) (a : Edge m n) : ℝ :=
  2 * matchMass p a / (leftGap p a.1 + rightGap p a.2)

def editDistance {E : Type} [DecidableEq E] (A B : Finset E) : ℕ :=
  (A \ B).card + (B \ A).card

abbrev Assignment (n : ℕ) := Fin n → Fin n

def partitionMarginal {n : ℕ} (p : Assignment n → ℝ) (i j : Fin n) : ℝ :=
  ∑ f, if f i = f j then p f else 0

end AnnealScore
