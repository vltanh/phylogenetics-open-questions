import Mathlib

/-! Shared mathematical definitions; no theorem is used to define a target. -/
namespace MultiSpam

open scoped BigOperators
open Classical

noncomputable section

-- BEGIN DEFINITIONS
inductive Base where
  | A | C | G | T
  deriving DecidableEq, Fintype

def score : Base → Base → ℤ
  | .A, .A => 91 | .A, .C => -114 | .A, .G => -31 | .A, .T => -123
  | .C, .A => -114 | .C, .C => 100 | .C, .G => -125 | .C, .T => -31
  | .G, .A => -31 | .G, .C => -125 | .G, .G => 100 | .G, .T => -114
  | .T, .A => -123 | .T, .C => -31 | .T, .G => -114 | .T, .T => 91

def accepts {V S : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : V → V → ℤ) (z : V → S) : Prop :=
  ∃ a, ∀ b, b ≠ a → t ≤ R a b + s (z a) (z b)

def completeFiber {V S : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : V → V → ℤ) : Prop := ∀ z, accepts s t R z

def safeMargin {V : Type*} (minimum t : ℤ) (R : V → V → ℤ) : Prop :=
  ∃ a, ∀ b, b ≠ a → t - minimum ≤ R a b

def failureGraph {V : Type*} (minimum t : ℤ) (R : V → V → ℤ)
    (hR : ∀ a b, R a b = R b a) : SimpleGraph V where
  Adj a b := a ≠ b ∧ R a b < t - minimum
  symm := by
    constructor
    intro a b h
    exact ⟨Ne.symm h.1, by simpa only [hR b a] using h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def blockScore {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (offset : V → V → ℤ) (x : I → V → S) (a b : V) : ℤ :=
  offset a b + ∑ i, s (x i a) (x i b)

def remainder {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (offset : V → V → ℤ) (x : I → V → S) (i : I) (a b : V) : ℤ :=
  offset a b + ∑ j : {j // j ≠ i}, s (x j a) (x j b)

def blockAccepts {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (t : ℤ) (offset : V → V → ℤ) (x : I → V → S) : Prop :=
  ∃ a, ∀ b, b ≠ a → t ≤ blockScore s offset x a b

def keep {I V S : Type*} [Fintype I] (s : S → S → ℤ)
    (minimum t : ℤ) (offset : V → V → ℤ) (x : I → V → S) (i : I) : Prop :=
  safeMargin minimum t (remainder s offset x i)

def iidWeight {I X : Type*} [Fintype I] (p : X → ℝ) (x : I → X) : ℝ :=
  ∏ i, p (x i)

def rawMean {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (f : (I → X) → ℝ) : ℝ := ∑ x, iidWeight p x * f x

def selectedMean {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (A : (I → X) → Prop) (f : (I → X) → ℝ) : ℝ :=
  (∑ x, iidWeight p x * (if A x then 1 else 0) * f x) /
    (∑ x, iidWeight p x * (if A x then 1 else 0))

def indicator (P : Prop) : ℝ := if P then 1 else 0

def retained {I X : Type*} [Fintype I] (K : (I → X) → I → Prop)
    (φ : X → ℝ) (x : I → X) : ℝ := ∑ i, indicator (K x i) * φ (x i)

def siteMean {X : Type*} [Fintype X] (p φ : X → ℝ) : ℝ := ∑ z, p z * φ z

def mismatch {V S : Type*} (a b : V) (z : V → S) : ℝ := indicator (z a ≠ z b)

def jcMismatch (length : ℝ) : ℝ := (3 / 4 : ℝ) * (1 - Real.exp (-4 * length / 3))

def jcInverse (q : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log (1 - 4 * q / 3)

def quartetDistances (a b c d e : ℝ) : Fin 6 → ℝ :=
  ![a + b, a + e + c, a + e + d, b + e + c, b + e + d, c + d]

def recoverQuartet (D : Fin 6 → ℝ) : Fin 5 → ℝ :=
  ![(D 0 + D 1 - D 3) / 2,
    (D 0 + D 3 - D 1) / 2,
    (D 5 + D 1 - D 2) / 2,
    (D 5 + D 2 - D 1) / 2,
    (D 1 + D 4 - D 0 - D 5) / 2]
-- END DEFINITIONS

end
end MultiSpam
