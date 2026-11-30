import Mathlib

namespace IncrementFit

def shift {ι : Type*} (d : ι → ℝ) (c : ℝ) : ι → ℝ := fun i => d i + c

def Sym {ι : Type*} (d t : ι → ℝ) (r : ℝ) : Prop :=
  ∀ i, |t i - d i| ≤ r

def Inc {ι : Type*} (d t : ι → ℝ) (b : ℝ) : Prop :=
  ∀ i, d i ≤ t i ∧ t i ≤ d i + b

def ShiftClosed {ι : Type*} (A : Set (ι → ℝ)) : Prop :=
  ∀ t ∈ A, ∀ c : ℝ, 0 ≤ c → shift t c ∈ A

def pairDist {X : Type*} (q : X → X → ℝ) (p : X → ℝ)
    (i : {ij : X × X // ij.1 ≠ ij.2}) : ℝ :=
  q i.val.1 i.val.2 + p i.val.1 + p i.val.2

def pendantFamily {X : Type*} (Q : Set (X → X → ℝ)) :
    Set ({ij : X × X // ij.1 ≠ ij.2} → ℝ) :=
  {t | ∃ q ∈ Q, ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ t = pairDist q p}

-- Coordinates: 12, 34, 13, 24, 14, 23.
def quartetData (i : Fin 6) : ℝ := if i = 4 ∨ i = 5 then 3 else 2

def quartetFit (k : ℝ) (i : Fin 6) : ℝ :=
  if i = 2 ∨ i = 3 then 2 else 2 + k

def FourPoint (t : Fin 6 → ℝ) : Prop :=
  (t 0 + t 1 ≤ max (t 2 + t 3) (t 4 + t 5)) ∧
  (t 2 + t 3 ≤ max (t 0 + t 1) (t 4 + t 5)) ∧
  (t 4 + t 5 ≤ max (t 0 + t 1) (t 2 + t 3))

end IncrementFit
