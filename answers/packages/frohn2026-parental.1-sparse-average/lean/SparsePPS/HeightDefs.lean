module

public import SparsePPS.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace BirthDeath

variable {j : ℕ}

def splitTip (x : Fin (j+1) → ℕ) (i : Fin (j+1)) : Fin (j+2) → ℕ :=
  Fin.cons (x i+1) (Fin.cons (x i+1) (x ∘ i.succAbove))

def killTip (x : Fin (j+1) → ℕ) (i : Fin (j+1)) : Fin j → ℕ :=
  x ∘ i.succAbove

def event (b d : Fin (j+1) → ℚ) :=
  (∑ i, (2 * b i + d i)) / (3*(j+1 : ℚ))

def attempt (reward : ℕ → ℚ) : (m j H : ℕ) → (Fin j → ℕ) → ℚ
  | 0, j, H, _ => if 3 ≤ j then reward H else 0
  | _+1, 0, _, _ => 0
  | m+1, j+1, H, x =>
    event (fun i => attempt reward m (j+2) (max H (x i+1)) (splitTip x i))
      (fun i => attempt reward (m+1) j H (killTip x i))
termination_by m j => 2*m + j

end BirthDeath

def experiment (n : ℕ) (reward : ℕ → ℚ) :=
  BirthDeath.attempt reward (n-1) 1 0 (fun _ => 0)


end SparsePPS
