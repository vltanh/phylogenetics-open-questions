import LossThreshold.Defs
import LossThreshold.DilutionDefs

namespace LossThreshold

def cycleSuccessor (q x : ℕ) : ℕ := if x+1=q then 0 else x+1

def cycleAdjacent (q x y : ℕ) : Prop :=
  x+1=y ∨ y+1=x ∨ (x=0 ∧ y+1=q) ∨ (y=0 ∧ x+1=q)

def oddResidues (ell : ℕ) : Finset ℕ :=
  (Finset.range (2*ell+1)).filter fun x => x%2=1

def rotationIndices (ell color : ℕ) : Finset ℕ :=
  (Finset.range (2*ell+1)).filter fun j =>
    Dilution.cyclicOffset (2*ell+1) j color % 2 = 1

def coverState {V : Type*} [Fintype V] [DecidableEq V]
    (color : V → ℕ) (ell j : ℕ) : Finset V :=
  Finset.univ.filter fun v => Dilution.cyclicOffset (2*ell+1) j (color v) % 2 = 1

end LossThreshold
