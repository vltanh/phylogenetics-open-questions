module
public import CladeTriplets.FanDefs

@[expose] public noncomputable section

namespace CladeTriplets
open scoped Classical
open Finset

variable {n : ℕ}

def slots (T : Tree n) (P : Clade n) := 1 + (internal T P).card

def extra (T : Tree n) (P : Clade n) :=
  if 1 < (internal T P).card then slots T P else 0

def sizeSum (T : Tree n) := ∑ P ∈ inner T, slots T P
def branchSum (T : Tree n) := ∑ P ∈ inner T, extra T P

def batchWork (T S : Tree n) :=
  ∑ P ∈ inner T, ∑ Q ∈ inner S, if needed T S P Q then slots T P * slots S Q else 0

def orderedMass (w : Fin n → ℚ) (R : Fin n → Fin n → Fin n → Prop) : ℚ :=
  ∑ x, ∑ y, ∑ z, if (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ R x y z then w x * w y * w z else 0

def threshold (rank : Fin n → ℕ) (t : ℕ) :=
  (univ.filter fun i => rank i < t).card

def initial (w : Fin n → ℚ) (t : ℕ) :=
  ∑ i : Fin n, if i.val < t then w i else 0

end CladeTriplets
