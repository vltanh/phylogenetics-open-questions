module

public import Std

@[expose] public section

set_option autoImplicit false

namespace EntryRepair

abbrev Matrix (R C A : Type) := R → C → Option A

variable {R C A P : Type}

/-- A row is assigned to one haplotype; every observed allele must agree. -/
def Fits (M : Matrix R C A) (side : R → P) (hap : P → C → A) : Prop :=
  ∀ r c a, M r c = some a → hap (side r) c = a

/-- Corrections preserve the set of observed cells. -/
def SameSupport (M N : Matrix R C A) : Prop :=
  ∀ r c, M r c = none ↔ N r c = none

/-- Remove exactly those observed entries selected by a Boolean mask. -/
def erase (M : Matrix R C A) (mask : R → C → Bool) : Matrix R C A :=
  fun r c => if mask r c then none else M r c

/-- Correct every observed cell to the allele supplied by a proposed assembly. -/
def repair (M : Matrix R C A) (side : R → P) (hap : P → C → A) : Matrix R C A :=
  fun r c => (M r c).map (fun _ => hap (side r) c)

def changeMask [DecidableEq A] (M N : Matrix R C A) : R → C → Bool :=
  fun r c => decide (M r c ≠ N r c)

/-- Cost of actual changed cells in a finite coordinate list. In a matrix
application this list enumerates each cell once. Repeated cells are also allowed
and behave as repeated nonnegative weights. -/
def cost [DecidableEq A] (cells : List (R × C)) (weight : R → C → Nat)
    (M N : Matrix R C A) : Nat :=
  match cells with
  | [] => 0
  | (r, c) :: rest =>
      (if M r c = N r c then 0 else weight r c) + cost rest weight M N

def RemovalBudget [DecidableEq A] (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) : Prop :=
  ∃ mask : R → C → Bool, ∃ side : R → P, ∃ hap : P → C → A,
    Fits (erase M mask) side hap ∧ cost cells weight M (erase M mask) ≤ budget

def CorrectionBudget [DecidableEq A] (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) : Prop :=
  ∃ N : Matrix R C A, ∃ side : R → P, ∃ hap : P → C → A,
    SameSupport M N ∧ Fits N side hap ∧ cost cells weight M N ≤ budget

end EntryRepair
