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

namespace EntryRepair

variable {R C A P : Type}

def ConsistentPartition (M : Matrix R C A) (side : R → P) : Prop :=
  ∀ r s c a b, M r c = some a → M s c = some b → side r = side s → a = b

abbrev Vertex (R C : Type) := Sum R (R × C)

/-- A simple undirected graph: row anchors join their observed entries, and
opposite alleles in a column join each other. Missing-cell vertices are isolated. -/
def GraphAdj (M : Matrix R C Bool) : Vertex R C → Vertex R C → Prop
  | .inl _, .inl _ => False
  | .inl r, .inr (s,c) => r = s ∧ (M s c).isSome = true
  | .inr (r,c), .inl s => r = s ∧ (M r c).isSome = true
  | .inr (r,c), .inr (s,d) =>
      c = d ∧ ∃ a b, M r c = some a ∧ M s c = some b ∧ a ≠ b

def TwoColorable (M : Matrix R C Bool) : Prop :=
  ∃ color : Vertex R C → Bool, ∀ u v, GraphAdj M u v → color u ≠ color v

def Survives (mask : R → C → Bool) : Vertex R C → Prop
  | .inl _ => True
  | .inr (r,c) => mask r c = false

end EntryRepair

namespace EntryRepairChallenge

open EntryRepair

variable {R C A P : Type} [DecidableEq A]

theorem weighted_budget_equivalence (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) :
    RemovalBudget cells weight M P budget ↔ CorrectionBudget cells weight M P budget := by
  sorry

omit [DecidableEq A] in
theorem consistent_iff_fits [Inhabited A] (M : Matrix R C A) (side : R → P) :
    ConsistentPartition M side ↔ ∃ hap : P → C → A, Fits M side hap := by
  sorry

theorem erase_graph_induced (M : Matrix R C Bool) (mask : R → C → Bool)
    (u v : Vertex R C) :
    GraphAdj (erase M mask) u v ↔
      GraphAdj M u v ∧ Survives mask u ∧ Survives mask v := by
  sorry

theorem erased_graph_iff_assembly (M : Matrix R C Bool) (mask : R → C → Bool) :
    TwoColorable (erase M mask) ↔
      ∃ side : R → Bool, ∃ hap : Bool → C → Bool, Fits (erase M mask) side hap := by
  sorry

theorem removal_budget_iff_graph (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C Bool) (budget : Nat) :
    RemovalBudget cells weight M Bool budget ↔
      ∃ mask : R → C → Bool, TwoColorable (erase M mask) ∧
        cost cells weight M (erase M mask) ≤ budget := by
  sorry

end EntryRepairChallenge
