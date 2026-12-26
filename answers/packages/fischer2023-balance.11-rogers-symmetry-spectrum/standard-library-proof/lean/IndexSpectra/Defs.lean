module

public import IndexSpectra.Bits

@[expose] public section

namespace IndexSpectra
/-- A plane representative of a finite rooted full binary tree. -/
inductive Tree
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

/-- Rooted tree isomorphism, allowing exchange of daughters at each vertex. -/
def ShapeEq : Tree → Tree → Prop
  | .leaf, .leaf => True
  | .fork a b, .fork c d =>
      (ShapeEq a c ∧ ShapeEq b d) ∨ (ShapeEq a d ∧ ShapeEq b c)
  | _, _ => False

def leaves : Tree → Nat
  | .leaf => 1
  | .fork a b => leaves a + leaves b

/-- Rogers' number of internal vertices with unequal daughter leaf counts. -/
def rogers : Tree → Nat
  | .leaf => 0
  | .fork a b => rogers a + rogers b + if leaves a = leaves b then 0 else 1

/-- Number of internal vertices whose two rooted daughter shapes differ. -/
noncomputable def symmetry : Tree → Nat
  | .leaf => 0
  | .fork a b => symmetry a + symmetry b + @ite Nat (ShapeEq a b) (Classical.propDecidable _) 0 1

/-- The exact feasible index values at a fixed positive leaf count. -/
def Admissible (n k : Nat) : Prop :=
  (n = 1 ∧ k = 0) ∨
  (2 ≤ n ∧ weight n ≤ k+1 ∧ k+2 ≤ n ∧ (k=1 → weight n ≠ 1))

/-- Simultaneous realization, stronger than equality of the two spectra. -/
def Realizes (n k : Nat) : Prop :=
  ∃ t : Tree, leaves t = n ∧ rogers t = k ∧ symmetry t = k

/-- The attained values, as a predicate on natural numbers. -/
def spectrum (index : Tree → Nat) (n : Nat) : Nat → Prop :=
  fun k => ∃ t : Tree, leaves t=n ∧ index t=k

/-- Counts the distinct attainable values below n. The bounds prove that all
values of Rogers' and symmetry-node indices are below n. -/
noncomputable def spectrumCount (index : Tree → Nat) (n : Nat) : Nat := by
  classical
  exact ((List.range n).filter (fun k => decide (spectrum index n k))).length

end IndexSpectra
