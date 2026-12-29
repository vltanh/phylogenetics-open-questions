module
public import Mathlib

@[expose] public section

open scoped BigOperators

namespace RowCrossover

abbrev RowTable (R : Type) (J : R → Type) := (r : R) → J r → ℝ
abbrev ScalarMask (R : Type) (J : R → Type) := (r : R) → J r → Bool

/-- A sampled uniform row choice followed by copying each complete row. -/
def liftRowMask {R : Type} {J : R → Type} (choose : R → Bool) : ScalarMask R J :=
  fun r _ => choose r

/-- A row mask with the selected parent alternating across sampled cut boundaries. -/
def intervalMask (first : Bool) (cuts : Finset ℕ) (row : ℕ) : Bool :=
  if (cuts.filter (fun cut => cut ≤ row)).card % 2 = 0 then first else !first

def RowConstant {R : Type} {J : R → Type} (m : ScalarMask R J) : Prop :=
  ∀ r j k, m r j = m r k

def complement {R : Type} {J : R → Type} (m : ScalarMask R J) : ScalarMask R J :=
  fun r j => !(m r j)

def breed {R : Type} {J : R → Type} (m : ScalarMask R J)
    (x y : RowTable R J) : RowTable R J :=
  fun r j => cond (m r j) (y r j) (x r j)

noncomputable def rowMass {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (x : RowTable R J) (r : R) : ℝ :=
  ∑ j, x r j

def RawValid {R : Type} {J : R → Type} [∀ r, Fintype (J r)] (x : RowTable R J) : Prop :=
  (∀ r j, 0 ≤ x r j) ∧ ∀ r, 0 < rowMass x r

def Stochastic {R : Type} {J : R → Type} [∀ r, Fintype (J r)] (x : RowTable R J) : Prop :=
  (∀ r j, 0 ≤ x r j) ∧ ∀ r, rowMass x r = 1

noncomputable def normalize {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (x : RowTable R J) : RowTable R J :=
  fun r j => x r j / rowMass x r

def WithinBox {R : Type} {J : R → Type} (lo hi x : RowTable R J) : Prop :=
  ∀ r j, lo r j ≤ x r j ∧ x r j ≤ hi r j

abbrev Supports (V : Type) := Bool → V → Finset V

def selectedSupport {V : Type} (S : Supports V) (m : V → Bool) (s : V) : Finset V :=
  S (m s) s

def arc {V : Type} (S : V → Finset V) (t s u : V) : Prop :=
  s ≠ t ∧ u ∈ S s

def unionArc {V : Type} (S : Supports V) (t s u : V) : Prop :=
  arc (S false) t s u ∨ arc (S true) t s u

/-- The support-graph criterion for almost-sure termination in a finite chain. -/
def EndsFrom {V : Type} (S : V → Finset V) (t b : V) : Prop :=
  ∀ s, Relation.ReflTransGen (arc S t) b s → Relation.ReflTransGen (arc S t) s t

def Trap {V : Type} (S : Supports V) (t : V) (A : Finset V) : Prop :=
  t ∉ A ∧ ∀ s ∈ A, ∃ parent, S parent s ⊆ A

noncomputable def greatestTrap {V : Type} [Fintype V] (S : Supports V) (t : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun s => ∃ A, Trap S t A ∧ s ∈ A)

def BothEscape {V : Type} (S : Supports V) (A : Finset V) (s : V) : Prop :=
  ∀ parent, ∃ u ∈ S parent s, u ∉ A

end RowCrossover
