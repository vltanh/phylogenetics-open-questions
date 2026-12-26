import Mathlib

noncomputable section

namespace Ambiguity
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

abbrev Pattern (α : Type*) := Fin 4 → α
abbrev Pair (α : Type*) := α × α
abbrev Law (α : Type*) := Pattern α → ℝ

def Probability {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def Stochastic {X Y : Type*} [Fintype Y] (K : Matrix Y X ℝ) : Prop :=
  (∀ y x, 0 ≤ K y x) ∧ ∀ x, ∑ y, K y x = 1

def applyKernel {X Y : Type*} [Fintype X] (K : Matrix Y X ℝ) (p : X → ℝ) : Y → ℝ :=
  K.mulVec p

def l1dist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := ∑ x, |p x - q x|

def productKernel {I α : Type*} [Fintype I] (M : I → Matrix α α ℝ) :
    Matrix (I → α) (I → α) ℝ := fun y x => ∏ i, M i (y i) (x i)

def seedMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  fun i _ => if i = u then 1 else 0

def codeVector {α : Type*} [DecidableEq α] (S : Finset α) (y : α) : ℝ :=
  if y ∈ S then 1/(S.card : ℝ) else 0

/-- The fractional vector assigned to the unordered set {x,u}. -/
def ambiguityMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (1 + seedMatrix u)

def inverseMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  (2 : ℝ) • (1 : Matrix α α ℝ) - seedMatrix u

def seeds {α : Type*} (u v : α) : Fin 4 → α := ![u,v,u,v]

def uniform {α : Type*} [Fintype α] : Law α :=
  fun _ => 1 / (Fintype.card α : ℝ) ^ 4

def pooled {α : Type*} [Fintype α] [DecidableEq α] (p : Law α) : Law α :=
  fun y => ∑ u, ∑ v, (1 / (Fintype.card α : ℝ)^2) *
    applyKernel (productKernel fun i => ambiguityMatrix (seeds u v i)) p y

def basePair {α : Type*} [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  fun i j => ((if i = j then (Fintype.card α : ℝ) else 0) + 3) /
    (4 * (Fintype.card α : ℝ)^2)

def inversePair {α : Type*} [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  fun i j => (if i = j then 4 * (Fintype.card α : ℝ) else 0) - 3

def baseWitness {α : Type*} [Fintype α] [DecidableEq α] : Law α :=
  fun x => basePair (x 0) (x 2) * basePair (x 1) (x 3)

def inverseBound (α : Type*) [Fintype α] : ℝ :=
  (Fintype.card α : ℝ)^2 * (16 * (Fintype.card α : ℝ) - 15)

def pairing0 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun x := ((x 0,x 1),(x 2,x 3))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

def pairing1 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.2.1,x.1.2,x.2.2]
  invFun x := ((x 0,x 2),(x 1,x 3))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

/-- Columns are ordered (3,2); this only permutes the usual 14|23 columns. -/
def pairing2 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.2.2,x.2.1,x.1.2]
  invFun x := ((x 0,x 3),(x 2,x 1))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

def flat {α : Type*} (e : (Pair α × Pair α) ≃ Pattern α) (p : Law α) :
    Matrix (Pair α) (Pair α) ℝ := fun i j => p (e (i,j))

def rankScore {X : Type*} [Fintype X] (r : ℕ) (A : Matrix X X ℝ) : ℝ :=
  Metric.infDist A {B : Matrix X X ℝ | B.rank ≤ r}

def jc {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) : Matrix α α ℝ :=
  fun y x => (if y = x then a else 0) + (1-a)/(Fintype.card α : ℝ)

def terminal {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) (p : Law α) : Law α :=
  applyKernel (productKernel fun _ : Fin 4 => jc a) p

end Ambiguity
