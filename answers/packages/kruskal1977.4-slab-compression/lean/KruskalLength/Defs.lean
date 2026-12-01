module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace KruskalLength
open Module Submodule

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- Inputs are a first-mode covector and one scalar from the second mode. -/
abbrev Input := Dual K V × K

/-- The first-mode linear input with coefficient vector a. -/
def readInput (a : V) : Input K V → K := fun p => p.1 a

/-- All free affine combinations of the input coordinates. -/
def initial : Submodule K (Input K V → K) :=
  span K (Set.range (readInput K V) ∪ {fun _ => 1, Prod.snd})

/-- After each multiplication, arbitrary linear combinations are free. -/
inductive Steps {P : Type*} (free : Submodule K (P → K)) :
    ℕ → Submodule K (P → K) → Prop
  | start : Steps free 0 free
  | gate {n R} (prev : Steps free n R) {f g} (hf : f ∈ R) (hg : g ∈ R) :
      Steps free (n + 1) (R ⊔ span K {f * g})

abbrev Registers := Steps K (initial K V)

/-- All scalar outputs with coefficient vectors in S are available. -/
def output : V →ₗ[K] (Input K V → K) where
  toFun a := fun p => p.1 a * p.2
  map_add' a b := by ext p; simp [add_mul]
  map_smul' c a := by ext p; simp [mul_assoc]

variable {K V}
def realizable (S : Submodule K V) (n : ℕ) : Prop :=
  ∃ R, Registers K V n R ∧ S.map (output K V) ≤ R

/-- Minimum multiplication counts after a full-row-rank first-mode compression into W. -/
def compressedLengths (S : Submodule K V) (W : Type*) [AddCommGroup W] [Module K W] :
    Set ℕ := {n | ∃ T : V →ₗ[K] W, Function.Surjective T ∧ IsLeast {k | realizable (S.map T) k} n}

/-- For several right inputs, the array is a family of first-mode coefficient vectors. -/
abbrev ArrayInput (K V J : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Dual K V × (J → K)

def arrayInitial (J : Type*) : Submodule K (ArrayInput K V J → K) :=
  span K (Set.range (fun a : V => fun p : ArrayInput K V J => p.1 a) ∪
    Set.range (fun j : J => fun p : ArrayInput K V J => p.2 j) ∪ {fun _ => 1})

def arrayValue {J O : Type*} [Fintype J] (X : J → O → V) (o : O)
    (p : ArrayInput K V J) : K := ∑ j, p.1 (X j o) * p.2 j

def arrayRealizable {J O : Type*} [Fintype J] (X : J → O → V) (n : ℕ) : Prop :=
  ∃ R, Steps K (arrayInitial J) n R ∧ ∀ o, arrayValue (K := K) X o ∈ R

def coefficients {J O : Type*} (X : J → O → V) : Submodule K V :=
  span K (Set.range (fun jo : J × O => X jo.1 jo.2))

def compressedArrayBudgets {J O : Type*} [Fintype J] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] : Set ℕ :=
  {n | ∃ T : V →ₗ[K] W, Function.Surjective T ∧ arrayRealizable (K := K) (fun j o => T (X j o)) n}

/-- One separated product: a first-input form, a second-input form and output weights. -/
structure Term (V J O K : Type*) where
  left : V
  right : J → K
  weight : O → K

def represented {J O : Type*} (ts : List (Term V J O K)) (j : J) (o : O) : V :=
  (ts.map (fun t => (t.weight o * t.right j) • t.left)).sum

end KruskalLength
-- END SHARED DEFINITIONS
