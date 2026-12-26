module
public import Mathlib.LinearAlgebra.Matrix.Rank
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

namespace KruskalLengthChallenge
open KruskalLength Module Submodule

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem length_eq_dimension [Module.Finite K V] (S : Submodule K V) :
    IsLeast {n | realizable S n} (finrank K S) := by sorry

end

section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Module.Finite K V]

theorem compression_spectrum (S : Submodule K V) (W : Type*) [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hM : finrank K W ≤ finrank K V) :
    compressedLengths S W = Set.Icc (finrank K S - (finrank K V - finrank K W))
      (min (finrank K S) (finrank K W)) := by sorry

end

section
variable {K : Type*} [Field K] {I M O : ℕ}

theorem matrix_spectrum (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    {n | ∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n} =
      Set.Icc (X.rank - (I-M)) (min X.rank M) := by sorry

theorem length_bound_iff (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    (∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (I-M) ≤ X.rank) ↔ I-M ≤ X.rank := by sorry

theorem three_identical_slabs (K : Type*) [Field K] :
    let X : Matrix (Fin 3) (Fin 1) K := fun _ _ => 1
    IsLeast {k | realizable (span K (Set.range X.col)) k} 1 ∧
    ¬ ∃ T : Matrix (Fin 1) (Fin 3) K, T.rank = 1 ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (3-1) ≤ 1 := by sorry

end

section
variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

theorem compress_to_zero_iff [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    0 ∈ compressedArrayBudgets (K := K) X W ↔
      finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W := by sorry

theorem conjecture_in_annihilable_range [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V)
    (hr : finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W)
    (L : ℕ) :
    (∃ m ∈ compressedArrayBudgets (K := K) X W, m + (finrank K V - finrank K W) ≤ L) ↔
      finrank K V - finrank K W ≤ L := by sorry

end

section
variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

theorem separated_compression [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    ts.length - (finrank K V - finrank K W) ∈
      compressedArrayBudgets (K := K) (represented ts) W := by sorry

theorem optimal_separated_iff [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) {L : ℕ}
    (hL : IsLeast {n | arrayRealizable (K := K) (represented ts) n} L)
    (optimal : ts.length ≤ L) :
    (∃ m ∈ compressedArrayBudgets (K := K) (represented ts) W,
      m + (finrank K V - finrank K W) ≤ L) ↔ finrank K V - finrank K W ≤ L := by sorry

end

end KruskalLengthChallenge
