module
public import CompleteMDC.Defs
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

inductive Tree (A : Type) where
  | leaf (x : A)
  | fork (l r : Tree A)

variable {A : Type}

def size : Tree A → ℕ
  | .leaf _ => 1
  | .fork l r => size l + size r

def levels : Tree A → ℕ
  | .leaf _ => 0
  | .fork l r => levels l + levels r + size l + size r

def uniform : Tree A → Prop
  | .leaf _ => True
  | .fork l r => size l = size r ∧ uniform l ∧ uniform r

def disciplined (p : Tree A → ℕ) : Tree A → Prop
  | .leaf _ => True
  | .fork l r => size l = size r ∧ p l = 0 ∧ p r = 0 ∧ disciplined p l ∧ disciplined p r

def nominal (n k : ℝ) : ℝ := k*(k-1)/(4*(n-1))

def penalty (n k v : ℝ) := nominal n k - v

def admissible (n k : ℝ) (p : ℕ) (v : ℝ) :=
  4*(p:ℝ) ≤ k^2 ∧
  (p = 0 → v = nominal n k) ∧
  v ≤ nominal n k + p/(2*(n-1))*excess (k/(2*n))

def localData (n : ℝ) (p : Tree A → ℕ) (v : Tree A → ℝ) (t : Tree A) :=
  admissible n (size t) (p t) (v t)

def validData (n : ℝ) (p : Tree A → ℕ) (v : Tree A → ℝ) : Tree A → Prop
  | .leaf _ => True
  | .fork l r => localData n p v l ∧ localData n p v r ∧ validData n p v l ∧ validData n p v r

def proper (v : Tree A → ℝ) : Tree A → ℝ
  | .leaf _ => 0
  | .fork l r => proper v l + proper v r + ((size l : ℝ) - 1 - v l) + ((size r : ℝ) - 1 - v r)

def ideal (n k : ℝ) := target n k - cost n k

def tight (p q : ℕ) (a b : ℝ) := a = b ∧ p = 0 ∧ q = 0

end CompleteMDC
