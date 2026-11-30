import Mathlib

/-!
Theorem-free definitions for the rational Colless obstruction.
The child positions in `Tree` are a concrete representation only: `Iso` permits
arbitrary bijections of child positions, and symmetry is defined using `Iso`.
-/

-- BEGIN SHARED DEFINITIONS
namespace CollessObstruction

inductive Tree : Type
  | node (arity : ℕ) (child : Fin arity → Tree) : Tree

inductive Iso : Tree → Tree → Prop
  | node {m n : ℕ} {c : Fin m → Tree} {d : Fin n → Tree}
      (e : Fin m ≃ Fin n) (h : ∀ i, Iso (c i) (d (e i))) :
      Iso (.node m c) (.node n d)

def Valid : Tree → Prop
  | .node n c => (n = 0 ∨ 2 ≤ n) ∧ ∀ i, Valid (c i)

def DegreeFour : Tree → Prop
  | .node n c => n ≤ 4 ∧ ∀ i, DegreeFour (c i)

def FullySymmetric : Tree → Prop
  | .node _ c => (∀ i, FullySymmetric (c i)) ∧ ∀ i j, Iso (c i) (c j)

def leaves : Tree → ℕ
  | .node n c => if n = 0 then 1 else ∑ i, leaves (c i)

def fsize (f : ℕ → ℝ) : Tree → ℝ
  | .node n c => f n + ∑ i, fsize f (c i)

abbrev Dissimilarity := (n : ℕ) → (Fin n → ℝ) → ℝ

/-- This is the only property of a dissimilarity used by the obstruction. -/
def ZeroOnConstants (D : Dissimilarity) : Prop :=
  ∀ n x, D n (fun _ => x) = 0

/-- The original index: local dissimilarity plus the children's indices. -/
def index (D : Dissimilarity) (f : ℕ → ℝ) : Tree → ℝ
  | .node n c =>
      if n = 0 then 0 else D n (fun i => fsize f (c i)) + ∑ i, index D f (c i)

def Sound (D : Dissimilarity) (f : ℕ → ℝ) : Prop :=
  ∀ T, Valid T → (index D f T = 0 ↔ FullySymmetric T)

def leaf : Tree := .node 0 Fin.elim0

def regular : List ℕ → Tree
  | [] => leaf
  | d :: w => .node d (fun _ => regular w)

def join (T U : Tree) : Tree := .node 2 (fun i => if i = 0 then T else U)

def Allowed (w : List ℕ) : Prop := ∀ d ∈ w, d = 2 ∨ d = 3 ∨ d = 4

def wordWeight (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => f 0
  | d :: w => f d + d * wordWeight f w

def realWordWeight (f : ℕ → ℝ) : List ℕ → ℝ
  | [] => f 0
  | d :: w => f d + d * realWordWeight f w

/-- A common scale after subtracting a multiple of degree minus one.
The leaf weight is unrestricted. -/
def AffineCommensurable (f : ℕ → ℝ) : Prop :=
  ∃ b c : ℝ, ∃ g : ℕ → ℕ, g 0 = 0 ∧
    ∀ k, (k = 2 ∨ k = 3 ∨ k = 4) →
      f k = b * ((k : ℝ) - 1) + c * g k

def blockProduct : ℕ := 110075314176
def blockCount : ℕ := 110418503325

def coefficient (f : ℕ → ℕ) : ℕ := f 0 + f 2 + f 3 + f 4
def repetitions (f : ℕ → ℕ) : ℕ := blockProduct * coefficient f + 1

end CollessObstruction
-- END SHARED DEFINITIONS
