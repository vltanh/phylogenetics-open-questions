import Mathlib

open scoped BigOperators

noncomputable section

namespace NCMQuartet

abbrev Leaf := Fin 4
abbrev State := Fin 4
abbrev Pattern := Leaf → State

inductive Split
  | s01 | s02 | s03
  deriving DecidableEq, Fintype

def cherries : Split → (Leaf × Leaf) × (Leaf × Leaf)
  | .s01 => ((0, 1), (2, 3))
  | .s02 => ((0, 2), (1, 3))
  | .s03 => ((0, 3), (1, 2))

def inLeft (s : Split) (i : Leaf) : Bool :=
  (i == (cherries s).1.1) || (i == (cherries s).1.2)

structure Edges where
  pendant : Leaf → ℝ
  internal : ℝ

def bounded (rho delta : ℝ) (e : Edges) : Prop :=
  (∀ i, rho ≤ e.pendant i ∧ e.pendant i ≤ 1 - delta) ∧
  rho ≤ e.internal ∧ e.internal ≤ 1 - delta

def transition (x : ℝ) (c d : State) : ℝ :=
  (1 - x) / 4 + (if c = d then x else 0)

def probability (s : Split) (e : Edges) (p : Pattern) : ℝ :=
  ∑ u : State, ∑ v : State,
    (1 / 4 : ℝ) * transition e.internal u v *
      ∏ i : Leaf, transition (e.pendant i) (if inLeft s i then u else v) (p i)

def tagAdd (a b : State) : State :=
  ⟨Nat.xor a.val b.val % 4, Nat.mod_lt _ (by decide)⟩

def character (a x : State) : ℝ :=
  if ((a.val &&& x.val).testBit 0) = ((a.val &&& x.val).testBit 1) then 1 else -1

def fourier (p : Pattern → ℝ) (tags : Pattern) : ℝ :=
  ∑ x : Pattern, p x * ∏ i : Leaf, character (tags i) (x i)

def expectedFourier (s : Split) (e : Edges) (tags : Pattern) : ℝ :=
  if tagAdd (tagAdd (tags 0) (tags 1)) (tagAdd (tags 2) (tags 3)) = 0 then
    (∏ i : Leaf, if tags i = 0 then 1 else e.pendant i) *
      (if tagAdd (tags (cherries s).1.1) (tags (cherries s).1.2) = 0 then 1 else e.internal)
  else 0

def pairMoment (s : Split) (e : Edges) (i j : Leaf) : ℝ :=
  fourier (probability s e) (fun k => if k = i ∨ k = j then 1 else 0)

def cmScore (r : Leaf → Leaf → ℝ) (s : Split) : ℝ :=
  r (cherries s).1.1 (cherries s).1.2 * r (cherries s).2.1 (cherries s).2.2

def ncmScore (p : Pattern → ℝ) (s : Split) : ℝ :=
  fourier p (fun i => if inLeft s i then 1 else 2)

def balancedInternal (l h : ℝ) : ℝ := 4 * h * l / (h + l)^2

def heteroEdges (s : Split) (l h : ℝ) (left right : Bool) : Edges where
  pendant i :=
    if inLeft s i then
      if (i == (cherries s).1.1) == left then h else l
    else
      if (i == (cherries s).2.1) == right then h else l
  internal := balancedInternal l h

def mixedLaw (s : Split) (l h : ℝ) (p : Pattern) : ℝ :=
  (∑ left : Bool, ∑ right : Bool, probability s (heteroEdges s l h left right) p) / 4

def cmLaw (s : Split) (rho delta : ℝ) (p : Pattern) : ℝ :=
  probability s ⟨fun _ => rho, 1 - delta⟩ p

def properMarginal (p : Pattern → ℝ) (subset : Finset Leaf) (x : Pattern) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : Pattern => ∀ i ∈ subset, y i = x i), p y

def sqDistance (p q : Pattern → ℝ) : ℝ :=
  ∑ x : Pattern, (p x - q x)^2

inductive Mechanism
  | cm | ncm

abbrev Sample (n : ℕ) := Fin n → Pattern

def CanRecover (m : Mechanism) (n : ℕ) (rho delta epsilon : ℝ) : Prop :=
  ∃ estimator : Sample n → Split → ℝ,
    (∀ data s, 0 ≤ estimator data s) ∧
    (∀ data, ∑ s : Split, estimator data s = 1) ∧
    ∀ (s : Split) (edges : Fin n → Edges),
      (∀ k, bounded rho delta (edges k)) →
      (match m with
        | .cm => ∀ i j, edges i = edges j
        | .ncm => True) →
      1 - epsilon ≤
        ∑ data : Sample n, estimator data s * ∏ i : Fin n, probability s (edges i) (data i)

def rate (power : ℕ) (rho delta epsilon : ℝ) : ℝ :=
  Real.log (1 / epsilon) / (rho^power * delta^2)

end NCMQuartet
