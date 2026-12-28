module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ThinBinets

abbrev Word (ι : Type) := ι → Fin 3

noncomputable instance wordFintype (ι : Type) [Fintype ι] : Fintype (Word ι) := by
  classical
  exact Pi.instFintype

noncomputable def agreement {ι : Type} [Fintype ι] (x y : Word ι) : ℕ := by
  classical
  exact ∑ i, if x i = y i then 1 else 0

noncomputable def potential {ι : Type} [Fintype ι] (a : ℝ) (x y : Word ι) : ℝ := by
  classical
  exact ∏ i, if x i = y i then a else 1

/-- A binary expression for a triangle-only level-1 profile. False is parallel
composition (tree type across children). True is ordered series composition. -/
inductive Expr (n : ℕ) where
  | leaf (label : Fin n)
  | join (series : Bool) (left right : Expr n)
  deriving DecidableEq, Repr

def Expr.leafCount {n : ℕ} : Expr n → ℕ
  | .leaf _ => 1
  | .join _ l r => l.leafCount + r.leafCount

def Expr.labels {n : ℕ} : Expr n → Finset (Fin n)
  | .leaf a => {a}
  | .join _ l r => l.labels ∪ r.labels

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- 0 is T(x,y), 1 is R(x;y), and 2 is R(y;x), with x < y.
The definition is total on expressions with repeated or missing labels.
Phylogenetic expressions use each label exactly once. -/
def Expr.colour {n : ℕ} : Expr n → Fin n → Fin n → Fin 3
  | .leaf _, _, _ => 0
  | .join s l r, x, y =>
      if x ∈ l.labels then
        if y ∈ l.labels then l.colour x y else if s then 1 else 0
      else if y ∈ l.labels then (if s then 2 else 0)
      else r.colour x y

def Expr.profile {n : ℕ} (t : Expr n) : Word (Pair n) :=
  fun p => t.colour p.val.1 p.val.2

abbrev Token (n : ℕ) := Fin n ⊕ Bool

def Expr.encode {n : ℕ} : Expr n → List (Token n)
  | .leaf a => [.inl a]
  | .join s l r => .inr s :: (l.encode ++ r.encode)

/-- Prefix decoding by a stack, read from right to left. Malformed words
also have a total interpretation. -/
def readStack {n : ℕ} : List (Token n) → List (Expr n)
  | [] => []
  | .inl a :: xs => .leaf a :: readStack xs
  | .inr s :: xs =>
      match readStack xs with
      | l :: r :: rest => .join s l r :: rest
      | _ => []

abbrev Code (n : ℕ) := List.Vector (Token n) (2 * n - 1)

def decodeProfile {n : ℕ} (c : Code n) : Word (Pair n) :=
  match readStack c.val with
  | t :: _ => t.profile
  | [] => fun _ => 0

/-- The positive exponential-moment margin obtained by choosing `a = 1 + ε`.
Its sign controls the asymptotic certificate. -/
noncomputable def momentGap (ε : ℝ) : ℝ :=
  (1 / 3 + ε) * Real.log (1 + ε) - Real.log ((3 + ε) / 3)

end ThinBinets
