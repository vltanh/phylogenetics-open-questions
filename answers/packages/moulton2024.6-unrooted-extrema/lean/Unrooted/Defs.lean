module

public import Mathlib

@[expose] public section

namespace Unrooted

open scoped BigOperators
noncomputable section

/-- An actual finite rooted tree. Validity forbids unary and empty internal vertices. -/
inductive Twig where
  | tip : Twig
  | join (arity : ℕ) (children : Fin arity → Twig) : Twig

def Twig.leaves : Twig → ℕ :=
  Twig.rec 1 (fun _ _ childCounts => ∑ i, childCounts i)

def Twig.Valid : Twig → Prop :=
  Twig.rec True (fun k _ childValid => 2 ≤ k ∧ ∀ i, childValid i)

/-- Follow the unique path from a focal leaf to a marked edge. At each internal
vertex, retain every off-path rooted subtree. `cut far` retains the far component.
The focal leaf itself is implicit. Thus a step vertex has degree k+2. -/
inductive View where
  | cut (far : Twig) : View
  | step (k : ℕ) (side : Fin k → Twig) (next : View) : View

def View.Valid : View → Prop
  | .cut far => far.Valid
  | .step k side next => 1 ≤ k ∧ (∀ i, (side i).Valid) ∧ next.Valid

def View.near : View → ℕ
  | .cut _ => 1
  | .step _ side next => next.near + ∑ i, (side i).leaves

def View.far : View → ℕ
  | .cut far => far.leaves
  | .step _ _ next => next.far

def View.product : View → ℕ
  | .cut _ => 1
  | .step k _ next => (k+1) * next.product

def View.taxa (v : View) : ℕ := v.near + v.far

/-- The Pauplin coefficient follows Equation (19) of Wicke and Steel. -/
def pa (v : View) : ℝ := 1 / (2 * (v.product : ℝ))

def fp (v : View) : ℝ := 1 / (2 * (v.near : ℝ))

def paRatio (n : ℕ) : ℝ := ((n-1 : ℕ) : ℝ) / 2

def fpRatio (n : ℕ) : ℝ := (2 : ℝ) ^ (n-2) / ((n-1 : ℕ) : ℝ)

def paGap (n : ℕ) : ℝ := 1/4 - 1/(2 * ((n-1 : ℕ) : ℝ))

def fpGap (n : ℕ) : ℝ :=
  if n ≤ 3 then 0 else if n = 4 then 1/24 else if n = 5 then 1/16 else 11/160

def score {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View) (w : E → ℝ) : ℝ :=
  ∑ e, w e * a (v e)

/-- A rooted star. The one-leaf case has no internal vertex. -/
def Twig.star (k : ℕ) : Twig :=
  if k = 1 then .tip else .join k (fun _ => .tip)

/-- A binary path with k off-path leaves and a prescribed far subtree. -/
def comb : ℕ → Twig → View
  | 0, t => .cut t
  | k+1, t => .step 1 (fun _ => .tip) (comb k t)

/-- One path vertex, one off-path subtree with c-1 leaves, and f far leaves. -/
def shortView (c f : ℕ) : View :=
  .step 1 (fun _ => Twig.star (c-1)) (.cut (Twig.star f))

def fan {k : ℕ} (t : Twig) (s : Fin k → Twig) : Fin (k+1) → Twig :=
  Fin.cons (α := fun _ => Twig) t s

def View.branch : View → Twig → Twig
  | .cut _, t => t
  | .step k s v, t => v.branch (.join (k+1) (fan t s))

def View.append : View → View → View
  | .cut _, w => w
  | .step k s v, w => .step k s (v.append w)

def leftView {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig) : View :=
  .step (k+1) (fan (v.branch .tip) s) (.cut t)

def rightView {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig) : View :=
  v.append (.step (k+1) (fan .tip s) (.cut t))

def raiseEdge {E : Type*} [DecidableEq E] (w : E → ℝ) (j : E) (t : ℝ) (e : E) : ℝ :=
  w e + if e = j then t else 0

end
end Unrooted
