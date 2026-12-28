module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace CollessLocal
open Finset
attribute [local instance] Classical.propDecidable

inductive Tree where
  | leaf
  | node (d : ℕ) (child : Fin d → Tree)

def good (A : Set ℕ) : Tree → Prop
  | .leaf => True
  | .node d s => d ∈ A ∧ ∀ i, good A (s i)

def leaves : Tree → ℕ
  | .leaf => 1
  | .node _ s => ∑ i, leaves (s i)

def size (f : ℕ → ℝ) : Tree → ℝ
  | .leaf => f 0
  | .node d s => f d + ∑ i, size f (s i)

abbrev Dissim := List ℝ → ℝ

def identical (xs : List ℝ) := ∀ x ∈ xs, ∀ y ∈ xs, x = y

def faithful (D : Dissim) : Prop :=
  (∀ xs ys, xs.Perm ys → D xs = D ys) ∧
  (∀ xs, xs ≠ [] → 0 ≤ D xs) ∧ ∀ xs, xs ≠ [] → (D xs = 0 ↔ identical xs)

def score (D : Dissim) (f : ℕ → ℝ) : Tree → ℝ
  | .leaf => 0
  | .node _ s => (∑ i, score D f (s i)) + D (List.ofFn fun i => size f (s i))

inductive Context where
  | hole
  | wrap (d : ℕ) (slot : Fin d) (others : Fin d → Tree) (within : Context)

def fill : Context → Tree → Tree
  | .hole, t => t
  | .wrap d i s inner, t => .node d (Function.update s i (fill inner t))

def admissible (A : Set ℕ) : Context → Prop
  | .hole => True
  | .wrap d i s inner => d ∈ A ∧ (∀ j, j ≠ i → good A (s j)) ∧ admissible A inner

def defect (D : Dissim) (f : ℕ → ℝ) (ctx : Context) (t u : Tree) :=
  score D f (fill ctx u) - score D f (fill ctx t) - (score D f u - score D f t)

def locality (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) :=
  ∀ ctx t u, admissible A ctx → good A t → good A u → leaves t = leaves u →
    defect D f ctx t u = 0

def homogeneous (A : Set ℕ) (f : ℕ → ℝ) :=
  ∀ t u, good A t → good A u → leaves t = leaves u → size f t = size f u

def degrees (A : Set ℕ) := A.Nonempty ∧ ∀ d ∈ A, 2 ≤ d
def allDegrees : Set ℕ := {d | 2 ≤ d}
def proportional (A : Set ℕ) (f : ℕ → ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ d ∈ A, f d = ((d:ℝ)-1)*c

def star (d : ℕ) := Tree.node d fun _ => .leaf
def comb (d : ℕ) : ℕ → Tree
  | 0 => .leaf
  | i+1 => .node d (fun j => if j.val = 0 then comb d i else .leaf)

inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | node {p q : ℕ} {s : Fin p → Tree} {t : Fin q → Tree}
      (perm : Fin p ≃ Fin q) (h : ∀ i, Iso (s i) (t (perm i))) :
      Iso (.node p s) (.node q t)

def fully : Tree → Prop
  | .leaf => True
  | .node _ s => (∀ i, fully (s i)) ∧ ∀ i j, Iso (s i) (s j)

def sound (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) :=
  ∀ t, good A t → (score D f t = 0 ↔ fully t)

def hasViolation (D : Dissim) (f : ℕ → ℝ) (n : ℕ) :=
  ∃ ctx t u, admissible allDegrees ctx ∧ good allDegrees t ∧ good allDegrees u ∧
    leaves t = leaves u ∧ leaves (fill ctx t) = n ∧ defect D f ctx t u ≠ 0

def firstMismatch (f : ℕ → ℝ) (k : ℕ) :=
  3 ≤ k ∧ f k ≠ ((k:ℝ)-1)*f 2 ∧ ∀ d, 2 ≤ d → d < k → f d = ((d:ℝ)-1)*f 2

def stepWeight (k : ℕ) (d : ℕ) : ℝ := if d=0 ∨ d=k then 1 else 0
def discreteD (xs : List ℝ) : ℝ := if identical xs then 0 else 1

def mean (xs : List ℝ) : ℝ := xs.sum / (xs.length:ℝ)
def sampleVar (xs : List ℝ) : ℝ :=
  ((xs.map fun x => (x-mean xs)^2).sum) / ((xs.length:ℝ)-1)
def sampleSD (xs : List ℝ) : ℝ := Real.sqrt (sampleVar xs)
/-- For an even-length list, every point between the two middle order statistics
    minimizes the sum of absolute deviations. We use the upper middle value. -/
def mdm (xs : List ℝ) : ℝ :=
  let med := ((xs.mergeSort (fun a b => decide (a ≤ b)))[xs.length/2]?).getD 0
  ((xs.map fun x => |x-med|).sum) / (xs.length:ℝ)

def path (r : ℕ) (hr : 0 < r) : ℕ → Context
  | 0 => .hole
  | h+1 => .wrap r ⟨0,hr⟩ (fun _ => .leaf) (path r hr h)

def properDefects (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) (t u : Tree) (n : ℕ) : Set ℝ :=
  {x | ∃ ctx, admissible A ctx ∧ leaves (fill ctx t) ≤ n ∧ x = |defect D f ctx t u|}

end CollessLocal
-- END SHARED DEFINITIONS
