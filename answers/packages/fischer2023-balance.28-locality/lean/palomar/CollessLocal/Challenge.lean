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

namespace CollessLocalChallenge
open CollessLocal Finset

theorem comb_statistics (d i : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) :
    leaves (comb d i) = 1+i*(d-1) ∧
    size f (comb d i) = (leaves (comb d i):ℝ)*f 0 + (i:ℝ)*f d := by
  sorry

theorem parent_defect (D : Dissim) (f : ℕ → ℝ) (r : ℕ) (i : Fin r)
    (s : Fin r → Tree) (t u : Tree) :
    defect D f (.wrap r i s .hole) t u =
      D (List.ofFn fun j => size f (Function.update s i u j)) -
      D (List.ofFn fun j => size f (Function.update s i t j)) := by
  sorry

theorem duplicate_test (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hl : locality A D f) : homogeneous A f := by
  sorry

theorem size_substitution (f : ℕ → ℝ) (ctx : Context) (t u : Tree)
    (h : size f t = size f u) : size f (fill ctx t) = size f (fill ctx u) := by
  sorry

theorem leaf_size_formula (A : Set ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ d ∈ A, f d = ((d:ℝ)-1)*c) (t : Tree) (ht : good A t) :
    size f t = (leaves t:ℝ)*f 0 + ((leaves t:ℝ)-1)*c := by
  sorry

theorem homogeneous_local (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (hh : homogeneous A f) : locality A D f := by
  sorry

theorem comb_ratio (A : Set ℕ) (f : ℕ → ℝ) (hh : homogeneous A f)
    (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A) (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    ((q:ℝ)-1)*f p = ((p:ℝ)-1)*f q := by
  sorry

theorem locality_iff (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ)
    (ha : degrees A) (hd : faithful D) (hf : ∀ d, 0 ≤ f d) :
    locality A D f ↔ proportional A f := by
  sorry

theorem graft_unsound (A : Set ℕ) (D : Dissim) (f : ℕ → ℝ) (hd : faithful D)
    (ha : degrees A) (hl : locality A D f) (p q : ℕ)
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : ¬ sound A D f := by
  sorry

theorem pure_arity (r : ℕ) (hr : 2 ≤ r) (D : Dissim) (hd : faithful D)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    locality {r} D f ∧ (sound {r} D f ↔ 0 < f 0 + f r / ((r:ℝ)-1)) := by
  sorry

theorem first_bounds (D : Dissim) (hd : faithful D) (f : ℕ → ℝ)
    (hf : ∀ d, 0 ≤ f d) (k : ℕ) (hk : firstMismatch f k) :
    (∀ n ≤ k, ¬hasViolation D f n) ∧ hasViolation D f (2*k) := by
  sorry

theorem first_standard (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (k : ℕ)
    (hk : firstMismatch f k) :
    ∀ D ∈ [mdm,sampleVar,sampleSD], hasViolation D f (k+1) ∧
      ∀ n < k+1, ¬hasViolation D f n := by
  sorry

theorem first_discrete (k : ℕ) (hk : 3 ≤ k) :
    hasViolation discreteD (stepWeight k) (2*k) ∧
      ∀ n < 2*k, ¬hasViolation discreteD (stepWeight k) n := by
  sorry

theorem variance_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    sampleVar (List.ofFn (Function.update x i (x i+δ))) - sampleVar (List.ofFn x) =
    (2*δ*(x i - mean (List.ofFn x)))/((d:ℝ)-1) + δ^2/d := by
  sorry

theorem lipschitz_update (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (i : Fin d) (δ : ℝ) :
    let a := List.ofFn x
    let b := List.ofFn (Function.update x i (x i+δ))
    |mdm b-mdm a| ≤ |δ|/d ∧ |sampleSD b-sampleSD a| ≤ |δ|/Real.sqrt d := by
  sorry

theorem path_formula (r h : ℕ) (hr : 2 ≤ r) (f : ℕ → ℝ) (t u : Tree)
    (hx : f 0 ≤ size f t) (hδ : size f t ≤ size f u)
    (hα : 0 ≤ f r + ((r:ℝ)-1)*f 0) :
    let δ := size f u - size f t
    let α := f r + ((r:ℝ)-1)*f 0
    let ctx := path r (Nat.zero_lt_of_lt (show 1 < r from hr)) h
    defect mdm f ctx t u = h*δ/r ∧
      defect sampleSD f ctx t u = h*δ/Real.sqrt r ∧
      defect sampleVar f ctx t u =
        (h*(2*δ*(size f t-f 0)+δ^2)+α*δ*h*((h:ℝ)-1))/r := by
  sorry

theorem growth_upper (A : Set ℕ) (ha : degrees A) (haFin : A.Finite)
    (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) (t u : Tree)
    (ht : good A t) (hu : good A u) (he : leaves t = leaves u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∀ x ∈ properDefects A mdm f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleSD f t u n, x ≤ K*n) ∧
      (∀ x ∈ properDefects A sampleVar f t u n, x ≤ K*(n:ℝ)^2) := by
  sorry

end CollessLocalChallenge
