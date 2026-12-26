import Mathlib

/-! Concrete definitions. No extremal bound or recurrence is an assumption. -/
namespace FourLeaf
open scoped BigOperators

noncomputable def moment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, x i ^ k

noncomputable def form {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  c * moment x 1 ^ 4 - 6 * moment x 1 ^ 2 * moment x 2 +
  12 * moment x 1 * moment x 3 + 6 * moment x 2 ^ 2 - (12+c)*moment x 4

noncomputable def cross {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (moment x 1 ^ 2 * moment x 2 - 2 * moment x 1 * moment x 3 +
    2 * moment x 4 - moment x 2 ^ 2 - moment x 1 ^ 3 +
    3 * moment x 1 * moment x 2 - 2 * moment x 3) / 4

/-- Ordered child positions are bookkeeping only: all invariants are symmetric. -/
inductive Tree where
  | leaf : Tree
  | node (arity : ℕ) (child : Fin arity → Tree) : Tree

@[simp] def leaves : Tree → ℕ
  | .leaf => 1
  | .node _ child => ∑ i, leaves (child i)

/-- A topological d-ary tree has between two and d children at every internal node. -/
def Valid (d : ℕ) : Tree → Prop
  | .leaf => True
  | .node k child => 2 ≤ k ∧ k ≤ d ∧ ∀ i, Valid d (child i)

/-- Number of unordered pairs chosen from different root branches. -/
noncomputable def branchPairs {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i< j then x i*x j else 0

/-- Explicit (2,1,1) leaf allocation at the root: choose the double branch,
choose two leaves there, and choose one leaf from each of two other branches. -/
noncomputable def rootAlloc {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  ∑ i, ((a i).choose 2 : ℝ) *
    branchPairs (fun j => if j=i then 0 else (a j : ℝ))

/-- Primitive root allocation count for occurrences of the four-leaf target.
The one-branch case recurses; the only other valid allocation is (2,1,1). -/
noncomputable def copies : Tree → ℝ
  | .leaf => 0
  | .node _ child => (∑ i, copies (child i)) + rootAlloc (fun i => leaves (child i))

/-- Quartic potential deficit, additive up to explicit local penalties. -/
noncomputable def deficit (c : ℝ) (T : Tree) : ℝ :=
  c*((leaves T : ℝ)^4-(leaves T : ℝ))-24*copies T

noncomputable def normalized (T : Tree) : ℝ :=
  24 * copies T / (leaves T : ℝ)^4

noncomputable def density (T : Tree) : ℝ :=
  24 * copies T / ((leaves T : ℝ) * ((leaves T : ℝ)-1) *
    ((leaves T : ℝ)-2) * ((leaves T : ℝ)-3))

@[simp] def complete (r : ℕ) : ℕ → Tree
  | 0 => .leaf
  | h+1 => .node r (fun _ => complete r h)

/-- Limits of ordinary leaf-subset densities along growing valid trees. -/
def limitDensitiesOf (P : Tree → Prop) : Set ℝ :=
  {a | ∃ T : ℕ → Tree, (∀ h, P (T h)) ∧
    Filter.Tendsto (fun h => leaves (T h)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun h => density (T h)) Filter.atTop (nhds a)}

def limitDensities (d : ℕ) : Set ℝ := limitDensitiesOf (Valid d)

def allLimitDensities : Set ℝ := limitDensitiesOf (fun T => ∃d, Valid d T)

end FourLeaf
