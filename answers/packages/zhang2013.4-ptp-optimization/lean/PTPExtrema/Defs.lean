import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace PTPExtrema

/-- A rooted binary tree; each fork stores its two outgoing branch lengths. -/
inductive Tree where
  | leaf : Tree
  | fork (a b : ℝ) (left right : Tree) : Tree

/-- An actual rooted, full-binary speciation subtree, specified by stop/split decisions. -/
inductive Cut : Tree → Type where
  | stop (t : Tree) : Cut t
  | split {a b : ℝ} {l r : Tree} (left : Cut l) (right : Cut r) :
      Cut (Tree.fork a b l r)

abbrev Summary := ℕ × ℝ

def internal : Tree → ℕ
  | .leaf => 0
  | .fork _ _ l r => internal l + internal r + 1

def totalLength : Tree → ℝ
  | .leaf => 0
  | .fork a b l r => totalLength l + totalLength r + a + b

/-- The first coordinate counts expanded internal nodes, hence half the speciation edges. -/
def merge (a b : ℝ) (x y : Summary) : Summary :=
  (x.1 + y.1 + 1, x.2 + y.2 + a + b)

def stats : {t : Tree} → Cut t → Summary
  | _, .stop _ => (0, 0)
  | _, @Cut.split a b _ _ x y => merge a b (stats x) (stats y)

def speciesCount : {t : Tree} → Cut t → ℕ
  | _, .stop _ => 1
  | _, .split x y => speciesCount x + speciesCount y

noncomputable def join (a b : ℝ) (A B : Finset Summary) : Finset Summary := by
  classical
  exact insert (0, 0) ((A ×ˢ B).image (fun p => merge a b p.1 p.2))

noncomputable def allStats : Tree → Finset Summary
  | .leaf => {(0, 0)}
  | .fork a b l r => join a b (allStats l) (allStats r)

/-- Keep both length extrema at every expanded-node count. -/
noncomputable def trim (A : Finset Summary) : Finset Summary := by
  classical
  exact A.filter (fun x =>
    (∀ y ∈ A, y.1 = x.1 → x.2 ≤ y.2) ∨
    (∀ y ∈ A, y.1 = x.1 → y.2 ≤ x.2))

noncomputable def table : Tree → Finset Summary
  | .leaf => {(0, 0)}
  | .fork a b l r => trim (join a b (table l) (table r))

/-- Retained summaries are feasible and bracket every original summary at its count. -/
def Envelope (A B : Finset Summary) : Prop :=
  B ⊆ A ∧ ∀ x ∈ A, ∃ lo ∈ B, ∃ hi ∈ B,
    lo.1 = x.1 ∧ hi.1 = x.1 ∧ lo.2 ≤ x.2 ∧ x.2 ≤ hi.2

/-- Actual two-rate exponential log likelihood, with any count-only penalty. -/
noncomputable def logScore (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ) (x : Summary) : ℝ :=
  (2 * x.1 : ℕ) * Real.log rs - rs * x.2 +
  (2 * internal t - 2 * x.1 : ℕ) * Real.log rc - rc * (totalLength t - x.2) -
  penalty x.1

/-- An arbitrary fixed admissible rate set, including positivity or rate order if desired. -/
def UpperBound (t : Tree) (A : Finset Summary) (admissible : ℝ → ℝ → Prop)
    (penalty : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ x ∈ A, ∀ rs rc, admissible rs rc → logScore t penalty rs rc x ≤ u

/-- Number of count-pairs in the dense min/max recurrence. -/
def pairWork : Tree → ℕ
  | .leaf => 0
  | .fork _ _ l r => pairWork l + pairWork r + (internal l + 1) * (internal r + 1)

end PTPExtrema
-- END SHARED DEFINITIONS
