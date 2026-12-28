import Mathlib

/-!
Definitions for the finite B₂ variance problem.  Theorem declarations are absent:
the marked block is copied verbatim into the independent Challenge.
All expectations are exact rational finite averages of actual binary trees.
-/
-- BEGIN SHARED DEFINITIONS
namespace B2Variance

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

/-- Rooted isomorphism allowing the two children to be exchanged independently. -/
inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | keep {a b c d : Tree} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | swap {a b c d : Tree} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

def nodes : Tree → ℕ
  | .leaf => 0
  | .fork a b => nodes a + nodes b + 1

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

/-- Base-two B₂; the root decomposition of Shannon entropy. -/
def entropy : Tree → ℚ
  | .leaf => 0
  | .fork a b => 1 + (entropy a + entropy b) / 2

/-- Sum of squared root-to-leaf probabilities. -/
def collision : Tree → ℚ
  | .leaf => 1
  | .fork a b => (collision a + collision b) / 4

/-- One entry for each leaf, retaining multiplicities of equal resulting shapes. -/
def grow : Tree → List Tree
  | .leaf => [.fork .leaf .leaf]
  | .fork a b => (grow a).map (fun u => .fork u b) ++
      (grow b).map (fun v => .fork a v)

def total {α : Type*} : List α → (α → ℚ) → ℚ
  | [], _ => 0
  | x :: xs, f => f x + total xs f

/-- `yule k` is the law after k uniformly chosen leaf splits (k+1 leaves). -/
def yule : ℕ → (Tree → ℚ) → ℚ
  | 0, f => f .leaf
  | k + 1, f => yule k (fun t => total (grow t) f / (k + 1 : ℚ))

/-- Every plane binary tree with n internal vertices, in root-decomposition order. -/
def shapes : ℕ → List Tree
  | 0 => [.leaf]
  | n + 1 => (List.finRange (n + 1)).flatMap fun i =>
      ((shapes i.val).product (shapes (n - i.val))).map (fun p => .fork p.1 p.2)
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals omega

def treeTotal (n : ℕ) (f : Tree → ℚ) : ℚ := total (shapes n) f

/-- Uniform law on plane trees. The independent source PDA law is defined below;
    PDABridge proves equality after taking a random orientation. -/
def uniform (n : ℕ) (f : Tree → ℚ) : ℚ :=
  treeTotal n f / (catalan n : ℚ)

/-- Number (2n-1)!! of unordered rooted binary trees on n+1 distinct labels.
    At n=0 this implements the conventional (-1)!! = 1. -/
def labelledCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * labelledCount n

/-- The source PDA kernel, in internal-vertex coordinates. -/
def pdaSplit (a b : ℕ) : ℚ :=
  ((a + b + 2).choose (a + 1) : ℚ) * labelledCount a * labelledCount b /
    (2 * (labelledCount (a + b + 1) : ℚ))

/-- Independent Markov-branching construction using the source PDA split law. -/
def pda : ℕ → (Tree → ℚ) → ℚ
  | 0, f => f .leaf
  | n + 1, f => ∑ i : Fin (n + 1), pdaSplit i.val (n - i.val) *
      pda i.val (fun a => pda (n - i.val) (fun b => f (.fork a b)))
termination_by n _ => n
decreasing_by all_goals omega

def variance (E : (Tree → ℚ) → ℚ) : ℚ :=
  E (fun t => entropy t ^ 2) - E entropy ^ 2

def harmonic (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1 / (i + 1 : ℚ)

def harmonic2 (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, 1 / (i + 1 : ℚ) ^ 2

def centralFactor (n : ℕ) : ℚ := (Nat.centralBinom n : ℚ) / 4 ^ n

def dRec : ℕ → ℚ
  | 0 => 1
  | n + 1 => (catalan n : ℚ) - dRec n / 2

/-- A nonrecursive finite Catalan sum. -/
def dClosed (n : ℕ) : ℚ :=
  (-1 / 2 : ℚ) ^ n +
    ∑ j ∈ Finset.range n, (-1 / 2 : ℚ) ^ (n - 1 - j) * (catalan j : ℚ)

def treeSeries (f : Tree → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => treeTotal n f)

def countSeries : PowerSeries ℚ := treeSeries (fun _ => 1)
def meanSeries : PowerSeries ℚ := treeSeries entropy
def squareSeries : PowerSeries ℚ := treeSeries (fun t => entropy t ^ 2)
noncomputable def branchSeries : PowerSeries ℚ := PowerSeries.X * countSeries
def dSeries : PowerSeries ℚ := PowerSeries.mk dRec

end B2Variance
-- END SHARED DEFINITIONS
