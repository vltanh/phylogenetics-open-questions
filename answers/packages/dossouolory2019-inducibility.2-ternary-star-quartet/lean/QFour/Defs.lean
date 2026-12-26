import Mathlib

/-! Ordered child positions record finite recursive trees. All counts are
symmetric under child permutations and count unordered leaf subsets. -/
-- BEGIN SHARED DEFINITIONS
namespace QFour

inductive Tree where
  | leaf : Tree
  | fork (a b : Tree) : Tree
  | triple (a b c : Tree) : Tree
deriving DecidableEq

@[simp] def leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b
  | .triple a b c => leaves a + leaves b + leaves c

/-- The primitive (1,1,1) leaf allocation count for three-leaf stars. -/
@[simp] noncomputable def stars : Tree → ℝ
  | .leaf => 0
  | .fork a b => stars a + stars b
  | .triple a b c => stars a + stars b + stars c +
      (leaves a : ℝ) * leaves b * leaves c

/-- The primitive (3,1) allocations, with the triple inducing a star.
Terms where all four leaves lie in one branch recurse. -/
@[simp] noncomputable def copies : Tree → ℝ
  | .leaf => 0
  | .fork a b => copies a + copies b +
      (leaves b : ℝ) * stars a + (leaves a : ℝ) * stars b
  | .triple a b c => copies a + copies b + copies c +
      ((leaves b : ℝ) + leaves c) * stars a +
      ((leaves a : ℝ) + leaves c) * stars b +
      ((leaves a : ℝ) + leaves b) * stars c

noncomputable def B (N x : ℝ) : ℝ := N*x^3/24-x^4/26

noncomputable def upper (N : ℝ) : ℝ := 59*N^4/9984-N^2/24+N/26

noncomputable def contribution (N : ℝ) (T : Tree) : ℝ :=
  copies T + (N-(leaves T : ℝ))*stars T

noncomputable def branchDeficit (N : ℝ) (T : Tree) : ℝ :=
  B N (leaves T : ℝ)-(leaves T : ℝ)*B N 1-contribution N T

/-- A centre is an actual collection of incident branch trees. Arity two
represents an edge subdivision; arities three and four represent vertices. -/
inductive Centre where
  | two (a b : Tree) : Centre
  | three (a b c : Tree) : Centre
  | four (a b c d : Tree) : Centre

@[simp] def branches : Centre → List Tree
  | .two a b => [a,b]
  | .three a b c => [a,b,c]
  | .four a b c d => [a,b,c,d]

def total (C : Centre) : ℕ := ((branches C).map leaves).sum
def largest (C : Centre) : ℕ := ((branches C).map leaves).foldr max 0

noncomputable def value (C : Centre) : ℝ :=
  ((branches C).map (contribution (total C : ℝ))).sum +
    match C with
    | .four a b c d => (leaves a : ℝ)*leaves b*leaves c*leaves d
    | _ => 0

def balanced (C : Centre) : Prop :=
  ∀ T ∈ branches C, 2*leaves T ≤ total C

/-- Local changes of centre in the same unrooted tree, together with
cyclic order changes (child order is bookkeeping). -/
inductive Recenter : Centre → Centre → Prop where
  | rotate2 (a b) : Recenter (.two a b) (.two b a)
  | rotate3 (a b c) : Recenter (.three a b c) (.three b c a)
  | rotate4 (a b c d) : Recenter (.four a b c d) (.four b c d a)
  | twoFork (a b c) : Recenter (.two (.fork a b) c) (.three a b c)
  | twoTriple (a b c d) : Recenter (.two (.triple a b c) d) (.four a b c d)
  | threeFork (a b c d) :
      Recenter (.three (.fork a b) c d) (.three a b (.fork c d))
  | threeTriple (a b c d e) :
      Recenter (.three (.triple a b c) d e) (.four a b c (.fork d e))
  | fourFork (a b c d e) :
      Recenter (.four (.fork a b) c d e) (.three a b (.triple c d e))
  | fourTriple (a b c d e f) :
      Recenter (.four (.triple a b c) d e f) (.four a b c (.triple d e f))

def Reachable := Relation.ReflTransGen Recenter

@[simp] def initial : Tree → Option Centre
  | .leaf => none
  | .fork a b => some (.two a b)
  | .triple a b c => some (.three a b c)

@[simp] def complete : ℕ → Tree
  | 0 => .leaf
  | h+1 => .triple (complete h) (complete h) (complete h)

/-- Every branching is ternary with equal-sized leaf-balanced children. -/
@[simp] def Perfect : Tree → Prop
  | .leaf => True
  | .fork _ _ => False
  | .triple a b c => Perfect a ∧ Perfect b ∧ Perfect c ∧
      leaves a = leaves b ∧ leaves a = leaves c

def extremalCentre (h : ℕ) : Centre :=
  .four (complete h) (complete h) (complete h) (complete h)

def extremalTree (h : ℕ) : Tree :=
  .fork (complete h) (.triple (complete h) (complete h) (complete h))

noncomputable def density (T : Tree) : ℝ :=
  24*copies T / ((leaves T : ℝ)*((leaves T : ℝ)-1)*
    ((leaves T : ℝ)-2)*((leaves T : ℝ)-3))

def limitDensities : Set ℝ :=
  {a | ∃ T : ℕ → Tree,
    Filter.Tendsto (fun h => leaves (T h)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun h => density (T h)) Filter.atTop (nhds a)}

end QFour
-- END SHARED DEFINITIONS

