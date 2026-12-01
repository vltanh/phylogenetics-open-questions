import Mathlib

/-! Independent mathematical challenge. Its intentional holes are excluded from the proof audit. -/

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

namespace QFourChallenge
open QFour
open Filter
open scoped BigOperators

theorem leaves_complete (h : ℕ) : leaves (complete h)=3^h := by
  sorry

theorem stars_complete (h : ℕ) :
    stars (complete h)=((leaves (complete h) : ℝ)^3-(leaves (complete h) : ℝ))/24 := by
  sorry

theorem copies_complete (h : ℕ) :
    copies (complete h)=(leaves (complete h) : ℝ)^4/312-
      (leaves (complete h) : ℝ)^2/24+(leaves (complete h) : ℝ)/26 := by
  sorry

theorem perfect_iff_complete (T : Tree) : Perfect T ↔ ∃ h, T=complete h := by
  sorry

theorem branch_bound (T : Tree) (N : ℝ) (hsmall : 16*(leaves T : ℝ)≤13*N) :
    contribution N T≤B N (leaves T : ℝ)-(leaves T : ℝ)*B N 1 := by
  sorry

theorem branch_equality (T : Tree) (N : ℝ) (hsmall : 2*(leaves T : ℝ)≤N) :
    branchDeficit N T=0 ↔ Perfect T := by
  sorry

theorem reachable_total {C D : Centre} (h : Reachable C D) : total C=total D := by
  sorry

theorem reachable_value {C D : Centre} (h : Reachable C D) : value C=value D := by
  sorry

theorem centroid (C : Centre) : ∃ D, Reachable C D ∧ balanced D := by
  sorry

theorem central_quartic_stability (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    B N a+B N b+B N c+B N d+a*b*c*d+
      3*(|a+b-c-d|+|a+c-b-d|+|a+d-b-c|)^4/9984 ≤
        59*N^4/9984 := by
  sorry

theorem central_quartic_eq_iff (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    (B N a+B N b+B N c+B N d+a*b*c*d=59*N^4/9984) ↔
      a=N/4 ∧ b=N/4 ∧ c=N/4 ∧ d=N/4 := by
  sorry

theorem tree_bound (T : Tree) : copies T≤upper (leaves T : ℝ) := by
  sorry

theorem tree_equality (T : Tree) :
    copies T=upper (leaves T : ℝ) ↔
      ∃ C h, initial T=some C ∧ Reachable C (extremalCentre h) := by
  sorry

theorem equality_leaf_counts (T : Tree) (he : copies T=upper (leaves T : ℝ)) :
    ∃ h, leaves T=4*3^h := by
  sorry

theorem extremal_leaves (h : ℕ) : leaves (extremalTree h)=4*3^h := by
  sorry

theorem extremal_copies (h : ℕ) :
    copies (extremalTree h)=upper (leaves (extremalTree h) : ℝ) := by
  sorry

theorem extremal_size_tendsto :
    Tendsto (fun h => leaves (extremalTree h)) atTop atTop := by
  sorry

theorem extremal_density_limit :
    Tendsto (fun h => density (extremalTree h)) atTop (nhds (59/416:ℝ)) := by
  sorry

theorem ternary_inducibility : IsGreatest limitDensities (59/416:ℝ) := by
  sorry

end QFourChallenge
