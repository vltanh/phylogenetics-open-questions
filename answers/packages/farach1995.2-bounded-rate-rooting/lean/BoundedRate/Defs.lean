import Mathlib

/-! Source-reviewed proof draft; deliberately not compiled in this session. -/
noncomputable section

namespace BoundedRate

/-- `fork` identifies roots; multifurcations use any binary bracketing of forks.
`stem` is an actual edge. Leaves are labelled; no assertion uses distinctness. -/
inductive Tree where
  | leaf (label : ℕ)
  | stem (length : ℝ) (child : Tree)
  | fork (left right : Tree)
  deriving Inhabited

def minDepth : Tree → ℝ
  | .leaf _ => 0
  | .stem l t => l + minDepth t
  | .fork a b => min (minDepth a) (minDepth b)

def maxDepth : Tree → ℝ
  | .leaf _ => 0
  | .stem l t => l + maxDepth t
  | .fork a b => max (maxDepth a) (maxDepth b)

def Nonnegative : Tree → Prop
  | .leaf _ => True
  | .stem l t => 0 ≤ l ∧ Nonnegative t
  | .fork a b => Nonnegative a ∧ Nonnegative b

/-- Root components have positive paths at every fork. The isolated leaf is allowed. -/
def Regular : Tree → Prop
  | .leaf _ => True
  | .stem l t => 0 ≤ l ∧ Regular t
  | .fork a b => Regular a ∧ Regular b ∧ 0 < minDepth a ∧ 0 < minDepth b

def Positive : Tree → Prop
  | .leaf _ => True
  | .stem l t => 0 < l ∧ Positive t
  | .fork a b => Positive a ∧ Positive b ∧ 0 < minDepth a ∧ 0 < minDepth b

/-- Simultaneous node ages: all tips have age zero, and each duration is in [l/R,l]. -/
def Dates (R : ℝ) : Tree → ℝ → Prop
  | .leaf _, h => h = 0
  | .stem l t, h => ∃ u, Dates R t u ∧ l ≤ R * (h - u) ∧ h - u ≤ l
  | .fork a b, h => Dates R a h ∧ Dates R b h

/-- The descendant-leaf extremum condition is imposed at every represented node. -/
def Clock (R : ℝ) : Tree → Prop
  | .leaf _ => True
  | .stem l t => maxDepth (.stem l t) ≤ R * minDepth (.stem l t) ∧ Clock R t
  | .fork a b => maxDepth (.fork a b) ≤ R * minDepth (.fork a b) ∧ Clock R a ∧ Clock R b

structure Summary where
  near : ℝ
  far : ℝ
  need : ℝ
  deriving Inhabited

def leafSummary : Summary := ⟨0, 0, 1⟩
def extend (l : ℝ) (s : Summary) : Summary := ⟨l + s.near, l + s.far, s.need⟩
def merge (a b : Summary) : Summary :=
  ⟨min a.near b.near, max a.far b.far,
    max (max a.need b.need) (max a.far b.far / min a.near b.near)⟩

def summary : Tree → Summary
  | .leaf _ => leafSummary
  | .stem l t => extend l (summary t)
  | .fork a b => merge (summary a) (summary b)

def balanced (L a b : ℝ) : ℝ := max 0 (min L ((L + b - a) / 2))
def rootNear (L a b x : ℝ) : ℝ := min (a + x) (b + L - x)
def rootFar (L A B x : ℝ) : ℝ := max (A + x) (B + L - x)
def RootBound (R L a A b B x : ℝ) : Prop :=
  rootFar L A B x ≤ R * rootNear L a b x

def edgeTree (L x : ℝ) (a b : Tree) : Tree :=
  .fork (.stem x a) (.stem (L - x) b)

def edgeNeed (L : ℝ) (a b : Summary) : ℝ :=
  let x := balanced L a.near b.near
  max (max a.need b.need)
    (rootFar L a.far b.far x / rootNear L a.near b.near x)

def lowerRoot (R L a A b B : ℝ) : ℝ :=
  max 0 (max ((A - R * a) / (R - 1)) ((B + L - R * a) / (R + 1)))
def upperRoot (R L a A b B : ℝ) : ℝ :=
  min L (min (L - (B - R * b) / (R - 1)) ((R * (b + L) - A) / (R + 1)))

structure EdgeView where
  length : ℝ
  left : Tree
  right : Tree

structure EdgeSummary where
  length : ℝ
  left : Summary
  right : Summary

def summarizeEdge (e : EdgeView) : EdgeSummary :=
  ⟨e.length, summary e.left, summary e.right⟩

/-- Enumerate actual stems, carrying the remaining tree at the current root. -/
def cutsFrom (outside : Tree) : Tree → List EdgeView
  | .leaf _ => []
  | .stem l t => ⟨l, t, outside⟩ :: cutsFrom (.stem l outside) t
  | .fork a b => cutsFrom (.fork outside b) a ++ cutsFrom (.fork outside a) b

def allCuts (e : EdgeView) : List EdgeView :=
  e :: cutsFrom (.stem e.length e.right) e.left ++
    cutsFrom (.stem e.length e.left) e.right

def stems : Tree → ℕ
  | .leaf _ => 0
  | .stem _ t => 1 + stems t
  | .fork a b => stems a + stems b

/-- The cached summary is obtained in one bottom-up pass. -/
inductive Cached where
  | leaf (label : ℕ)
  | stem (length : ℝ) (child : Cached) (value : Summary)
  | fork (left right : Cached) (value : Summary)

def cacheValue : Cached → Summary
  | .leaf _ => leafSummary
  | .stem _ _ s => s
  | .fork _ _ s => s

def cache : Tree → Cached
  | .leaf i => .leaf i
  | .stem l t => let c := cache t; .stem l c (extend l (cacheValue c))
  | .fork a b =>
    let ca := cache a
    let cb := cache b
    .fork ca cb (merge (cacheValue ca) (cacheValue cb))

/-- A top-down scan uses only O(1) arithmetic per constructor. -/
def scan (outside : Summary) : Cached → List EdgeSummary
  | .leaf _ => []
  | .stem l t _ => ⟨l, cacheValue t, outside⟩ :: scan (extend l outside) t
  | .fork a b _ => scan (merge outside (cacheValue b)) a ++
      scan (merge outside (cacheValue a)) b

def scanAll (e : EdgeView) : List EdgeSummary :=
  let a := cache e.left
  let b := cache e.right
  ⟨e.length, cacheValue a, cacheValue b⟩ ::
    scan (extend e.length (cacheValue b)) a ++
    scan (extend e.length (cacheValue a)) b

/-- The executable specification avoids the repeated list concatenation of `scan`. -/
def scanAcc (outside : Summary) : Cached → List EdgeSummary → List EdgeSummary
  | .leaf _, acc => acc
  | .stem l t _, acc => ⟨l, cacheValue t, outside⟩ :: scanAcc (extend l outside) t acc
  | .fork a b _, acc => scanAcc (merge outside (cacheValue b)) a
      (scanAcc (merge outside (cacheValue a)) b acc)

def fastScanAll (e : EdgeView) : List EdgeSummary :=
  let a := cache e.left
  let b := cache e.right
  ⟨e.length, cacheValue a, cacheValue b⟩ ::
    scanAcc (extend e.length (cacheValue b)) a
      (scanAcc (extend e.length (cacheValue a)) b [])

def ValidEdge (e : EdgeView) : Prop :=
  0 < e.length ∧ Positive e.left ∧ Positive e.right

def scoreView (e : EdgeView) : ℝ := edgeNeed e.length (summary e.left) (summary e.right)
def scoreSummary (e : EdgeSummary) : ℝ := edgeNeed e.length e.left e.right

def globalNeed (e : EdgeView) : ℝ :=
  (allCuts e).foldl (fun r f => min r (scoreView f)) (scoreView e)

def AnyRoot (R : ℝ) (e : EdgeView) : Prop :=
  ∃ f ∈ allCuts e, ∃ x, 0 ≤ x ∧ x ≤ f.length ∧
    ∃ h, Dates R (edgeTree f.length x f.left f.right) h

end BoundedRate
