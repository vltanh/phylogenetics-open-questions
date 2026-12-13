module

public import Mathlib

open scoped Topology

@[expose] public section

namespace DiscoSmallDuplication

inductive Topology where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Repr

/-- A ranked merge history has a unique current forest at each step. -/
inductive GeneTree where
  | tip (copy : Nat)
  | fork (left right : GeneTree)
  deriving DecidableEq, Repr

def GeneTree.leaves : GeneTree → List Nat
  | .tip copy => [copy]
  | .fork left right => left.leaves ++ right.leaves

def successors (forest : List GeneTree) : List (List GeneTree) :=
  (List.range forest.length).flatMap fun i =>
    (List.range forest.length).filterMap fun j =>
      if i < j then do
        let left ← forest[i]?
        let right ← forest[j]?
        pure (GeneTree.fork left right :: (forest.eraseIdx j).eraseIdx i)
      else none

def rankedForests : Nat → List GeneTree → List (List GeneTree)
  | 0, forest => [forest]
  | k + 1, forest => (successors forest).flatMap (rankedForests k)

/-- The mother copies are 0, 1, 2, 3. Copy 4 is the daughter in species A. -/
def species (copy : Nat) : Nat := if copy = 4 then 0 else copy

def duplicationTag (left right : GeneTree) : Bool :=
  [0, 1].any fun mother =>
    (left.leaves.contains mother && right.leaves.contains 4) ||
    (right.leaves.contains mother && left.leaves.contains 4)

/-- Apply the duplication tag on the original node and compare current child sizes. -/
def prune (leftOnTie : Bool) : GeneTree → GeneTree × List GeneTree
  | .tip copy => (.tip copy, [])
  | .fork left right =>
    let (l, detachedLeft) := prune leftOnTie left
    let (r, detachedRight) := prune leftOnTie right
    if duplicationTag left right then
      if decide (l.leaves.length < r.leaves.length) ||
          (l.leaves.length == r.leaves.length && leftOnTie) then
        (r, detachedLeft ++ detachedRight ++ [l])
      else (l, detachedLeft ++ detachedRight ++ [r])
    else (.fork l r, detachedLeft ++ detachedRight)

def splitTopology (left : List Nat) : Option Topology :=
  match (left.map species).mergeSort (fun a b => decide (a ≤ b)) with
  | [0, 1] => some .ab_cd
  | [2, 3] => some .ab_cd
  | [0, 2] => some .ac_bd
  | [1, 3] => some .ac_bd
  | [0, 3] => some .ad_bc
  | [1, 2] => some .ad_bc
  | _ => none

def resolveFour : GeneTree → Option Topology
  | .tip _ => none
  | .fork left right =>
    splitTopology left.leaves <|> splitTopology right.leaves <|>
      resolveFour left <|> resolveFour right

def quartet (tree : GeneTree) : Option Topology :=
  if (tree.leaves.map species).mergeSort (fun a b => decide (a ≤ b)) == [0, 1, 2, 3] then
    resolveFour tree
  else none

def selectedQuartets (leftOnTie : Bool) : List Topology :=
  (rankedForests 4 ([0, 1, 2, 3, 4].map GeneTree.tip)).flatMap fun forest =>
    match forest with
    | [tree] =>
      let (remaining, detached) := prune leftOnTie tree
      (remaining :: detached).filterMap quartet
    | _ => []

def suppressDaughter : GeneTree → Option GeneTree
  | .tip copy => if copy = 4 then none else some (.tip copy)
  | .fork left right =>
    match suppressDaughter left, suppressDaughter right with
    | some l, some r => some (.fork l r)
    | some l, none => some l
    | none, some r => some r
    | none, none => none

def motherQuartets : List Topology :=
  (rankedForests 4 ([0, 1, 2, 3, 4].map GeneTree.tip)).filterMap fun forest =>
    match forest with
    | [tree] => (suppressDaughter tree).bind quartet
    | _ => none

noncomputable def coalescentGap (shortest : ℝ) : ℝ := 1 - Real.exp (-shortest)

noncomputable def scoreMargin (dup loss total longest shortest : ℝ) : ℝ :=
  Real.exp (-dup * total) * (1 + Real.exp (-loss * total) * coalescentGap shortest)
    - Real.exp (dup * longest)

noncomputable def rateThreshold (loss total longest shortest : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-loss * total) * coalescentGap shortest) / (total + longest)

noncomputable def yuleSecondMoment (dup longest : ℝ) : ℝ :=
  2 * Real.exp (2 * dup * longest) - Real.exp (dup * longest)

noncomputable def scoreErrorBound (n m : Nat) (margin secondMoment : ℝ) : ℝ :=
  2 * (n.choose 4 : ℝ) * secondMoment / ((m : ℝ) * margin ^ 2)

end DiscoSmallDuplication
