module

public import DiscoSmallDuplication.Defs

@[expose] public section

namespace DiscoSmallDuplication

/-- Each tip carries its species number, even when several tips carry the same number.
Bits in a mask occur in the order A, B, C, D. -/
def support : GeneTree → ℕ
  | .tip i => 2 ^ i
  | .fork x y => support x ||| support y

def size (m : ℕ) : ℕ :=
  m%2 + (m/2)%2 + (m/4)%2 + (m/8)%2

def penalty (l r : ℕ) : ℕ :=
  if l &&& r == 0 then 0
  else 1 + (if (l ||| r) == l then 0 else 1) + (if (l ||| r) == r then 0 else 1)

def cost : GeneTree → ℕ
  | .tip _ => 0
  | .fork x y => cost x + cost y + penalty (support x) (support y)

/-- Enumerate edges below the current edge, preserving the attachment of the complement. -/
def descend : GeneTree → GeneTree → List GeneTree
  | .tip _, _ => []
  | .fork x y, z =>
    (.fork x (.fork y z)) :: (.fork y (.fork x z)) ::
      (descend x (.fork y z) ++ descend y (.fork x z))

def positions : GeneTree → List GeneTree
  | .tip i => [.tip i]
  | .fork x y => .fork x y :: (descend x y ++ descend y x)

def interior : GeneTree → Bool
  | .fork (.fork _ _) (.fork _ _) => true
  | _ => false

inductive RootRule where
  | trueRoot
  | allEdges
  | internal

def best (rule : RootRule) (t : GeneTree) : List GeneTree :=
  match rule with
  | .trueRoot => [t]
  | mode =>
    let options := match mode with
      | .internal => (positions t).filter interior
      | _ => positions t
    let opt := options.foldl (fun k x => min k (cost x)) (3 * t.leaves.length)
    options.filter (fun x => cost x == opt)

/-- Codes 1, 2 and 3 are AB, AC and AD paired with their complements. -/
def splitCode (a : ℕ) : ℕ :=
  if a == 3 || a == 12 then 1 else if a == 5 || a == 10 then 2 else 3

def resolved : GeneTree → ℕ
  | .tip _ => 0
  | .fork x y =>
    if size (support x) == 2 then splitCode (support x)
    else if size (support y) == 2 then splitCode (support y)
    else if size (support x) == 3 then resolved x else resolved y

/-- Every possible direction of each tied cut. The flag selects pre-pruning sizes. -/
def fragments (cached : Bool) : GeneTree → List (GeneTree × List GeneTree)
  | .tip i => [(.tip i, [])]
  | .fork x y =>
    let l := support x
    let r := support y
    (fragments cached x).flatMap fun (u, xs) =>
      (fragments cached y).flatMap fun (v, ys) =>
        let done := xs ++ ys
        if l &&& r == 0 then [(.fork u v, done)]
        else
          let a := if cached then size l else u.leaves.length
          let b := if cached then size r else v.leaves.length
          (if b ≤ a then [(u, v :: done)] else []) ++
          (if a ≤ b then [(v, u :: done)] else [])

def discoVotes (cached : Bool) (t : GeneTree) : List (List ℕ) :=
  (fragments cached t).map fun (keep, done) =>
    ((keep :: done).filter fun x => support x == 15).map resolved

/-- Each qualifying anchor contributes one Pro class. The outside mask
accumulates the sibling species at speciation ancestors. -/
def proVotes (outside : ℕ) : GeneTree → List ℕ
  | .tip _ => []
  | .fork x y =>
    let l := support x
    let r := support y
    let spec := l &&& r == 0
    let votes :=
      if spec && size l == 2 && (size r == 2 || (size r == 1 && size outside == 1))
      then [splitCode l]
      else if spec && size r == 2 && size l == 1 && size outside == 1
      then [splitCode r]
      else []
    votes ++ proVotes (if spec then outside ||| r else outside) x ++
      proVotes (if spec then outside ||| l else outside) y

/-- Code 0 means no vote. Code 4 flags multiple classes or disagreement. -/
def checkedVote (t : GeneTree) : ℕ :=
  let p := proVotes 0 t
  if p.length ≤ 1 && (discoVotes true t ++ discoVotes false t).all (· == p)
  then p.headD 0 else 4

structure Totals where
  ab : ℕ
  ac : ℕ
  ad : ℕ
  none : ℕ
  invalid : ℕ
  deriving DecidableEq, Repr

def addVote (w i : ℕ) (s : Totals) : Totals :=
  match i with
  | 0 => {s with none := s.none + w}
  | 1 => {s with ab := s.ab + w}
  | 2 => {s with ac := s.ac + w}
  | 3 => {s with ad := s.ad + w}
  | _ => {s with invalid := s.invalid + 1}

/-- Each history has weight 2520, divisible by every possible tie multiplicity
on the tested trees. In internal mode each optimum must give the same vote. -/
def accumulate (rule : RootRule) (s : Totals) (forest : List GeneTree) : Totals :=
  match forest with
  | [t] =>
    let votes := (best rule t).map checkedVote
    let n := votes.length
    let stable := match rule with
      | .internal => votes.all (· == votes.headD 0)
      | _ => true
    if n > 0 && 2520 % n == 0 && stable then
      votes.foldl (fun a i => addVote (2520/n) i a) s
    else addVote 1 4 s
  | _ => addVote 1 4 s

def enumerate (rule : RootRule) (forest : List GeneTree) : Totals :=
  (rankedForests (forest.length - 1) forest).foldl (accumulate rule) ⟨0,0,0,0,0⟩

def separatePairs : List GeneTree := [0,0,1,1,2,3].map GeneTree.tip
def mergedA : List GeneTree := [.fork (.tip 0) (.tip 0), .tip 1, .tip 1, .tip 2, .tip 3]
def mergedAB : List GeneTree :=
  [.fork (.tip 0) (.tip 0), .fork (.tip 1) (.tip 1), .tip 2, .tip 3]

def weighted (a b c d : ℕ) : Totals := ⟨2520*a,2520*b,2520*c,2520*d,0⟩

end DiscoSmallDuplication
