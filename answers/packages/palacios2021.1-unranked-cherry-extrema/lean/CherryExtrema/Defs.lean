module
public import Mathlib
@[expose] public section

namespace CherryExtrema
open scoped BigOperators

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def Shape.code : Shape → ℕ
  | .leaf => 0
  | .fork a b => Nat.pair a.code b.code + 1

def Shape.canonical : Shape → Shape
  | .leaf => .leaf
  | .fork a b =>
    let x := a.canonical
    let y := b.canonical
    if x.code ≤ y.code then .fork x y else .fork y x

def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def treesThroughHeight : ℕ → Finset Shape
  | 0 => {.leaf}
  | k+1 =>
    let smaller := treesThroughHeight k
    insert .leaf ((smaller ×ˢ smaller).image
      (fun p => (Shape.fork p.1 p.2).canonical))

def shapes (n : ℕ) : Finset Shape :=
  (treesThroughHeight (n-1)).filter (fun t => t.leaves = n)

def W (n : ℕ) : ℕ := (shapes n).card

/-- Leaves in the perfect phylogeny carry sample counts. Positive counts are
required by the theorems. The fork order chooses representatives. -/
inductive Skeleton where
  | tip (count : ℕ)
  | fork (left right : Skeleton)
  deriving DecidableEq

def counts : Skeleton → List ℕ
  | .tip a => [a]
  | .fork p q => counts p ++ counts q

def valid (p : Skeleton) := ∀ a ∈ counts p, 0 < a

def realizations : Skeleton → Finset Shape
  | .tip a => shapes a
  | .fork p q => ((realizations p) ×ˢ (realizations q)).image
      (fun pair => (Shape.fork pair.1 pair.2).canonical)

def cherryCount (a b : ℕ) := (realizations (.fork (.tip a) (.tip b))).card

def optimalWeights (p : Skeleton) : Prop :=
  let large := (counts p).filter (fun a => decide (1 < a))
  large.length ≤ 1 ∨ large = [2,2]

def sameSkeleton : Skeleton → Skeleton → Prop
  | .tip _, .tip _ => True
  | .fork p q, .fork r s =>
      (sameSkeleton p r ∧ sameSkeleton q s) ∨ (sameSkeleton p s ∧ sameSkeleton q r)
  | _, _ => False

end CherryExtrema
