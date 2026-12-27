module
public import Mathlib

public noncomputable section
namespace IExtrema
open scoped BigOperators

inductive Family where | empty | zero | one | oddOne
deriving DecidableEq

structure Summary where
  code : List ℕ
  leaves : ℕ
  eligible : ℕ
  score : ℚ
  corrected : ℚ
deriving DecidableEq

def leaf : Summary := ⟨[1,0],1,0,0,0⟩

def insertCode (code : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [code]
  | head :: tail => if code ≤ head then code :: head :: tail else head :: insertCode code tail

def sortCodes : List (List ℕ) → List (List ℕ)
  | [] => []
  | head :: tail => insertCode head (sortCodes tail)


def graft (cs : List Summary) : Summary :=
  let n := (cs.map Summary.leaves).sum
  let k := if cs.length=2 ∧ 4≤n then 1 else 0
  let j := (cs.map Summary.leaves).foldl max 0
  let t : ℚ := if k=0 then 0 else ((j-(n+1)/2 : ℕ) : ℚ)/(n-1-(n+1)/2 : ℕ)
  let u := if n%2=0 then (n-1 : ℚ)/n*t else t
  let codes := sortCodes (cs.map Summary.code)
  ⟨1::(codes.flatten++[0]), n, k+(cs.map Summary.eligible).sum,
    t+(cs.map Summary.score).sum, u+(cs.map Summary.corrected).sum⟩

/-- At fuel k construct all root degrees and all possible child lists.
The balanced-parentheses code removes permutations and distinguishes shapes. -/
def shapesAt : ℕ → ℕ → Finset Summary
  | 0,n => if n=1 then {leaf} else ∅
  | h+1,n => by
      classical
      if n=1 then exact {leaf}
      else
        let children := (Finset.Ico 1 n).biUnion (shapesAt h)
        exact (Finset.Icc 2 n).biUnion fun k =>
          ((Fintype.piFinset (fun _ : Fin k => children)).image
            (fun c => graft (List.ofFn c))).filter (fun t => t.leaves=n)

def shapes (n : ℕ) := shapesAt n n

def belongs (F : Family) (x : Summary) : Prop :=
  match F with
  | .empty => x.eligible=0
  | .zero => x.score=0
  | .one => x.score=x.eligible
  | .oddOne => x.corrected=x.eligible

def count (F : Family) (n : ℕ) : ℕ := by
  classical
  exact ((shapes n).filter (belongs F)).card

def allowed (F : Family) (i j : ℕ) : Prop :=
  i+j<4 ∨ match F with
    | .empty => False
    | .zero => j ≤ i + 1
    | .one => i=1
    | .oddOne => i=1 ∧ (i+j)%2=1

def pairs (a : ℕ → ℕ) (i j : ℕ) := if i=j then (a i+1).choose 2 else a i*a j

def rejected (F : Family) (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.Icc 1 (n/2), if allowed F i (n-i) then 0 else pairs a i (n-i)

def divisors (a : ℕ → ℕ) (k : ℕ) := ∑ d ∈ k.divisors, d*a d

def proper (a : ℕ → ℕ) (k : ℕ) := ∑ d ∈ k.properDivisors, d*a d

def forestRemainder (a u : ℕ → ℕ) (n : ℕ) :=
  ((∑ k ∈ Finset.Ico 1 n, divisors a k*u (n-k)) + proper a n)/n

def Euler (F : Family) (a u : ℕ → ℕ) : Prop :=
  a 0=0 ∧ u 0=1 ∧ ∀ n, 1≤n →
    a n = (if n=1 then 1 else 0)+forestRemainder a u n-rejected F a n ∧
    u n=forestRemainder a u n+a n

def meanDomain (n : ℕ) : Finset Summary := by
  classical
  exact (shapes n).filter (fun t => n < 4 ∨ 0 < t.eligible)

def statistic (corr avg : Bool) (t : Summary) : ℚ :=
  let s := if corr then t.corrected else t.score
  if avg then s/t.eligible else s

def extremizers (corr avg maximum : Bool) (n : ℕ) : Finset Summary := by
  classical
  let domain := if avg then meanDomain n else shapes n
  exact domain.filter fun t => ∀ u ∈ domain,
    if maximum then statistic corr avg u ≤ statistic corr avg t
    else statistic corr avg t ≤ statistic corr avg u

end IExtrema
