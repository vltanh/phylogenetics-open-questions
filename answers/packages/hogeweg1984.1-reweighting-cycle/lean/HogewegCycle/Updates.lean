module
public import HogewegCycle.Progressive
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

def cladeCode (x : Group) : ℕ := x.foldl (fun a i => a ||| (1 <<< i)) 0

def sides (p : Plan) : List ℕ :=
  p.map fun q => cladeCode (q.1 ++ q.2)

def showsSide (n k : ℕ) (mask : List ℕ) : Bool :=
  mask.contains k || mask.contains ((1 <<< n) - 1 - k)

def Guide.mask : Guide → ℕ
  | .tip i => 1 <<< i
  | .node a b => a.mask ||| b.mask

def Guide.groups : Guide → List ℕ
  | .tip i => [1 <<< i]
  | .node a b => (a.mask ||| b.mask) :: (a.groups ++ b.groups)

def abC : Plan :=
  [([0],[1]),([0,1],[2]),([0,1,2],[3]),([0,1,2,3],[4])]

def abD : Plan :=
  [([0],[1]),([0,1],[3]),([0,1,3],[2]),([0,1,3,2],[4])]

def cGuide : Guide := .node (.node (.node (.node (.tip 0) (.tip 1)) (.tip 2)) (.tip 3)) (.tip 4)
def dGuide : Guide := .node (.node (.node (.node (.tip 0) (.tip 1)) (.tip 3)) (.tip 2)) (.tip 4)

def plusFive (g i j : ℕ) : ℕ :=
  if i == 3 || j == 3 then
    let a := profile (if i == 3 then j else i)
    if g == 25 then (valuesAt a).foldl max 0
      else matchScore a (insertGap (profile 3) g)
  else matchScore (profile i) (profile j) + 5

def jointValue (g : ℕ) (p : Pair) :=
  (p.1.map fun i => (p.2.map fun j => plusFive g i j).sum).sum *
    (12 / (p.1.length * p.2.length))

def strictAt (g : ℕ) : Forest → Plan → Bool
  | f, [] => f.length == 1
  | f, p::tail => (pairs f).contains p &&
    (pairs f).all (fun q => q == p || jointValue g q + 6 ≤ jointValue g p) &&
      strictAt g (after p f) tail

def nextPlan (g : ℕ) : Plan := if g == 5 then abD else abC

def differs (t : Guide) (p : Plan) : Bool :=
  (sides p).any fun k => !(showsSide 5 k t.groups)

def allOutcomes (t : Guide) : Bool :=
  !(progress t).isEmpty && (progress t).all fun r =>
    r.2.1 < 25 && differs t (nextPlan r.2.1)

end HogewegCycle
