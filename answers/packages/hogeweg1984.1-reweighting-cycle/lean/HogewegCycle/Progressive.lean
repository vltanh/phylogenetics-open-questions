module
public import HogewegCycle.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

abbrev Profile := List ℕ

def letters : List Profile :=
  [[3,3,3,3,7,4,1,0,1,0,1,0,0,1,0,1,0,1,0,4,3,3,3,3,3],
   [3,3,3,3,7,4,1,0,1,0,1,0,2,2,2,2,2,6,6,4,3,3,3,3,3],
   [2,3,2,3,2,2,2,1,2,2,0,2,2,1,2,2,2,2,2,4,3,3,3,3,3],
   [3,3,3,3,7,1,0,1,0,1,0,1,0,1,0,1,0,1,0,3,3,3,3,3],
   [5,5,5,5,7,5,1,5,5,0,5,0,5,5,5,1,0,2,2,5,5,5,5,5,5]]

def profile (i : ℕ) : Profile := ((letters.getD i []).map fun x => 1 <<< x)

def compatible (x y : ℕ) : ℕ := if x &&& y == 0 then 0 else 1

def overlay (a b : Profile) : Profile :=
  a.zipWith (fun x y => if x &&& y == 0 then x ||| y else x &&& y) b

def matchScore (a b : Profile) := (a.zipWith compatible b).sum

def insertGap (a : Profile) (g : ℕ) : Profile := a.take g ++ 256 :: a.drop g

def valuesAt (a : Profile) :=
  (List.range 25).map fun g => matchScore a (insertGap (profile 3) g)

def optima (a : Profile) : List ℕ :=
  let xs := valuesAt a
  let top := xs.foldl max 0
  (List.range 25).filter fun i => xs.getD i 0 == top

def capSide (a b : Profile) :=
  let u := b.foldl (fun x y => x ||| y) 0
  (a.map fun x => compatible x u).sum

def capBoth (a b : Profile) :=
  min (b.length - 1) (min (capSide a b) (capSide b a))

def canEnd : List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | x::xs, y::ys, z::zs, p, best, tail, cut, fuel =>
    if fuel == 0 then best + tail < cut else
    best + tail < cut &&
      canEnd xs ys zs (p+x) (max (p+x) (best+y)) (tail-z) cut (fuel-1)
  | _, _, _, _, best, tail, cut, _ => best + tail < cut

def twoRuns (a b : Profile) (k h cut : ℕ) : Bool :=
  let p := a.zipWith compatible b
  let tail := (a.drop k).zipWith compatible (b.drop h)
  let f := (a.drop k).zipWith compatible b
  let r := a.zipWith compatible (b.drop h)
  canEnd p f tail 0 0 tail.sum cut tail.length &&
    canEnd p r tail 0 0 tail.sum cut tail.length

def safeScore (a b : Profile) (plusFive : ℕ) : Bool :=
  let cap := capBoth a b
  let cut := plusFive+5
  cap < cut || (cap < cut+5 &&
    (List.range (b.length-cut)).all fun j => twoRuns a b (j+1+(a.length-b.length)) (j+1) cut)

inductive Guide where
  | tip (i : ℕ)
  | node (l r : Guide)

def attach (i : ℕ) (t : Guide) : List Guide :=
  match t with
  | .tip k => [.node (.tip i) (.tip k)]
  | .node l r => [.node (.tip i) (.node l r)] ++
    ((attach i l).map fun a => Guide.node a r) ++
    ((attach i r).map fun b => Guide.node l b)

def guides : ℕ → List Guide
  | 0 => [.tip 0]
  | n+1 => (guides n).flatMap (attach (n+1))

abbrev Report := Profile × ℕ × Bool

def meet (a b : Report) : List Report :=
  if a.1.length == b.1.length then
    [(overlay a.1 b.1, min a.2.1 b.2.1,
      a.2.2 && b.2.2 && safeScore a.1 b.1 (matchScore a.1 b.1+5))]
  else
    let v := if a.1.length == 25 then a.1 else b.1
    let ok := a.2.2 && b.2.2 && safeScore v (profile 3) ((valuesAt v).foldl max 0)
    (optima v).map fun g => (overlay v (insertGap (profile 3) g),g,ok)

def progress : Guide → List Report
  | .tip i => [(profile i,25,true)]
  | .node l r => (progress l).flatMap (fun a => (progress r).flatMap (meet a))

def accepted (t : Guide) := (progress t).all (fun a => a.2.2)

end HogewegCycle
