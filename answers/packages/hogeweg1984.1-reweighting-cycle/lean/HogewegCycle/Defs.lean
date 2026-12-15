module
public import Mathlib
@[expose] public noncomputable section
namespace HogewegCycle
open Finset
open scoped Classical

abbrev Matching (L : ℕ) := List (Fin L × Fin L)

def Ordered {L : ℕ} (m : Matching L) : Prop :=
  m.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2)

def diagonal (L : ℕ) : Matching L :=
  (List.finRange L).map (fun i => (i, i))

/-- Variable slots are the complement of the common separator positions. -/
def GuardedScore {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) : Prop :=
  variableSlots.card ≤ v ∧
  (∀ i ∈ variableSlots, ∀ j ∈ variableSlots, i < j → i.val + v < j.val) ∧
  (∀ i j, 0 ≤ score i j ∧ score i j ≤ 1) ∧
  (∀ i, i ∉ variableSlots → score i i = 1) ∧
  (∀ i j, ((i ∈ variableSlots ∧ j ∉ variableSlots) ∨
    (i ∉ variableSlots ∧ j ∈ variableSlots)) → score i j = 0)

def alignmentScore {L : ℕ} (score : Fin L → Fin L → ℚ)
    (gapCost : Matching L → ℚ) (m : Matching L) : ℚ :=
  (m.map fun p => score p.1 p.2).sum - gapCost m

def rawColumns : List (List ℕ) :=
  [[3,3,3,3,1,0,2,3], [2,2,3,3,1,3,1,1], [3,1,0,3,2,2,1,0],
   [2,2,0,3,2,3,1,3], [2,3,0,3,3,0,1,3], [1,3,2,0,0,1,1,3],
   [0,2,2,3,1,1,0,2], [2,0,3,2,3,3,0,3], [3,1,2,1,2,1,1,1],
   [3,3,3,2,3,0,2,1], [1,3,3,3,0,2,3,3], [3,1,0,1,3,0,2,1],
   [1,1,0,3,1,2,0,3], [1,2,2,0,1,3,0,1], [0,0,3,0,2,1,3,1],
   [3,0,3,3,3,3,1,3], [0,3,3,1,3,1,1,1], [1,0,2,3,0,3,2,3],
   [3,0,1,0,3,2,3,0]]

abbrev Group := List ℕ
abbrev Forest := List Group
abbrev Pair := Group × Group
abbrev Plan := List Pair

def singles (n : ℕ) : Forest := (List.range n).map fun x => [x]

def pairs : Forest → List Pair
  | [] => []
  | a::l => (l.map fun b => (a,b)) ++ pairs l

def after (p : Pair) (f : Forest) : Forest :=
  (p.1 ++ p.2) :: (f.erase p.1).erase p.2

def loadCount (p : Pair) (x : List ℕ) : ℕ :=
  (p.1.map fun i => (p.2.map fun j => if x.getD i 0 == x.getD j 0 then 1 else 0).sum).sum *
    (5040 / (p.1.length * p.2.length))

def unionStates (a b : ℕ × ℕ) : ℕ × ℕ :=
  let common := a.1 &&& b.1
  if common == 0 then (a.1 ||| b.1, a.2 + b.2 + 1) else (common,a.2 + b.2)

def reduceSite (x : List ℕ) (plan : Plan) : List (Group × (ℕ × ℕ)) :=
  plan.foldl (fun f p =>
    let a := ((f.find? fun z => z.1 == p.1).getD ([],0,0)).2
    let b := ((f.find? fun z => z.1 == p.2).getD ([],0,0)).2
    (p.1 ++ p.2, unionStates a b) :: (f.filter fun z => z.1 != p.1 && z.1 != p.2))
    ((List.range 8).map fun i => ([i],1 <<< x.getD i 0,0))

def bits (v : ℕ) : ℕ :=
  v%2 + (v/2)%2 + (v/4)%2 + (v/8)%2

def bounds (x : List ℕ) (plan : Plan) : ℕ × ℕ :=
  let f := reduceSite x plan
  let c := (f.map fun a => a.2.2).sum
  let m := f.map fun a => a.2.1
  let h := ([1,2,4,8].map fun z : ℕ => (m.filter fun v => v &&& z != 0).length).foldl max 0
  let k := ((List.range 16).filter (fun z => m.all fun v => v &&& z != 0) |>.map bits).foldl min 4
  let w := x.eraseDups.length * 840
  (w / (c + 1 + f.length - h),w / (c+k))

def bestCase (col : List ℕ) (r : ℕ × ℕ) (p q : Pair) : ℕ × ℕ :=
  let a := loadCount p col
  let b := loadCount q col
  let w := if a < b then r.1 else r.2
  (a*w,b*w)

def survives (data : List (List ℕ × (ℕ × ℕ))) (p q : Pair) : Bool :=
  let terms := data.map fun u => bestCase u.1 u.2 p q
  (terms.map Prod.snd).sum ≤ (terms.map Prod.fst).sum

def eligible (plan : Plan) (f : Forest) (p : Pair) : Bool :=
  let pre := if f.length == 4 then plan ++ [p] else plan
  let data := rawColumns.map fun col => (col,bounds col pre)
  (pairs f).all fun q => survives data p q

def possible : ℕ → Plan → Forest → Bool
  | 0, _, _ => true
  | n+1, plan, f => (pairs f).any fun p =>
    eligible plan f p && possible n (plan ++ [p]) (after p f)

def weight (plan : Plan) (x : List ℕ) : ℕ :=
  if plan.isEmpty then 840 else
    (x.eraseDups.length*840) / (1 + ((reduceSite x plan).map fun a => a.2.2).sum)

def value (plan : Plan) (p : Pair) :=
  (rawColumns.map fun x => weight plan x * loadCount p x).sum

def strictPath (plan : Plan) : Forest → Plan → Bool
  | f, [] => f.length == 1
  | f, p::tail =>
    (pairs f).contains p && (pairs f).all (fun q => q == p || value plan q < value plan p) &&
      strictPath plan (after p f) tail

def sharedPath : Plan :=
  [([3],[7]),([3,7],[1]),([0],[4]),([3,7,1],[2])]

def aPath : Plan := sharedPath ++
  [([3,7,1,2],[5]),([3,7,1,2,5],[0,4]),([3,7,1,2,5,0,4],[6])]

def bPath : Plan := sharedPath ++
  [([3,7,1,2],[0,4]),([3,7,1,2,0,4],[5]),([3,7,1,2,0,4,5],[6])]

end HogewegCycle
