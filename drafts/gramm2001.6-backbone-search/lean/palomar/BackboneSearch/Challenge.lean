module
public import Mathlib
@[expose] public section
namespace BackboneSearch

/-- The permanent outgroup 0 is attached to the root edge. -/
inductive BTree where
  | tip (x : Nat)
  | fork (a b : BTree)
  deriving DecidableEq, Inhabited

def labs : BTree → List Nat
  | .tip x => [x]
  | .fork a b => labs a ++ labs b

def sites : BTree → List (List Bool)
  | .tip _ => [[]]
  | .fork a b => [] :: ((sites a).map (false::·) ++ (sites b).map (true::·))

def insertAt : BTree → List Bool → Nat → BTree
  | t, [], x => .fork t (.tip x)
  | .fork a b, false::p,x => .fork (insertAt a p x) b
  | .fork a b, true::p,x => .fork a (insertAt b p x)
  | t,_,_ => t

def supports (q s : Finset Nat) : BTree → Bool
  | .tip x => decide (q∩{x}=s)
  | .fork a b => decide (q∩(labs (.fork a b)).toFinset=s) || supports q s a || supports q s b

def code (t : BTree) (q : Finset Nat) : Fin 3 :=
  match q.sort (·≤·) with
  | [a,b,c,d] =>
    if supports q {a,b} t || supports q {c,d} t then 0
    else if supports q {a,c} t || supports q {b,d} t then 1 else 2
  | _ => 0

abbrev Costs := Finset Nat → Fin 3 → Nat
def anchorSet (t : BTree) := insert 0 (labs t).toFinset
def internal (c : Costs) (t : BTree) :=
  ∑ q∈(anchorSet t).powersetCard 4,c q (code t q)
def placementCost (c : Costs) (t : BTree) (x : Nat) (p : List Bool) :=
  ∑ s∈(anchorSet t).powersetCard 3,c (insert x s) (code (insertAt t p x) (insert x s))
def listMin (s : List Nat) := s.foldl min (s.headD 0)
def bound (c : Costs) (t : BTree) (xs : List Nat) :=
  internal c t + (xs.map (fun x => listMin ((sites t).map (placementCost c t x)))).sum

def grow : BTree → List Nat → List BTree
  | t,[] => [t]
  | t,x::xs => (sites t).flatMap (fun p => grow (insertAt t p x) xs)

def proper (t : BTree) (xs : List Nat) :=
  (0::(labs t++xs)).Nodup ∧ 4≤(anchorSet t).card

def retained (B T : BTree) (c : Costs) :=
  ∑ q∈((anchorSet T).powersetCard 4).filter (fun q => 3≤(q∩anchorSet B).card),c q (code T q)

/-- Region multiplicity when labels are inserted on these fixed original edges. -/
def weight {E} [DecidableEq E] (seen : E → Nat) : List E → Nat
  | [] => 1
  | e::es => (2*seen e+1)*weight (Function.update seen e (seen e+1)) es

def oddProduct : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*oddProduct n

def signatures : List (List Nat) :=
  [[0,0,0,0],[0,0,1,1],[0,0,2,2],[0,1,1,1],[0,2,1,1],[1,0,0,0],[1,1,0,2],[1,1,1,2],[1,1,2,2],[1,2,0,1],[2,0,0,0],[2,1,1,0],[2,2,2,0],[2,2,2,1],[2,2,2,2]]
def dist (a b : List Nat) := (a.zip b).countP (fun p => p.1 != p.2)
def radius (v : List Nat) := listMin (signatures.map (dist v))
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap (fun i => (words n).map (i::·))

def visit (look : Bool) (c : Costs) (k : Nat) : BTree → List Nat → Nat
  | t,[] => 1
  | t,x::xs => if (if look then bound c t (x::xs) else internal c t)>k then 1
    else 1+((sites t).map (fun p => visit look c k (insertAt t p x) xs)).sum

def initial : List BTree := (sites (.fork (.tip 1) (.tip 2))).map
  (fun p => insertAt (.fork (.tip 1) (.tip 2)) p 3)

def minimizing (c : Costs) (B : BTree) (x : Nat) : List (List Bool) :=
  (sites B).filter (fun p => placementCost c B x p = listMin ((sites B).map (placementCost c B x)))

def assignments (c : Costs) (B : BTree) : List Nat → List (List (List Bool))
  | [] => [[]]
  | x::xs => (minimizing c B x).flatMap (fun p => (assignments c B xs).map (p::·))

def prefixCount : Nat → Nat
  | 0 | 1 | 2 | 3 => 1
  | n+4 => (2*(n+3)-3)*prefixCount (n+3)

def fiveWords := initial.flatMap (fun B => (grow B [4]).map (fun T =>
  [[0,1,2,4],[0,1,3,4],[0,2,3,4],[1,2,3,4]].map
    (fun q : List Nat => (code T q.toFinset).val)))

end BackboneSearch

namespace BackboneSearchChallenge
open BackboneSearch

theorem exact_projection (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    (∀ T∈grow B xs, bound c B xs ≤ retained B T c) ∧
    ∃ T∈grow B xs, retained B T c=bound c B xs := by
  sorry

theorem partial_lower (c : Costs) (B T : BTree) : retained B T c ≤ internal c T := by
  sorry

theorem safe_pruning (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs)
    (T : BTree) (child : T∈grow B xs) (k : Nat) («over» : k<bound c B xs) :
    k < internal c T := by
  sorry

theorem monotone_bound (c : Costs) (B : BTree) (x : Nat) (xs : List Nat)
    (valid : proper B (x::xs)) (p : List Bool) (edge : p∈sites B) :
    bound c B (x::xs) ≤ bound c (insertAt B p x) xs := by
  sorry

theorem weight_one {E} [DecidableEq E] (e : E) (n : Nat) (seen : E → Nat) :
    weight seen (List.replicate n e)*oddProduct (seen e) = oddProduct (seen e+n) := by
  sorry

theorem edge_count (B : BTree) : (sites B).length+1=2*(labs B).length := by
  sorry

theorem weight_product {E} [Fintype E] [DecidableEq E] (choices : List E) (seen : E → Nat) :
    weight seen choices * ∏ e,oddProduct (seen e) =
      ∏ e,oddProduct (seen e+choices.count e) := by
  sorry

theorem exact_count (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    ((grow B xs).filter (fun T => retained B T c = bound c B xs)).length =
      ((assignments c B xs).map (weight (fun _ => 0))).sum := by
  sorry

theorem private_patterns : fiveWords.Perm signatures ∧ signatures.length=15 ∧ radius [0,1,2,0]=2 ∧
    ((words 4).filter (fun v => radius v=0)).length=15 ∧
    ((words 4).filter (fun v => radius v=1)).length=60 ∧
    ((words 4).filter (fun v => radius v=2)).length=6 := by
  sorry

theorem separated (t : Nat) (pos : 0<t) :
    let xs := (List.range t).map (·+4)
    ∃ (prefer : Finset Nat → Fin 3),
      let c : Costs := fun q s => if s=prefer q then 0 else 1
      (∀ B∈initial, ∀ T∈grow B xs, 2*t ≤ internal c T) ∧
      (∃ B∈initial, ∃ T∈grow B xs, internal c T=2*t) ∧
      (initial.map (fun B => visit true c (2*t-1) B xs)).sum=3 ∧
      ∀ r, 4≤r → r≤t+4 → r.choose 4≤2*t-1 →
        prefixCount r≤(initial.map (fun B => visit false c (2*t-1) B xs)).sum := by
  sorry

end BackboneSearchChallenge
