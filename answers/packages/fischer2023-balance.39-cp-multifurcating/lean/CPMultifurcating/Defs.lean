module
public import Mathlib
public noncomputable section
namespace CPMultifurcating

inductive Scheme where | original | compressed
deriving DecidableEq
inductive Tree where | node (degree : ℕ) (child : Fin degree → Tree)
def leaf := Tree.node 0 Fin.elim0
def Tree.children : Tree → List Tree
  | .node _ f => List.ofFn f
def allowed (k : ℕ) : Tree → Prop
  | .node d f => (d=0 ∨ (2≤d ∧ d≤k)) ∧ ∀ i, allowed k (f i)
def unaryFree : Tree → Prop
  | .node d f => d≠1 ∧ ∀ i, unaryFree (f i)
def leaves : Tree → ℕ
  | .node d f => if d=0 then 1 else (List.ofFn fun i => leaves (f i)).sum
def height : Tree → ℕ
  | .node d f => if d=0 then 0 else 1+(List.ofFn fun i => height (f i)).foldl max 0
inductive Same : Tree → Tree → Prop where
  | node {d e : ℕ} {f : Fin d → Tree} {g : Fin e → Tree} (p : Fin d ≃ Fin e)
      (h : ∀ i, Same (f i) (g (p i))) : Same (.node d f) (.node e g)

def sortedRanks (L : List ℕ) := L.mergeSort (fun i j => decide (j≤i))
def combine (s : Scheme) (k : ℕ) (L : List ℕ) : ℕ :=
  let xs := sortedRanks L
  if xs.isEmpty then 1 else
    let total := ((List.range xs.length).map (fun j =>
      ((xs[j]?.getD 0)+k-1-j).choose (k-j))).sum
    match s with
    | .original => total
    | .compressed => 1+total-(xs.head?.getD 0)
def rank (s : Scheme) (k : ℕ) : Tree → ℕ
  | .node _ f => combine s k (List.ofFn fun i => rank s k (f i))
def ordinal : Tree → Ordinal.{0}
  | .node _ f =>
      let a := (List.ofFn fun i => ordinal (f i)).mergeSort (fun i j => decide (j≤i))
      (a.map (fun t => Ordinal.omega0^t)).foldl (·+·) 0
def epsilonZero : Ordinal.{0} := ⨆ m : ℕ, ((fun a : Ordinal.{0} => Ordinal.omega0^a)^[m]) 0
def star (n : ℕ) := if n<2 then leaf else Tree.node n (fun _ => leaf)
def caterpillar : ℕ → Tree
  | 0 => leaf
  | 1 => leaf
  | n+2 => .node 2 (fun i => if i.val=0 then caterpillar (n+1) else leaf)
def balancedFuel (k : ℕ) : ℕ → ℕ → Tree
  | 0,_ => leaf
  | f+1,n => if n<2 then leaf else
      let d := min k n
      .node d (fun i => balancedFuel k f (n/d + if i.val<n%d then 1 else 0))
def balanced (k n : ℕ) := balancedFuel k n n
def perfect : ℕ → Tree
  | 0 => leaf
  | h+1 => .node 2 (fun _ => perfect h)
def nodeData (s : Scheme) (t : Tree) := (leaves t, rank s (max 2 (leaves t)) t)
def key (label : Tree → ℕ) (t : Tree) := sortedRanks (t.children.map label)
def respects (U : Tree → Prop) (label : Tree → ℕ) : Prop :=
  ∀ t u, U t → U u →
    (label t<label u ↔ height t<height u ∨ (height t=height u ∧ key label t<key label u))
def binomialSteps (k : ℕ) : Tree → ℕ
  | .node d f => ((List.range d).map (fun j => k-j)).sum +
      (List.ofFn fun i => binomialSteps k (f i)).sum
end CPMultifurcating
