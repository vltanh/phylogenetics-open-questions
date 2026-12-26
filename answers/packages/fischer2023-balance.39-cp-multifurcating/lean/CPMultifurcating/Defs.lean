module
public import Mathlib
@[expose] public noncomputable section
namespace CPMultifurcating

inductive Scheme where | original | compressed
deriving DecidableEq
inductive Tree where | node (degree : ℕ) (child : Fin degree → Tree)
def leaf := Tree.node 0 Fin.elim0
def Tree.children : Tree → List Tree
  | .node _ f => List.ofFn f
def allowed (k : ℕ) (t : Tree) : Prop :=
  Tree.rec (motive := fun _ => Prop)
    (fun d _ children => (d = 0 ∨ (2 ≤ d ∧ d ≤ k)) ∧ ∀ i, children i) t

def unaryFree (t : Tree) : Prop :=
  Tree.rec (motive := fun _ => Prop)
    (fun d _ children => d ≠ 1 ∧ ∀ i, children i) t

def leaves (t : Tree) : ℕ :=
  Tree.rec (motive := fun _ => ℕ)
    (fun d _ childCounts => if d = 0 then 1 else (List.ofFn childCounts).sum) t

def height : Tree → ℕ
  | .node d f => if d=0 then 0 else 1+(List.ofFn fun i => height (f i)).foldl max 0
inductive Same : Tree → Tree → Prop where
  | node {d e : ℕ} {f : Fin d → Tree} {g : Fin e → Tree} (p : Fin d ≃ Fin e)
      (h : ∀ i, Same (f i) (g (p i))) : Same (.node d f) (.node e g)

def sortedRanks (L : List ℕ) := L.mergeSort (fun i j => decide (j ≤ i))
def combine (s : Scheme) (k : ℕ) (L : List ℕ) : ℕ :=
  let xs := sortedRanks L
  if xs.isEmpty then 1 else
    let total := ((List.range xs.length).map (fun j =>
      ((xs[j]?.getD 0)+k-1-j).choose (k-j))).sum
    Scheme.rec (motive := fun _ => ℕ) total (1 + total - (xs.head?.getD 0)) s

def rank (s : Scheme) (k : ℕ) (t : Tree) : ℕ :=
  Tree.rec (motive := fun _ => ℕ)
    (fun _ _ childRanks => combine s k (List.ofFn childRanks)) t

def ordinal (t : Tree) : Ordinal.{0} :=
  Tree.rec (motive := fun _ => Ordinal.{0})
    (fun _ _ childOrdinals =>
      let a := (List.ofFn childOrdinals).mergeSort (fun i j => decide (j ≤ i))
      (a.map (fun a => Ordinal.omega0 ^ a)).foldl (· + ·) 0) t
def epsilonZero : Ordinal.{0} := ⨆ m : ℕ, ((fun a : Ordinal.{0} => Ordinal.omega0^a)^[m]) 0
def star (n : ℕ) := if n<2 then leaf else Tree.node n (fun _ => leaf)
def caterpillar (n : ℕ) : Tree :=
  Nat.rec leaf
    (fun m prior => if m = 0 then leaf else Tree.node 2 (fun i => if i.val = 0 then prior else leaf)) n

def balancedFuel (k fuel : ℕ) : ℕ → Tree :=
  Nat.rec (motive := fun _ => ℕ → Tree)
    (fun _ => leaf)
    (fun _ prior n =>
      if n < 2 then leaf else
        let d := min k n
        .node d (fun i => prior (n / d + if i.val < n % d then 1 else 0))) fuel

def balanced (k n : ℕ) := balancedFuel k n n
def perfect : ℕ → Tree
  | 0 => leaf
  | h+1 => .node 2 (fun _ => perfect h)
def nodeData (s : Scheme) (t : Tree) := (leaves t, rank s (max 2 (leaves t)) t)
def key (label : Tree → ℕ) (t : Tree) := sortedRanks (t.children.map label)
def respects (U : Tree → Prop) (label : Tree → ℕ) : Prop :=
  ∀ t u, U t → U u →
    (label t<label u ↔ height t<height u ∨ (height t=height u ∧ key label t<key label u))
def binomialSteps (k : ℕ) (t : Tree) : ℕ :=
  Tree.rec (motive := fun _ => ℕ)
    (fun d _ childSteps => ((List.range d).map (fun j => k - j)).sum +
      (List.ofFn childSteps).sum) t

end CPMultifurcating
