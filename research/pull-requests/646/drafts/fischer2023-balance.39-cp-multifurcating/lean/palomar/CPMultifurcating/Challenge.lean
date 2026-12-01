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

namespace CPMultifurcatingChallenge
open CPMultifurcating Filter Topology
open scoped BigOperators

theorem fullComparison (s : Scheme) (k : ℕ) (hk : 2≤k) (t u : Tree) (ht : allowed k t) (hu : allowed k u) : (rank s k t<rank s k u ↔ ordinal t<ordinal u) ∧ (rank s k t=rank s k u ↔ Same t u) := by
  sorry

theorem extrema (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (t : Tree) (ha : allowed k t) (h : leaves t=n) : rank s k (balanced k n)≤rank s k t ∧ rank s k t≤rank s k (caterpillar n) ∧ (rank s k t=rank s k (balanced k n) ↔ Same t (balanced k n)) ∧ (rank s k t=rank s k (caterpillar n) ↔ Same t (caterpillar n)) := by
  sorry

theorem extremizersAdmissible (k n : ℕ) (hk : 2≤k) (hn : 1≤n) : allowed k (balanced k n) ∧ leaves (balanced k n)=n ∧ allowed k (caterpillar n) ∧ leaves (caterpillar n)=n := by
  sorry

theorem unrestrictedStar (s : Scheme) (k n : ℕ) (hk : 2≤k) (hn : 1≤n) (h : n≤k) : Same (balanced k n) (star n) ∧ rank s k (star n)=n := by
  sorry

theorem binaryPowerMinimum (s : Scheme) (k h : ℕ) (hk : 2≤k) (t : Tree) (ht : allowed 2 t) (hn : leaves t=2^h) : rank s k (perfect h)≤rank s k t ∧ (rank s k (perfect h)=rank s k t ↔ Same t (perfect h)) := by
  sorry

theorem capRecursion (s : Scheme) : ∃ G : List (ℕ × ℕ) → ℕ × ℕ, (∀ a b, a.Perm b → G a=G b) ∧ ∀ t, unaryFree t → nodeData s t=G (t.children.map (nodeData s)) := by
  sorry

theorem binomialCost (k : ℕ) (hk : 2≤k) (t : Tree) (ha : allowed k t) : binomialSteps k t ≤ (2*leaves t-2)*k := by
  sorry

theorem compressedComparison (U : Tree → Prop) (label : Tree → ℕ) (closed : ∀ t, U t → ∀ u ∈ t.children, U u) (valid : ∀ t, U t → unaryFree t) (order : respects U label) (t u : Tree) (ht : U t) (hu : U u) : label t<label u ↔ ordinal t<ordinal u := by
  sorry

theorem ordinalType : (∀ t, unaryFree t → ordinal t<epsilonZero) ∧ ∃ encode : {a : Ordinal.{0} // a<epsilonZero} → Tree, (∀ a, unaryFree (encode a)) ∧ ∀ a b, a.val<b.val ↔ ordinal (encode a)<ordinal (encode b) := by
  sorry

theorem noIntegerOrder : ¬∃ f : Tree → ℤ, ∀ t u, unaryFree t → unaryFree u → (ordinal t<ordinal u ↔ f t<f u) := by
  sorry
end CPMultifurcatingChallenge
