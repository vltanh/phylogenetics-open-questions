module
public import CompleteMDC.Trees
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A I : Type} [DecidableEq A]

def support : Tree A → Finset A
  | .leaf x => {x}
  | .fork l r => support l ∪ support r

def copies (C : Finset A) : Tree A → ℕ
  | .leaf x => if x ∈ C then 1 else 0
  | .fork l r => copies C l + copies C r

def joins (C : Finset A) : Tree A → ℕ
  | .leaf _ => 0
  | .fork l r => joins C l + joins C r + if support l ∪ support r ⊆ C then 1 else 0

def lineages (C : Finset A) : Tree A → ℕ
  | .leaf x => if x ∈ C then 1 else 0
  | .fork l r => if support l ∪ support r ⊆ C then 1 else lineages C l + lineages C r

def score (g : Tree A) : Tree A → ℕ
  | .leaf _ => 0
  | .fork l r => score g l + score g r +
      (lineages (support l) g - 1) + (lineages (support r) g - 1)

def allEdges (s : Tree A) : Finset (Finset A) :=
  match s with
  | .leaf _ => ∅
  | .fork l r => insert (support l) (insert (support r) (allEdges l ∪ allEdges r))

def covers (g s : Tree A) := ∀ C ∈ allEdges s, 0 < copies C g

def complete (g : Tree A) : Tree A → Prop
  | .leaf _ => True
  | .fork l r => copies (support l) g = size l ∧ copies (support r) g = size r ∧
      complete g l ∧ complete g r

def average [Fintype I] (g : I → Tree A) (s : Tree A) :=
  (∑ i, (joins (support s) (g i) : ℝ)) / Fintype.card I

def edgeSum (f : Finset A → ℕ) : Tree A → ℕ
  | .leaf _ => 0
  | .fork l r => edgeSum f l + edgeSum f r + f (support l) + f (support r)

def contains (P C : Finset A) : ℕ := if P ⊆ C then 1 else 0

def depth (s : Tree A) (P : Finset A) := edgeSum (contains P) s

def graft (g : Tree A) : List (Tree A) → Tree A
  | [] => g
  | h :: t => graft (.fork g h) t

def bouquet (pairs : List (A × A)) :=
  pairs.map fun e => Tree.fork (Tree.leaf e.1) (Tree.leaf e.2)

def singles (xs : List A) := xs.map Tree.leaf

def load (l : List (Tree A)) (C : Finset A) := (l.map (lineages C)).sum

end CompleteMDC
