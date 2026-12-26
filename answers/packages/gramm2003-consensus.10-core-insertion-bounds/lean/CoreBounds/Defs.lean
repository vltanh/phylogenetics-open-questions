module

public import Mathlib

/-! # Canonical definitions for core insertion bounds

A rooted binary syntax is an unrooted binary tree with one distinguished leaf
removed and its adjacent vertex made the root. Every syntax node corresponds to
one edge of the original unrooted tree. `decorate` performs simultaneous edge
insertions as literal binary trees, and `prune` deletes leaves and suppresses
unary vertices. The arithmetic statements use the 15 actual five-taxon profiles.
The shared block is copied verbatim into the independent Challenge.
-/

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace CoreBounds
open scoped BigOperators

inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | fork : BTree α → BTree α → BTree α
  deriving DecidableEq

def mergeOpt {α : Type*} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, b => b
  | a, none => a
  | some a, some b => some (.fork a b)

def prune {α : Type*} (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork a b => mergeOpt (prune keep a) (prune keep b)

def allLeaves {α : Type*} (keep : α → Bool) : BTree α → Prop
  | .leaf a => keep a = true
  | .fork a b => allLeaves keep a ∧ allLeaves keep b

def graft {α : Type*} : List α → BTree α → BTree α
  | [], t => t
  | a :: xs, t => .fork (.leaf a) (graft xs t)

def decorate {α : Type*} (bucket : List Bool → List α) : BTree α → BTree α
  | .leaf a => graft (bucket []) (.leaf a)
  | .fork a b => graft (bucket [])
      (.fork (decorate (fun p => bucket (false :: p)) a)
             (decorate (fun p => bucket (true :: p)) b))

def nodePaths {α : Type*} : BTree α → List (List Bool)
  | .leaf _ => [[]]
  | .fork a b => [] :: ((nodePaths a).map (false :: ·) ++
                        (nodePaths b).map (true :: ·))

def leafCount {α : Type*} : BTree α → ℕ
  | .leaf _ => 1
  | .fork a b => leafCount a + leafCount b

/-- Minimum over an explicitly finite, nonempty state set. -/
noncomputable def minimum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) : ℚ :=
  (Finset.univ.image f).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- For core labels 0,1,2,3 and outside label 4, the four arm supports are
0124,0134,0234,1234. Codes are ab|cd, ac|bd, ad|bc in increasing label order.
Rows enumerate the five insertions into each of the three core quartets. -/
def quintetCode : Fin 3 → Fin 5 → Fin 4 → Fin 3 :=
  ![ ![ ![2,2,2,2], ![1,1,2,2], ![0,0,2,2], ![0,0,1,1], ![0,0,0,0] ],
     ![ ![2,2,2,1], ![0,2,1,1], ![1,2,0,1], ![1,1,0,2], ![1,0,0,0] ],
     ![ ![2,2,2,0], ![2,0,0,0], ![2,1,1,0], ![1,1,1,2], ![0,1,1,1] ] ]


/-- Literal cores after removal of anchor leaf 0. -/
def coreSyntax : Fin 3 → BTree (Fin 5) :=
  ![.fork (.leaf 1) (.fork (.leaf 2) (.leaf 3)),
    .fork (.leaf 2) (.fork (.leaf 1) (.leaf 3)),
    .fork (.leaf 3) (.fork (.leaf 1) (.leaf 2))]

def edgePath : Fin 5 → List Bool := ![[], [false], [true], [true,false], [true,true]]

def localSyntax (t : Fin 3) (e : Fin 5) : BTree (Fin 5) :=
  decorate (fun p => if p = edgePath e then [4] else []) (coreSyntax t)

def leafSet {α : Type*} [DecidableEq α] : BTree α → Finset α
  | .leaf a => {a}
  | .fork a b => leafSet a ∪ leafSet b

def clusterSets {α : Type*} [DecidableEq α] : BTree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .fork a b => insert (leafSet a ∪ leafSet b) (clusterSets a ∪ clusterSets b)

/-- Some actual edge has a,b on one side and c,d on the other. -/
def separated (tree : BTree (Fin 5)) (a b c d : Fin 5) : Bool :=
  decide (∃ C ∈ clusterSets tree,
    ((a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨
     (c ∈ C ∧ d ∈ C ∧ a ∉ C ∧ b ∉ C)))

def observedCode (tree : BTree (Fin 5)) (a b c d : Fin 5) : Fin 3 :=
  if separated tree a b c d then 0 else if separated tree a c b d then 1 else 2

def armLabels : Fin 4 → Fin 4 → Fin 5 :=
  ![![0,1,2,4], ![0,1,3,4], ![0,2,3,4], ![1,2,3,4]]

/-- A fully explicit nonnegative weighted example. -/
def exampleArm (a : Fin 4) (q : Fin 3) : ℚ :=
  if q = (![0,1,2,2] : Fin 4 → Fin 3) a then 0 else (![2,3,5,7] : Fin 4 → ℚ) a

structure CoreProfile (ι : Type*) where
  central : Fin 3
  arms : ι → Fin 4 → Fin 3
  admissible : ∀ i, ∃ e : Fin 5, ∀ a, arms i a = quintetCode central e a

def armCost {ι : Type*} (w : ι → Fin 4 → Fin 3 → ℚ)
    (i : ι) (t : Fin 3) (e : Fin 5) : ℚ :=
  ∑ a : Fin 4, w i a (quintetCode t e a)

noncomputable def conditionalBound {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (t : Fin 3) : ℚ :=
  center t + ∑ i, minimum (armCost w i t)

noncomputable def coreBound {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) : ℚ :=
  minimum (conditionalBound center w)

def profileCost {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) : ℚ :=
  center p.central + ∑ i, ∑ a, w i a (p.arms i a)

noncomputable def normalized {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℚ) (a : α) : ℚ := f a - minimum f

noncomputable def independentCost {σ α : Type*} [Fintype σ] [Fintype α]
    [Nonempty α] (w : σ → α → ℚ) : ℚ := ∑ q, minimum (w q)

def totalCost {σ α : Type*} [Fintype σ] (w : σ → α → ℚ) (p : σ → α) : ℚ :=
  ∑ q, w q (p q)

/-- A support is selected by core C exactly when at most one label is outside C. -/
def selected {α : Type*} [DecidableEq α] (C Q : Finset α) : Prop :=
  (Q \ C).card ≤ 1

instance {α : Type*} [DecidableEq α] (C Q : Finset α) : Decidable (selected C Q) := by
  unfold selected
  infer_instance

noncomputable def selectedOptimum {α τ : Type*} [DecidableEq α]
    [Fintype τ] [Nonempty τ] (supports : Finset (Finset α))
    (cost : τ → Finset α → ℚ) (C : Finset α) : ℚ :=
  minimum (fun t => ∑ Q ∈ supports, if selected C Q then cost t Q else 0)

/-- The only other four-cores affected by editing quartet K remove one element
of K and add one element outside K. -/
def replacement {α : Type*} [DecidableEq α]
    (K : Finset α) (a x : α) : Finset α := insert x (K.erase a)

end CoreBounds
-- END SHARED DEFINITIONS
