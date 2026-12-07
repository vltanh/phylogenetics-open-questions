module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace AffineSP

noncomputable section

abbrev Col (d : ℕ) := Finset (Fin d)
abbrev Coord (d : ℕ) := Fin d → ℕ

def advance {d : ℕ} (x : Coord d) (mask : Col d) : Coord d :=
  fun i => x i + if i ∈ mask then 1 else 0

def endAt {d : ℕ} (masks : List (Col d)) : Coord d :=
  masks.foldl advance (fun _ => 0)

def lastAt {d : ℕ} : List (Col d) → Fin d → ℕ
  | [], _ => 0
  | mask :: rest, i =>
    let later := lastAt rest i
    if later > 0 then later + 1 else if i ∈ mask then 1 else 0

def canonical {d : ℕ} (r : Coord d) : Coord d :=
  fun i => ((Finset.univ.image r).filter (fun value => value < r i)).card

def shape {d : ℕ} (masks : List (Col d)) : Coord d := canonical (lastAt masks)

def appendShape {d : ℕ} (r : Coord d) (mask : Col d) : Coord d :=
  canonical (fun i => if i ∈ mask then Finset.univ.sup r + 1 else r i)

def orderedBell (b : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (b + 1),
    ((Finset.univ : Finset (Fin b → Fin k)).filter Function.Surjective).card

inductive Orientation where
  | neutral
  | left
  | right
  deriving DecidableEq

def orientation (a b : ℕ) : Orientation :=
  if b < a then .left else if a < b then .right else .neutral

structure Costs (α : Type) where
  openCost : ℚ → ℚ
  extendCost : ℚ → ℚ
  substitute : ℚ → α → α → ℚ

def Costs.affine {α : Type} (c : Costs α) : Prop :=
  (∃ a b : ℚ, ∀ u, c.openCost u = a + b * u) ∧
  (∃ a b : ℚ, ∀ u, c.extendCost u = a + b * u) ∧
  ∀ s t : α, ∃ a b : ℚ, ∀ u, c.substitute u s t = a + b * u

abbrev PairColumn (α : Type) := Option α × Option α

def pairAt {d : ℕ} {α : Type} (s : Fin d → List α)
    (i j : Fin d) (x : Coord d) (mask : Col d) : PairColumn α :=
  (if i ∈ mask then (s i)[x i]? else none, if j ∈ mask then (s j)[x j]? else none)

def projected {d : ℕ} {α : Type} (s : Fin d → List α) (i j : Fin d) :
    Coord d → List (Col d) → List (PairColumn α)
  | _, [] => []
  | x, mask :: rest =>
    let tail := projected s i j (advance x mask) rest
    let pair := pairAt s i j x mask
    if pair.1.isNone && pair.2.isNone then tail else pair :: tail

def pairDirection {α : Type} (pair : PairColumn α) : Orientation :=
  match pair with
  | (some _, none) => .left
  | (none, some _) => .right
  | _ => .neutral

def symbolCost {α : Type} (c : Costs α) (t : ℚ) (previous : Orientation) (pair : PairColumn α) : ℚ :=
  match pair with
  | (some a, some b) => c.substitute t a b
  | (none, none) => 0
  | _ => c.extendCost t + if previous = pairDirection pair then 0 else c.openCost t

def projectedCost {α : Type} (c : Costs α) (t : ℚ) :
    Orientation → List (PairColumn α) → ℚ
  | _, [] => 0
  | previous, pair :: rest => symbolCost c t previous pair + projectedCost c t (pairDirection pair) rest

def score {d : ℕ} {α : Type} (s : Fin d → List α) (weight : Fin d → Fin d → ℚ)
    (c : Costs α) (t : ℚ) (masks : List (Col d)) : ℚ :=
  ∑ i : Fin d, ∑ j : Fin d, if i < j then
    weight i j * projectedCost c t .neutral (projected s i j (fun _ => 0) masks) else 0

def stepCost {d : ℕ} {α : Type} (s : Fin d → List α) (weight : Fin d → Fin d → ℚ)
    (c : Costs α) (t : ℚ) (x r : Coord d) (mask : Col d) : ℚ :=
  ∑ i : Fin d, ∑ j : Fin d, if i < j then
    weight i j * symbolCost c t (orientation (r i) (r j)) (pairAt s i j x mask) else 0

def liftedScore {d : ℕ} {α : Type} (s : Fin d → List α) (weight : Fin d → Fin d → ℚ)
    (c : Costs α) (t : ℚ) : Coord d → Coord d → List (Col d) → ℚ
  | _, _, [] => 0
  | x, r, mask :: rest =>
    stepCost s weight c t x r mask +
      liftedScore s weight c t (advance x mask) (appendShape r mask) rest

def legal {d : ℕ} {α : Type} (s : Fin d → List α) (masks : List (Col d)) : Prop :=
  (∀ m ∈ masks, m.Nonempty) ∧ ∀ i, endAt masks i = (s i).length

def physicalEdges {d : ℕ} : Coord d → List (Col d) → List (Coord d × Col d)
  | _, [] => []
  | x, mask :: rest => (x, mask) :: physicalEdges (advance x mask) rest

def departures {d : ℕ} (reference actual : List (Col d)) : ℕ :=
  ((physicalEdges (fun _ => 0) actual).filter (fun edge =>
    ((physicalEdges (fun _ => 0) reference).any fun ref =>
      decide (ref.1 = edge.1 ∧ ref.2 ≠ edge.2)))).length

structure Arc (V : Type) where
  tail : V
  head : V
  cost : ℚ

def follows {V : Type} : V → V → List (Arc V) → Prop
  | start, finish, [] => start = finish
  | start, finish, edge :: rest => edge.tail = start ∧ follows edge.head finish rest

def pathCost {V : Type} (arcs : List (Arc V)) : ℚ := (arcs.map Arc.cost).sum

def suffixMin {V : Type} (edges : Set (Arc V)) (finish : V) (D : V → ℚ) : Prop :=
  ∀ v,
    IsLeast {cost | ∃ path : List (Arc V),
      follows v finish path ∧ (∀ edge ∈ path, edge ∈ edges) ∧ cost = pathCost path} (D v)

def optimalAt {I : Type} (a b : I → ℚ) (t : ℚ) (i : I) : Prop :=
  ∀ j, a i + b i * t ≤ a j + b j * t

def fixtureWords : Fin 3 → List Unit := ![[(), ()], [(), ()], [()]]
def reference : List (Col 3) := [{0,1}, {2}, {0,1}]
def firstEdit : List (Col 3) := [{1}, {0}, {2}, {0,1}]
def secondEdit : List (Col 3) := [{0,1}, {2}, {0}, {1}]
def bothEdits : List (Col 3) := [{1}, {0}, {2}, {0}, {1}]

def fixtureCost (masks : List (Col 3)) : ℚ :=
  score fixtureWords (fun _ _ => 1) ⟨fun _ => 1, fun _ => 1, fun _ _ _ => 0⟩ 0 masks

def anchoredWords : Fin 4 → List (Fin 2) := ![[0,0], [0,0], [1], [0,1,0]]
def anchoredReference : List (Col 4) := [{0,1,3}, {2,3}, {0,1,3}]
def anchoredFirst : List (Col 4) := [{1,3}, {0}, {2,3}, {0,1,3}]
def anchoredSecond : List (Col 4) := [{0,1,3}, {2,3}, {0}, {1,3}]
def anchoredBoth : List (Col 4) := [{1,3}, {0}, {2,3}, {0}, {1,3}]

def anchoredCost (masks : List (Col 4)) : ℚ :=
  let w : Fin 4 → Fin 4 → ℚ := fun i j => if j = 2 ∧ i < 2 then 1 / 4 else 1
  score anchoredWords w ⟨fun _ => 1, fun _ => 1, fun _ a b => if a = b then 0 else 9⟩ 0 masks

end

end AffineSP
