module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SlicedMSAChallenge

abbrev Grid (k : ℕ) := Fin k → ℕ
abbrev Mask (k : ℕ) := Fin k → Bool
abbrev Path (k : ℕ) := List (Mask k)

def advance {k : ℕ} (q : Grid k) (move : Mask k) : Grid k :=
  fun i => q i + if move i then 1 else 0

def nonemptyMask {k : ℕ} (move : Mask k) : Prop := ∃ i, move i = true

def vertices {k : ℕ} : Grid k → Path k → List (Grid k)
  | q, [] => [q]
  | q, move :: tail => q :: vertices (advance q move) tail

def endsAt {k : ℕ} (q : Grid k) (path : Path k) : Grid k :=
  path.foldl advance q

def boxPairs {α : Type*} (items : List α) : List (α × α) := items.zip (items.drop 1)

def gridRank {k : ℕ} (q : Grid k) : ℕ := ∑ i, q i

def chain {k : ℕ} (lengths : Grid k) (cuts : List (Grid k)) : Prop :=
  cuts.head? = some (fun _ => 0) ∧ cuts.getLast? = some lengths ∧
    ∀ box ∈ boxPairs cuts, (∀ i, box.1 i ≤ box.2 i) ∧ gridRank box.1 < gridRank box.2

def inBox {k : ℕ} (box : Grid k × Grid k) (q : Grid k) : Prop :=
  ∀ i, box.1 i ≤ q i ∧ q i ≤ box.2 i

def validPath {k : ℕ} (lengths : Grid k) (path : Path k) : Prop :=
  endsAt (fun _ => 0) path = lengths ∧ ∀ move ∈ path, nonemptyMask move

def visitsAll {k : ℕ} (cuts : List (Grid k)) (path : Path k) : Prop :=
  ∀ q ∈ cuts, q ∈ vertices (fun _ => 0) path

def edgeBox {k : ℕ} (cuts : List (Grid k)) (q r : Grid k) : Prop :=
  ∃ box ∈ boxPairs cuts, inBox box q ∧ inBox box r

def usesBoxEdges {k : ℕ} (cuts : List (Grid k)) (path : Path k) : Prop :=
  ∀ edge ∈ boxPairs (vertices (fun _ => 0) path), edgeBox cuts edge.1 edge.2

def pairFace {k : ℕ} (cuts : List (Grid k)) (i j : Fin k) (a b : ℕ) : Prop :=
  ∃ box ∈ boxPairs cuts, box.1 i ≤ a ∧ a ≤ box.2 i ∧ box.1 j ≤ b ∧ b ≤ box.2 j

inductive EndMode
  | charged
  | legacy
  | free

structure Model (α : Type*) (k : ℕ) where
  words : Fin k → List α
  residues : Option α → Option α → ℕ
  opening : ℕ
  weight : Fin k → Fin k → ℕ
  endMode : EndMode

def lengths {α : Type*} {k : ℕ} (m : Model α k) : Grid k :=
  fun i => (m.words i).length

def atEnd {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k) (i : Fin k) : Bool :=
  q i == 0 || q i == lengths m i

def alignLetter {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k) (move : Mask k) (i : Fin k) :
    Option α :=
  if move i then (m.words i)[q i]? else none

def pairStep {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k)
    (previous current : Mask k) (i j : Fin k) : ℕ :=
  let a := current i
  let b := current j
  let c := m.residues (alignLetter m q current i) (alignLetter m q current j)
  let g := if a ≠ b ∧ (previous i, previous j) ≠ (a, b) then m.opening else 0
  match m.endMode with
  | .charged => c + g
  | .legacy => c + if atEnd m q i || atEnd m q j then 0 else g
  | .free =>
    if (a && !b && atEnd m q j) || (!a && b && atEnd m q i) then 0 else c + g

def stateCost {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k) (prev move : Mask k) : ℕ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), m.weight i j * pairStep m q prev move i j

def scoreFrom {α : Type*} {k : ℕ} (m : Model α k) : Grid k → Mask k → Path k → ℕ
  | _, _, [] => 0
  | q, prev, move :: tail => stateCost m q prev move + scoreFrom m (advance q move) move tail

def score {α : Type*} {k : ℕ} (m : Model α k) (path : Path k) : ℕ :=
  scoreFrom m (fun _ => 0) (fun _ => true) path

def best {k : ℕ} (cost : Path k → ℕ) (allowed : Path k → Prop) (v : ℕ) : Prop :=
  (∃ path, allowed path ∧ cost path = v) ∧ ∀ path, allowed path → v ≤ cost path

def cutExample : Model Char 2 where
  words := fun i => if i.val = 0 then "ACCA".toList else "AA".toList
  residues := fun a b => if a = b then 0 else if a.isNone || b.isNone then 1 else 12
  opening := 5
  weight := fun _ _ => 1
  endMode := .charged

def pairCut : Grid 2 := fun i => if i.val = 0 then 2 else 1

def firstSide : Path 2 := [fun _ => true, fun i => i.val == 0]

def lastSide : Path 2 := [fun i => i.val == 0, fun _ => true]

end SlicedMSAChallenge
