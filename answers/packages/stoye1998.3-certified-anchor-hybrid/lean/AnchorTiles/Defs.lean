import Mathlib

open scoped BigOperators ENNReal NNReal

namespace AnchorTilesChallenge

noncomputable section

abbrev Cost := ℝ≥0∞
abbrev Coord (size : ℕ) := Fin size → ℕ
abbrev Move (size : ℕ) := Fin size → Bool
abbrev Path (size : ℕ) := List (Move size)

def bit (value : Bool) : ℕ := if value then 1 else 0

def next {size : ℕ} (positionBefore : Coord size) (move : Move size) : Coord size :=
  fun i => positionBefore i + bit (move i)

def annotated {size : ℕ} : Path size → Coord size → List (Coord size × Move size)
  | [], _ => []
  | move :: rest, positionBefore => (positionBefore, move) :: annotated rest (next positionBefore move)

def vertices {size : ℕ} (path : Path size) : List (Coord size) :=
  (fun _ => 0) :: (annotated path (fun _ => 0)).map (fun step => next step.1 step.2)

def legal {size : ℕ} (lengths : Coord size) (path : Path size) : Prop :=
  path.foldl next (fun _ => 0) = lengths ∧ (∀ move ∈ path, ∃ i, move i = true)

def visits {size : ℕ} (path : Path size) (position : Coord size) : Prop :=
  position ∈ vertices path

def alignsColumn {size : ℕ} (path : Path size) (position : Coord size) : Prop :=
  ∃ step ∈ annotated path (fun _ => 0), next step.1 step.2 = position ∧ ∀ i, step.2 i = true

def pairCoord (i j : ℕ) : Coord 2 := fun t => if t.val = 0 then i else j

def project {size : ℕ} (path : Path size) (i j : Fin size) : Path 2 :=
  (path.filter (fun move => move i || move j)).map
    (fun move t => if t.val = 0 then move i else move j)

inductive Mode where
  | neutral
  | fromLeft
  | fromRight
  deriving DecidableEq

structure Model (α : Type*) (size : ℕ) where
  words : Fin size → List α
  substitution : α → α → ℝ≥0
  opening : ℝ≥0
  extension : ℝ≥0
  weight : Fin size → Fin size → ℝ≥0

def lengths {α : Type*} {size : ℕ} (model : Model α size) : Coord size :=
  fun i => (model.words i).length

def pairStep {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (position : Coord 2) (move : Move 2) (incoming : Mode) : Mode × Cost :=
  match (move 0, move 1) with
  | (false, false) => (incoming, 0)
  | (true, false) =>
    (.fromLeft, (model.extension : Cost) + if incoming = .fromLeft then 0 else (model.opening : Cost))
  | (false, true) =>
    (.fromRight, (model.extension : Cost) + if incoming = .fromRight then 0 else (model.opening : Cost))
  | (true, true) =>
    let a := (model.words i)[position 0]?
    let b := (model.words j)[position 1]?
    (.neutral, match a, b with
      | some x, some y => (model.substitution x y : Cost)
      | _, _ => ⊤)

def pairReplay {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size) :
    Path 2 → Coord 2 → Mode → Mode × Cost
  | [], _, mode => (mode, 0)
  | move :: rest, position, mode =>
    let step := pairStep model i j position move mode
    let suffix := pairReplay model i j rest (next position move) step.1
    (suffix.1, step.2 + suffix.2)

def pairScore {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size) (path : Path 2) : Cost :=
  (pairReplay model i j path (fun _ => 0) .neutral).2

def pairs (size : ℕ) : Finset (Fin size × Fin size) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def wsp {α : Type*} {size : ℕ} (model : Model α size) (path : Path size) : Cost :=
  ∑ p ∈ pairs size, (model.weight p.1 p.2 : Cost) *
    pairScore model p.1 p.2 (project path p.1 p.2)

abbrev Modes (size : ℕ) := Fin size → Fin size → Mode

def startModes (size : ℕ) : Modes size := fun _ _ => .neutral

def tileReplay {α : Type*} {size : ℕ} (model : Model α size)
    (start : Coord size) (incoming : Modes size) (path : Path size) (i j : Fin size) :
    Mode × Cost :=
  pairReplay model i j (project path i j) (pairCoord (start i) (start j)) (incoming i j)

def tileCost {α : Type*} {size : ℕ} (model : Model α size)
    (start : Coord size) (incoming : Modes size) (path : Path size) : Cost :=
  ∑ p ∈ pairs size, (model.weight p.1 p.2 : Cost) *
    (tileReplay model start incoming path p.1 p.2).2

def tileMinimum {α : Type*} {size : ℕ} (model : Model α size)
    (start finish : Coord size) (incoming : Modes size) (extra : Path size → Prop) : Cost :=
  sInf { value | ∃ path : Path size,
    path.foldl next start = finish ∧ (∀ move ∈ path, ∃ i, move i = true) ∧
      extra path ∧ value = tileCost model start incoming path }

def pairMinimum {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (extra : Path 2 → Prop) : Cost :=
  sInf { value | ∃ path : Path 2,
    legal (pairCoord (lengths model i) (lengths model j)) path ∧
      extra path ∧ value = pairScore model i j path }

def pairOpt {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size) : Cost :=
  pairMinimum model i j (fun _ => True)

def pairLower {α : Type*} {size : ℕ} (model : Model α size) : Cost :=
  ∑ p ∈ pairs size, (model.weight p.1 p.2 : Cost) * pairOpt model p.1 p.2

def avoidVertex {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size) (q : Coord 2) : Cost :=
  pairMinimum model i j (fun path => ¬ visits path q)

def avoidMatch {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size) (q : Coord 2) : Cost :=
  pairMinimum model i j (fun path => ¬ alignsColumn path q)

def rank (q : Coord 2) : ℕ := q 0 + q 1

def avoidsRankByDiagonal (path : Path 2) (r : ℕ) : Prop :=
  ∃ step ∈ annotated path (fun _ => 0),
    rank step.1 + 1 = r ∧ step.2 0 = true ∧ step.2 1 = true

def firstRowLabel (step : Coord 2 × Move 2) : ℕ :=
  if step.2 1 then step.1 1 + 1 else 0

def matchesLabel (path : Path 2) (i label : ℕ) : Prop :=
  ∃ step ∈ annotated path (fun _ => 0),
    step.2 0 = true ∧ step.1 0 + 1 = i ∧ firstRowLabel step = label

def cutPenalty {α : Type*} {size : ℕ} (model : Model α size) (q : Coord size) : Cost :=
  sInf { value | ∃ p ∈ pairs size,
    let avoided := avoidVertex model p.1 p.2 (pairCoord (q p.1) (q p.2))
    avoided ≠ ⊤ ∧ value = (model.weight p.1 p.2 : Cost) * (avoided - pairOpt model p.1 p.2) }

def anchorCapacity {α : Type*} {size : ℕ}
    (model : Model α size) (p : Coord size) (i j : Fin size) : Cost :=
  let a := min i j
  let b := max i j
  (model.weight a b : Cost) *
    (avoidMatch model a b (pairCoord (p a) (p b)) - pairOpt model a b)

def anchorPenalty {α : Type*} {size : ℕ} (model : Model α size) (p : Coord size) : Cost :=
  sInf { value | ∃ s : Finset (Fin size), s.Nonempty ∧ s ≠ Finset.univ ∧
    value = ∑ i ∈ s, ∑ j ∈ Finset.univ \ s, anchorCapacity model p i j }

structure Plan (size : ℕ) where
  cuts : List (Coord size)
  anchors : List (Coord size)

def inPlan {size : ℕ} (path : Path size) (plan : Plan size) : Prop :=
  (∀ c ∈ plan.cuts, visits path c) ∧ (∀ p ∈ plan.anchors, alignsColumn path p)

def validPlan {α : Type*} {size : ℕ} (model : Model α size) (plan : Plan size) : Prop :=
  (∀ c ∈ plan.cuts, ∀ i, c i ≤ lengths model i) ∧
    (∀ p ∈ plan.anchors, ∀ i, 0 < p i ∧ p i ≤ lengths model i)

def prefCost {α : Type*} {size : ℕ} (model : Model α size) (plan : Plan size) : Cost :=
  sInf { value | ∃ path : Path size, legal (lengths model) path ∧ inPlan path plan ∧
    value = wsp model path }

def freeCost {α : Type*} {size : ℕ} (model : Model α size) : Cost :=
  sInf { value | ∃ path : Path size, legal (lengths model) path ∧ value = wsp model path }

def outsideLower {α : Type*} {size : ℕ} (model : Model α size) (plan : Plan size) : Cost :=
  pairLower model + sInf { value |
    (∃ c ∈ plan.cuts, value = cutPenalty model c) ∨
      (∃ p ∈ plan.anchors, value = anchorPenalty model p) }

end

end AnchorTilesChallenge
