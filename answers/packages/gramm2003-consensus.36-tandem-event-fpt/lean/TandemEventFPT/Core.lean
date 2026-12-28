module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace TandemEventFPT

abbrev Word (length : Nat) (alphabet : Type) := Fin length → alphabet

structure Event where
  start : Nat
  width : Nat
  deriving DecidableEq

structure PartialHistory where
  living : List Nat
  edges : List (Nat × Nat)
  nextVertex : Nat
  events : List Event

def initial : PartialHistory := ⟨[0], [], 1, []⟩

def extend (blockBound : Nat) (history : PartialHistory) (event : Event) :
    Option PartialHistory := do
  if event.width = 0 ∨ blockBound < event.width ∨
      history.living.length < event.start + event.width then
    none
  else
    let parents := (history.living.drop event.start).take event.width
    let children := (List.range event.width).map (history.nextVertex + ·)
    let copies := children.map (event.width + ·)
    return {
      living := history.living.take event.start ++ children ++ copies ++
        history.living.drop (event.start + event.width)
      edges := history.edges ++ parents.zip children ++ parents.zip copies
      nextVertex := history.nextVertex + 2 * event.width
      events := history.events ++ [event]
    }

def replay (blockBound : Nat) (events : List Event) : Option PartialHistory :=
  events.foldlM (extend blockBound) initial

def eventChoices (live blockBound : Nat) : List Event :=
  (List.range live).flatMap fun start =>
    (List.range (min blockBound (live - start))).map fun width => ⟨start, width + 1⟩

def search (n blockBound : Nat) : Nat → PartialHistory → List PartialHistory
  | 0, history =>
      if history.living.length = n then [history] else []
  | k + 1, history =>
      if history.living.length = n then [history]
      else if n < history.living.length then []
      else
        (eventChoices history.living.length blockBound).flatMap fun event =>
          match extend blockBound history event with
          | none => []
          | some next => search n blockBound k next

def histories (n k blockBound : Nat) : List PartialHistory :=
  search n blockBound k initial

noncomputable section

def siteCost {alphabet : Type} [Fintype alphabet] [DecidableEq alphabet]
    (history : PartialHistory) (observed : List alphabet)
    (cost : alphabet → alphabet → Nat) : WithTop Nat := by
  classical
  let observations := history.living.zip observed
  let rows := (List.range history.nextVertex).reverse.foldl
    (fun (table : Array (alphabet → WithTop Nat)) v =>
      let row : alphabet → WithTop Nat := fun a =>
        match observations.find? (fun entry => entry.1 == v) with
        | some (_, label) => if a = label then 0 else ⊤
        | none =>
            (((history.edges.filter (fun edge => edge.1 == v)).map
              (fun edge => (Finset.univ : Finset alphabet).inf fun b =>
                (cost a b : WithTop Nat) + (table[edge.2]!) b)).sum)
      table.set! v row)
    (Array.replicate history.nextVertex (fun _ => ⊤))
  exact (Finset.univ : Finset alphabet).inf fun a => (rows[0]!) a

def score {n length : Nat} {alphabet : Type} [Fintype alphabet] [DecidableEq alphabet]
    (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat)
    (history : PartialHistory) : WithTop Nat :=
  ((history.events.map fun event => charge event.width).sum : WithTop Nat) +
    ∑ pos : Fin length, siteCost history (List.ofFn fun i => observed i pos) (cost pos)

def optimum {n length : Nat} {alphabet : Type} [Fintype alphabet] [DecidableEq alphabet]
    (k blockBound : Nat) (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat) : WithTop Nat :=
  ((histories n k blockBound).map (score observed cost charge)).foldl min ⊤

def fits {n length : Nat} {alphabet : Type} (history : PartialHistory)
    (observed : Fin n → Word length alphabet) (label : Nat → Word length alphabet) : Prop :=
  ∀ i : Fin n, (history.living[i.val]?).map label = some (observed i)

def labeledSiteTotal {length : Nat} {alphabet : Type}
    (history : PartialHistory) (label : Nat → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat) : Nat :=
  (history.events.map fun event => charge event.width).sum +
    (history.edges.map fun edge => ∑ p : Fin length, cost p (label edge.1 p) (label edge.2 p)).sum

def largestBlock (history : PartialHistory) : Nat :=
  (history.events.map Event.width).foldl max 0

def optimumWithMaximum {n length : Nat} {alphabet : Type}
    [Fintype alphabet] [DecidableEq alphabet]
    (k blockSize : Nat) (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat) : WithTop Nat :=
  (((histories n k blockSize).filter fun history => largestBlock history == blockSize).map
    (score observed cost charge)).foldl min ⊤

def feasibleWithMaximum {n length : Nat} {alphabet : Type} (k blockSize : Nat)
    (observed : Fin n → Word length alphabet)
    (cost : Fin length → alphabet → alphabet → Nat) (charge : Nat → Nat)
    (threshold : Nat) : Prop :=
  ∃ (events : List Event) (history : PartialHistory) (label : Nat → Word length alphabet),
    events.length ≤ k ∧ replay blockSize events = some history ∧
    history.living.length = n ∧ largestBlock history = blockSize ∧ fits history observed label ∧
    labeledSiteTotal history label cost charge ≤ threshold

def feasible {n length : Nat} {alphabet : Type} (k blockBound : Nat)
    (observed : Fin n → Word length alphabet) (distance : Word length alphabet →
      Word length alphabet → Nat) (charge : Nat → Nat) (threshold : Nat) : Prop :=
  ∃ (events : List Event) (history : PartialHistory) (label : Nat → Word length alphabet),
    events.length ≤ k ∧ replay blockBound events = some history ∧
    history.living.length = n ∧ fits history observed label ∧
    (events.map fun event => charge event.width).sum +
      (history.edges.map fun edges => distance (label edges.1) (label edges.2)).sum ≤ threshold

def siteDistance {length : Nat} {alphabet : Type}
    (cost : Fin length → alphabet → alphabet → Nat) (x y : Word length alphabet) : Nat :=
  ∑ p : Fin length, cost p (x p) (y p)

abbrev Graph (v : Nat) := List (Fin v × Fin v)

def maxCut {v : Nat} (edges : Graph v) : Nat := by
  classical
  exact (Finset.univ : Finset (Fin v → Bool)).sup fun labels =>
    (edges.filter fun pair => labels pair.1 != labels pair.2).length

def maxDegreeThree {v : Nat} (edges : Graph v) : Prop :=
  ∀ i : Fin v, (edges.filter fun edge => edge.1 == i || edge.2 == i).length ≤ 3

abbrev HitColumn (v : Nat) := Fin (6 * v + 4) → Bool

def markInterval {v : Nat} (first count : Nat) : HitColumn v :=
  fun i => decide (first ≤ i.val ∧ i.val < first + count)

def heavy {v : Nat} (edges : Graph v) : Nat :=
  1 + 2 * (6 * v + 4) * (8 * v + edges.length)

def activeP (i : Nat) : Bool := i == 1 || i == 2 || i == 5
def activeQ (i : Nat) : Bool := i == 0 || i == 1 || i == 3
def neutral (i : Nat) : Bool := decide (3 ≤ i)

def graftColumn {v : Nat} (pattern : Nat → Nat → Bool) : HitColumn v :=
  fun i =>
    if i.val < 2 then i.val == 1
    else if 6 * v + 2 ≤ i.val then i.val == 6 * v + 3
    else pattern ((i.val - 2) / 6) ((i.val - 2) % 6)

def reductionColumns {v : Nat} (edges : Graph v) : List (HitColumn v) :=
  let splits :=
    [markInterval 0 2, markInterval (6 * v + 2) 2] ++
      (List.range v).flatMap fun i =>
        [markInterval (2 + 6 * i) 6, markInterval (2 + 6 * i) 3, markInterval (5 + 6 * i) 3]
  let shaping := (List.range v).flatMap fun i =>
    List.replicate 4 (graftColumn fun groupIndex j => if groupIndex == i then activeP j else neutral j) ++
    List.replicate 4 (graftColumn fun groupIndex j => if groupIndex == i then activeQ j else neutral j)
  let cut := edges.map fun (i, j) =>
    graftColumn fun groupIndex k =>
      if groupIndex == i.val then activeP k
      else if groupIndex == j.val then !(activeP k)
      else neutral k
  (splits.flatMap (List.replicate (heavy edges))) ++ shaping ++ cut

def columnWords {v : Nat} (columns : List (HitColumn v)) :
    Fin (6 * v + 4) → Word columns.length Bool :=
  fun i j => columns.get j i

def cutBaseline {v : Nat} (edges : Graph v) : Nat :=
  heavy edges * (3 * v + 2) + 8 * v * (v + 3) + edges.length * (v + 5)

def bitChange (x y : Bool) : Nat := if x = y then 0 else 1

abbrev CNF (m : Nat) := List (List (Fin m × Bool))
abbrev TaggedWord (m : Nat) := Fin 4 × Word m Bool × Word m Bool

def satisfies {m : Nat} (formula : CNF m) (assignment : Word m Bool) : Bool :=
  formula.all fun clause => clause.any fun literal => assignment literal.1 == literal.2

def isSuccess {m : Nat} (decode : Word m Bool → Option (CNF m))
    (terminal witness : TaggedWord m) : Prop :=
  terminal.1.val < 3 ∧ (∀ i : Fin m, terminal.2.2 i = false) ∧ witness.1.val = 3 ∧
    terminal.2.1 = witness.2.1 ∧
    ∃ formula, decode witness.2.1 = some formula ∧ satisfies formula witness.2.2 = true

def codedMetric {m : Nat} (decode : Word m Bool → Option (CNF m))
    (x y : TaggedWord m) : Nat := by
  classical
  exact if x = y then 0 else if isSuccess decode x y ∨ isSuccess decode y x then 1 else 2

def terminalWord {m : Nat} (code : Word m Bool) (tag : Fin 3) : TaggedWord m :=
  (⟨tag.val, by omega⟩, code, fun _ => false)

def threeTerms {m : Nat} (decode : Word m Bool → Option (CNF m))
    (code : Word m Bool) (center : TaggedWord m) : Nat :=
  ∑ tag : Fin 3, codedMetric decode center (terminalWord code tag)

end

end TandemEventFPT
