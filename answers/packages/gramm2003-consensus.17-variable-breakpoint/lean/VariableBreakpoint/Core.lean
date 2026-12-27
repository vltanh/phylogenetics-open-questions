import Mathlib

namespace VariableBreakpoint

noncomputable section

open scoped BigOperators

abbrev Copy := Nat × Nat
abbrev SignedFamily := Nat × Bool
abbrev Word := List SignedFamily

structure Occurrence where
  copy : Copy
  forward : Bool
  deriving DecidableEq

abbrev LabelledWord := List Occurrence

inductive Endpoint where
  | start
  | finish
  | terminal (copy : Copy) (head : Bool)
  deriving DecidableEq, BEq

abbrev Adjacency := Finset Endpoint

def edge (left right : Endpoint) : Adjacency := {left, right}

def incoming (o : Occurrence) : Endpoint := .terminal o.copy (!o.forward)

def outgoing (o : Occurrence) : Endpoint := .terminal o.copy o.forward

def adjFrom (left : Endpoint) : LabelledWord → Finset Adjacency
  | [] => {edge left .finish}
  | first :: rest => insert (edge left (incoming first)) (adjFrom (outgoing first) rest)

def adjacencies (word : LabelledWord) : Finset Adjacency := adjFrom .start word

def copySet (word : LabelledWord) : Finset Copy := (word.map Occurrence.copy).toFinset

def simple (word : LabelledWord) : Prop := (word.map Occurrence.copy).Nodup

def eraseLabels (word : LabelledWord) : Word :=
  word.map (fun occurrence => (occurrence.copy.1, occurrence.forward))

def countOf (word : Word) (family : Nat) : Nat :=
  (word.filter (fun occurrence => occurrence.1 == family)).length

def families (profile : List Word) : Finset Nat :=
  (profile.flatMap (fun w => w.map Prod.fst)).toFinset

def lower (profile : List Word) (family : Nat) : Nat :=
  match profile with
  | [] => 0
  | first :: rest => rest.foldl (fun previous w => min previous (countOf w family))
      (countOf first family)

def upper (profile : List Word) (family : Nat) : Nat :=
  profile.foldl (fun previous w => max previous (countOf w family)) 0

def selectedCopies (fs : Finset Nat) (inventory : Nat → Nat) : Finset Copy :=
  fs.biUnion (fun g => (Finset.range (inventory g)).image (fun index => (g, index + 1)))

def inRange (profile : List Word) (word : Word) : Prop :=
  ∀ g, lower profile g ≤ countOf word g ∧ countOf word g ≤ upper profile g

def hasCopies (copies : Finset Copy) (word : LabelledWord) : Prop :=
  simple word ∧ copySet word = copies

def allAssignments (upperCopies : Nat → Nat) : Word → List LabelledWord
  | [] => [[]]
  | occurrence :: rest =>
      (List.range (upperCopies occurrence.1)).flatMap fun index =>
        (allAssignments upperCopies rest).map fun suffix =>
          ⟨(occurrence.1, index + 1), occurrence.2⟩ :: suffix

def assignments (upperCopies : Nat → Nat) (word : Word) : List LabelledWord :=
  (allAssignments upperCopies word).filter fun w => (w.map Occurrence.copy).Nodup

def symmetricDifference (a b : Finset Adjacency) : Nat :=
  (a \ b).card + (b \ a).card

def labelledDistance (left right : LabelledWord) : Nat :=
  symmetricDifference (adjacencies left) (adjacencies right)

def pairUpper (left right : Word) (g : Nat) : Nat := max (countOf left g) (countOf right g)

def doubledDistance (left right : Word) : Nat :=
  (assignments (pairUpper left right) left).foldl
    (fun best labelledLeft =>
      (assignments (pairUpper left right) right).foldl
        (fun bound labelledRight => min bound (labelledDistance labelledLeft labelledRight)) best)
    (left.length + right.length + 2)

def totalCost (profile : List Word) (word : Word) : Nat :=
  (profile.map (doubledDistance word)).sum

def votes (inputs : List LabelledWord) (e : Adjacency) : Nat :=
  (inputs.filter (fun word => e ∈ adjacencies word)).length

def weight (inputs : List LabelledWord) (word : LabelledWord) : Nat :=
  ∑ e ∈ adjacencies word, votes inputs e

def allowedEndpoints (copies : Finset Copy) : Finset Endpoint :=
  {Endpoint.start, Endpoint.finish} ∪
    copies.biUnion (fun copy => {Endpoint.terminal copy false, Endpoint.terminal copy true})

def unanimous (inputs : List LabelledWord) (copies : Finset Copy) : Finset Adjacency :=
  ((inputs.flatMap (fun w => (adjacencies w).toList)).toFinset).filter fun e =>
    e ⊆ allowedEndpoints copies ∧ votes inputs e = inputs.length

def available (inputs : List LabelledWord) (copies : Finset Copy) : Prop :=
  ∀ copy ∈ copies, ∃ w ∈ inputs, copy ∈ copySet w

def deficit (inputs : List LabelledWord) (copies : Finset Copy) : Nat :=
  copies.card + 1 - (unanimous inputs copies).card

def labelledTotal (inputs : List LabelledWord) (word : LabelledWord) : Nat :=
  (inputs.map (labelledDistance word)).sum

def inventorySpread (profile : List Word) : Nat :=
  ∑ g ∈ families profile, (upper profile g - lower profile g)

def inventoryCount (profile : List Word) : Nat :=
  ∏ g ∈ families profile, (upper profile g - lower profile g + 1)

def geneEdges (copies : Finset Copy) : Finset Adjacency :=
  copies.image fun c => edge (.terminal c false) (.terminal c true)

def neighbors (edges : Finset Adjacency) (x : Endpoint) : Finset Endpoint :=
  ((edges.filter (fun e => x ∈ e)).biUnion id).erase x

def walk (edges : Finset Adjacency) : Nat → Option Endpoint → Endpoint → List Endpoint
  | 0, _, x => [x]
  | fuel + 1, previous, x =>
      let next := (neighbors edges x).toList.find? (fun v => some v != previous)
      x :: (next.map (walk edges fuel (some x))).getD []

def blocks (inputs : List LabelledWord) (copies : Finset Copy) : List (List Endpoint) :=
  let endpoints := (allowedEndpoints copies).toList
  let edges := geneEdges copies ∪ unanimous inputs copies
  let starts := endpoints.filter (fun x => (neighbors edges x).card ≤ 1)
  starts.filterMap fun root => do
    let path := walk edges endpoints.length none root
    let destination ← path.getLast?
    if endpoints.idxOf root ≤ endpoints.idxOf destination then some path else none

abbrev Completion := Nat × List Endpoint

def prefer (best candidate : Option Completion) : Option Completion :=
  match best, candidate with
  | none, _ => candidate
  | some old, some new => if old.1 < new.1 then candidate else best
  | _, none => best

def finishJoin (inputs : List LabelledWord) (terminal : List Endpoint)
    (current : Endpoint) : Option Completion :=
  terminal.head?.map fun first => (votes inputs (edge current first), terminal)

/-- The join recurrence uses the remaining list as a subset state. The Python
implementation memoizes these states. -/
def join (inputs : List LabelledWord) (terminal : List Endpoint) :
    Nat → List (List Endpoint) → Endpoint → Option Completion
  | 0, [], current => finishJoin inputs terminal current
  | 0, _ :: _, _ => none
  | _ + 1, [], current => finishJoin inputs terminal current
  | fuel + 1, remaining, current =>
      (List.range remaining.length).foldl (fun best index =>
        match remaining[index]? with
        | none => best
        | some block =>
          [block, block.reverse].foldl (fun best oriented =>
            let candidate := do
              let first ← oriented.head?
              let last ← oriented.getLast?
              let tail ← join inputs terminal fuel (remaining.eraseIdx index) last
              return (votes inputs (edge current first) + tail.1, oriented ++ tail.2)
            prefer best candidate) best) none

def readCopies : List Endpoint → LabelledWord
  | .terminal c _ :: .terminal _ forward :: rest => ⟨c, forward⟩ :: readCopies rest
  | _ => []

def bestCompletion (inputs : List LabelledWord) (copies : Finset Copy) :
    Option LabelledWord := do
  let pieces := blocks inputs copies
  let first ← pieces.find? (fun b => b.contains .start)
  let initial := if first.head? == some Endpoint.start then first else first.reverse
  if initial.contains .finish then
    some (readCopies (initial.drop 1))
  else
    let last ← pieces.find? (fun b => b.contains .finish)
    let terminal := if last.getLast? == some Endpoint.finish then last else last.reverse
    let interior := pieces.filter (fun b => !(b.contains .start || b.contains .finish))
    let current ← initial.getLast?
    let suffix ← join inputs terminal interior.length interior current
    some (readCopies ((initial ++ suffix.2).drop 1))

def labelledDecision (inputs : List LabelledWord) (copies : Finset Copy)
    (budget : Nat) : Option LabelledWord := do
  if deficit inputs copies > budget then none else
    let result ← bestCompletion inputs copies
    if labelledTotal inputs result ≤ budget then some result else none

def assignmentProfiles (u : Nat → Nat) : List Word → List (List LabelledWord)
  | [] => [[]]
  | first :: rest =>
      (assignments u first).flatMap fun word =>
        (assignmentProfiles u rest).map (List.cons word)

def inventoryVectors (profile : List Word) : List (Nat → Nat) :=
  ((families profile).toList).foldl
    (fun candidates g =>
      candidates.flatMap fun counts =>
        (List.range (upper profile g - lower profile g + 1)).map fun offset =>
          fun h => if h = g then lower profile g + offset else counts h)
    [fun _ => 0]

def medianDecision (profile : List Word) (budget : Nat) : Option Word :=
  if inventorySpread profile > budget then none else
    let labelledProfiles := assignmentProfiles (upper profile) profile
    let decisions := (inventoryVectors profile).flatMap fun inventory =>
      labelledProfiles.filterMap fun inputs =>
        (labelledDecision inputs (selectedCopies (families profile) inventory) budget).map eraseLabels
    decisions.head?

def prescribedDecision (profile : List Word) (inventory : Nat → Nat)
    (budget : Nat) : Option Word :=
  let copies := selectedCopies (families profile) inventory
  let decisions := (assignmentProfiles (upper profile) profile).filterMap fun inputs =>
    (labelledDecision inputs copies budget).map eraseLabels
  decisions.head?

def repeatedOccurrences (profile : List Word) : Nat :=
  ((families profile).filter (fun g => 2 ≤ upper profile g)).sum fun g =>
    (profile.map (fun word => countOf word g)).sum

end

end VariableBreakpoint
