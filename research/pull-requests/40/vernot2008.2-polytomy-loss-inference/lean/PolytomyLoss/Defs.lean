import Mathlib

/-!
# Combined losses at one species polytomy

Pure definitions shared by the proof library and the independent Challenge.
`History` is the finite loss-assignment recurrence, with one unit per nonempty
combined loss on an incoming edge. `SourceHistory` is its literal PCC form,
including the union/difference child states at required duplications.
-/

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α]

/-- A nonempty group of losses on one incoming edge costs one. -/
def edgeCharge (incoming kept : Finset α) : ℕ := if kept = incoming then 0 else 1

/-- The only possible surcharge above a subtree's empty-input optimum. -/
def surcharge (free incoming : Finset α) : ℕ := if incoming ⊆ free then 0 else 1

structure Summary (α : Type u) where
  base : ℕ
  free : Finset α

def Summary.value (s : Summary α) (incoming : Finset α) : ℕ :=
  s.base + surcharge s.free incoming

/-- A child already charged for a mandatory loss absorbs every extra species. -/
def chargedFree [Fintype α] (s : Summary α) (required : Finset α) : Finset α :=
  if required ⊆ s.free then s.free else Finset.univ

def splitSummary (left right : Summary α) : Summary α :=
  ⟨left.base + right.base, left.free ∪ right.free⟩

def dupSummary [Fintype α] (needLeft needRight : Finset α)
    (left right : Summary α) : Summary α :=
  ⟨left.value needLeft + right.value needRight,
    chargedFree left needLeft ∩ chargedFree right needRight⟩

/-- A PCC loss program. Required sets record species present in the sibling
subtree but absent in this child. The general datatype also permits arbitrary
required sets; the compression theorem needs no realizability promise. -/
inductive Program (α : Type u) where
  | terminal : Program α
  | split (left right : Program α) : Program α
  | duplicate (needLeft needRight : Finset α) (left right : Program α) : Program α

/-- Complete assignment semantics; choices record every placement and route. -/
inductive History : Program α → Finset α → ℕ → Prop where
  | terminal (incoming : Finset α) :
      History .terminal incoming (edgeCharge incoming ∅)
  | split {left right : Program α} {incoming kept toLeft : Finset α} {cl cr : ℕ}
      (hk : kept ⊆ incoming) (hl : toLeft ⊆ kept)
      (leftHistory : History left toLeft cl)
      (rightHistory : History right (kept \ toLeft) cr) :
      History (.split left right) incoming (edgeCharge incoming kept + cl + cr)
  | duplicate {dl dr : Finset α} {left right : Program α}
      {incoming kept : Finset α} {cl cr : ℕ}
      (hk : kept ⊆ incoming)
      (leftHistory : History left (kept ∪ dl) cl)
      (rightHistory : History right (kept ∪ dr) cr) :
      History (.duplicate dl dr left right) incoming
        (edgeCharge incoming kept + cl + cr)

def Program.summary [Fintype α] : Program α → Summary α
  | .terminal => ⟨0, ∅⟩
  | .split left right => splitSummary left.summary right.summary
  | .duplicate dl dr left right => dupSummary dl dr left.summary right.summary

/-- A literal binary polytomy connected component. A leaf denotes an exit into
one child of the species polytomy; repeated exit labels are allowed. -/
inductive Component (α : Type u) where
  | leaf (speciesChild : α) : Component α
  | node (left right : Component α) : Component α

def Component.support : Component α → Finset α
  | .leaf a => {a}
  | .node left right => left.support ∪ right.support

/-- Required duplications are exactly the nodes whose daughter supports overlap. -/
def Component.asProgram : Component α → Program α
  | .leaf _ => .terminal
  | .node left right =>
      if Disjoint left.support right.support then
        .split left.asProgram right.asProgram
      else
        .duplicate ((left.support ∪ right.support) \ left.support)
          ((left.support ∪ right.support) \ right.support)
          left.asProgram right.asProgram

/-- The original PCC recurrence before the child-state simplification.
Public correctness statements require the incoming loss set to be disjoint
from the component support. That invariant is preserved in recursive calls. -/
inductive SourceHistory : Component α → Finset α → ℕ → Prop where
  | leaf (a : α) (incoming : Finset α) :
      SourceHistory (.leaf a) incoming (edgeCharge incoming ∅)
  | split {left right : Component α} {incoming kept toLeft : Finset α} {cl cr : ℕ}
      (hn : Disjoint left.support right.support)
      (hk : kept ⊆ incoming) (hl : toLeft ⊆ kept)
      (leftHistory : SourceHistory left toLeft cl)
      (rightHistory : SourceHistory right (kept \ toLeft) cr) :
      SourceHistory (.node left right) incoming (edgeCharge incoming kept + cl + cr)
  | duplicate {left right : Component α} {incoming kept : Finset α} {cl cr : ℕ}
      (hn : ¬Disjoint left.support right.support)
      (hk : kept ⊆ incoming)
      (leftHistory : SourceHistory left
        ((kept ∪ (left.support ∪ right.support)) \ left.support) cl)
      (rightHistory : SourceHistory right
        ((kept ∪ (left.support ∪ right.support)) \ right.support) cr) :
      SourceHistory (.node left right) incoming (edgeCharge incoming kept + cl + cr)

end PolytomyLoss
