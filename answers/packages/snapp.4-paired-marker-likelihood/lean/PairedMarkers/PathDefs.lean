module

public import PairedMarkers.MarkerDefs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

variable {d : ℕ}

def partialStep (R : BlockRates d) (i : Fin d) (t : ℝ) :
    Option Bool → Option Bool → ℝ
  | none, none => 1
  | some x, some y => transition R i t x y
  | _, _ => 0

def segmentStep (R : BlockRates d) (t : ℝ) (a b : Segment d) : ℝ :=
  ∏ i, partialStep R i t (a.val i) (b.val i)

def frontier (R : BlockRates d) (x : List (Segment d)) : ℝ :=
  (x.map (segmentWeight R)).prod

def siteCopies (x : List (Segment d)) (i : Fin d) : ℕ :=
  (x.filter (fun a => (a.val i).isSome)).length

def allelePrior (R : BlockRates d) (i : Fin d) : Option Bool → ℝ
  | none => 1
  | some x => stationary R i x

def rootPrior (R : BlockRates d) (y : List (Segment d)) : ℝ :=
  (y.map (fun a => ∏ i, allelePrior R i (a.val i))).prod

/-- A compatible marking of a fixed sequence of ancestral events, indexed by
the observed and current frontiers and by forward and backward weights. -/
inductive Marking (R : BlockRates d) :
    List (Segment d) → List (Segment d) → ℝ → ℝ → Prop
  | start (x) : Marking R x x 1 1
  | reorder {x y z f g} (h : Marking R x y f g) (perm : List.Perm y z) :
      Marking R x z f g
  | edge {x y a f g} (h : Marking R x (a :: y) f g)
      (P : BlockRates d) (hp : P.weight = R.weight) (t : ℝ) (ht : 0 ≤ t)
      (b : Segment d) (same : ∀ i, (a.val i).isSome = (b.val i).isSome) :
      Marking R x (b :: y) (f * segmentStep P t b a) (g * segmentStep P t a b)
  | separate {x y a f g} (h : Marking R x (a :: y) f g)
      (i) (b c) (hc : Cuts a i b c) : Marking R x (b :: c :: y) f g
  | coalesce {x y a b f g} (h : Marking R x (a :: b :: y) f g)
      (c) (hc : combineSegments a b = some c) :
      Marking R x (c :: y) f (g * survival R a b)

end PairedMarkers
