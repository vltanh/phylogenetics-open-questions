import Mathlib

/-!
Canonical theorem-free definitions. Source-reviewed draft, not compiled.
The concrete full-tree -> quartet-core projection is a text lemma in the paper;
it is not hidden inside an axiom or asserted as a Lean theorem.
-/
namespace LabeledRF

/-- Number of maximal nonempty runs of the chosen color, counted at their ends. -/
def runs (color : Bool) : List Bool → Nat
  | [] => 0
  | [x] => if x = color then 1 else 0
  | x :: y :: tail => runs color (y :: tail) +
      if x = color ∧ y ≠ color then 1 else 0

/-- A four-terminal central core. A star has one vertex; a resolved quartet
has at least two. The three resolved shapes encode the three quartet splits. -/
structure Core where
  shape : Option (Fin 3)
  word : List Bool
  nonempty : word ≠ []
  star_iff : shape = none ↔ word.length = 1

def Core.star (color : Bool) : Core :=
  ⟨none, [color], by simp, by simp⟩

def Core.resolved (shape : Fin 3) (word : List Bool)
    (h : 2 ≤ word.length) : Core :=
  ⟨some shape, word, by intro hz; simp [hz] at h,
    by simp only [Option.some_ne_none, false_iff]; omega⟩

inductive Move where
  | contract | expand | flip
  deriving DecidableEq, Repr

def tally (wanted : Move) : List Move → Nat
  | [] => 0
  | move :: tail => (if move = wanted then 1 else 0) + tally wanted tail

/-- Literal local moves on the subdivided central quartet core. Off-core
operations have an unchanged projection. The shape can change only at a star.
In particular, there is no constructor that directly swaps resolved shapes. -/
inductive Step : Move → Core → Core → Prop where
  | contract {a b : Core} («prefix» suffix : List Bool) (x : Bool)
      (ha : a.word = «prefix» ++ x :: x :: suffix)
      (hb : b.word = «prefix» ++ x :: suffix)
      (shape : a.shape = b.shape ∨ b.shape = none) : Step .contract a b
  | expand {a b : Core} («prefix» suffix : List Bool) (x : Bool)
      (ha : a.word = «prefix» ++ x :: suffix)
      (hb : b.word = «prefix» ++ x :: x :: suffix)
      (shape : a.shape = b.shape ∨ a.shape = none) : Step .expand a b
  | flip {a b : Core} («prefix» suffix : List Bool) (x y : Bool)
      (ha : a.word = «prefix» ++ x :: suffix)
      (hb : b.word = «prefix» ++ y :: suffix)
      (shape : a.shape = b.shape) : Step .flip a b
  | outside (move : Move) (a : Core) : Step move a a

inductive Trace : Core → Core → List Move → Prop where
  | nil (a : Core) : Trace a a []
  | cons {move : Move} {a b c : Core} {moves : List Move}
      (step : Step move a b) (tail : Trace b c moves) :
      Trace a c (move :: moves)

def barrierCost (a b : Core) : Nat :=
  min (runs false a.word + runs false b.word)
      (runs true a.word + runs true b.word)

def caterpillarCost (a b : List Bool) : Nat :=
  (a.length - 1) + (b.length - 1) +
    min (runs false a + runs false b) (runs true a + runs true b)

def alternating : Nat → Bool → List Bool
  | 0, _ => []
  | n + 1, color => color :: alternating n (!color)

/-- An actual sequence of word contractions and recolorings, with separate
operation counts. Prefixes permit the same primitive move inside a context. -/
inductive WordTrace : List Bool → List Bool → Nat → Nat → Prop where
  | refl (word : List Bool) : WordTrace word word 0 0
  | contract («prefix» suffix : List Bool) (x : Bool)
      {target : List Bool} {contractions flips : Nat}
      (tail : WordTrace («prefix» ++ x :: suffix) target contractions flips) :
      WordTrace («prefix» ++ x :: x :: suffix) target (contractions + 1) flips
  | flip («prefix» suffix : List Bool) (x y : Bool)
      {target : List Bool} {contractions flips : Nat} (different : x ≠ y)
      (tail : WordTrace («prefix» ++ y :: suffix) target contractions flips) :
      WordTrace («prefix» ++ x :: suffix) target contractions (flips + 1)

/-- An explicit finite split edit record. Contract/expand erase/insert exactly
one split; flips leave every split unchanged. This is the combinatorial
accounting layer, separate from the full-tree projection text lemma. -/
inductive SplitStep {α : Type*} [DecidableEq α] :
    Move → Finset α → Finset α → Prop where
  | contract (s : Finset α) (x : α) (hx : x ∈ s) :
      SplitStep .contract s (s.erase x)
  | expand (s : Finset α) (x : α) (hx : x ∉ s) :
      SplitStep .expand s (insert x s)
  | flip (s : Finset α) : SplitStep .flip s s

inductive SplitTrace {α : Type*} [DecidableEq α] :
    Finset α → Finset α → List Move → Prop where
  | nil (s : Finset α) : SplitTrace s s []
  | cons {move : Move} {a b c : Finset α} {moves : List Move}
      (step : SplitStep move a b) (tail : SplitTrace b c moves) :
      SplitTrace a c (move :: moves)

/-- Internal-color accounting for LRF, where a newly inserted vertex may
have either color and a deletion keeps the other endpoint's color. -/
inductive ColorStep : Move → Nat → Nat → Prop where
  | contract {a b : Nat} (h : b ≤ a) : ColorStep .contract a b
  | expand {a b : Nat} (h : b ≤ a + 1) : ColorStep .expand a b
  | flip {a b : Nat} (h : b ≤ a + 1) : ColorStep .flip a b

inductive ColorTrace : Nat → Nat → List Move → Prop where
  | nil (a : Nat) : ColorTrace a a []
  | cons {move : Move} {a b c : Nat} {moves : List Move}
      (step : ColorStep move a b) (tail : ColorTrace b c moves) :
      ColorTrace a c (move :: moves)

end LabeledRF
