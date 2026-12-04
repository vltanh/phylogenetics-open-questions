import Mathlib

namespace StrictITT

abbrev Word := List ℤ

def flip (word : Word) : Word := word.reverse.map Neg.neg

def rotation (word : Word) (i : ℕ) : Word := word.drop i ++ word.take i

def sameOrder (circular : Bool) (left right : Word) : Prop :=
  left = right ∨
    (circular = true ∧ ∃ i, right = rotation left i ∨ right = rotation (flip left) i)

structure Costs where
  reversal : ℚ
  transposition : ℚ
  inverted : ℚ

inductive MoveKind
  | reversal
  | transposition
  | inverted

def moveCost (w : Costs) : MoveKind → ℚ
  | .reversal => w.reversal
  | .transposition => w.transposition
  | .inverted => w.inverted

/-- The part crossed by a transposition is nonempty. On a circle the
complementary arc also remains nonempty. -/
def crosses (circular : Bool) (before middle after : Word) : Prop :=
  middle ≠ [] ∧ (circular = true → before ++ after ≠ [])

inductive BasicMove (circular : Bool) : MoveKind → Word → Word → Prop
  | reverse (before moved after : Word) (h : 2 ≤ moved.length) :
      BasicMove circular .reversal (before ++ moved ++ after) (before ++ flip moved ++ after)
  | transposeForward (before moved middle after : Word) (h : 2 ≤ moved.length)
      (hc : crosses circular before middle after) :
      BasicMove circular .transposition (before ++ moved ++ middle ++ after)
        (before ++ middle ++ moved ++ after)
  | transposeBackward (before moved middle after : Word) (h : 2 ≤ moved.length)
      (hc : crosses circular before middle after) :
      BasicMove circular .transposition (before ++ middle ++ moved ++ after)
        (before ++ moved ++ middle ++ after)
  | invertForward (before moved middle after : Word) (h : 2 ≤ moved.length)
      (hc : crosses circular before middle after) :
      BasicMove circular .inverted (before ++ moved ++ middle ++ after)
        (before ++ middle ++ flip moved ++ after)
  | invertBackward (before moved middle after : Word) (h : 2 ≤ moved.length)
      (hc : crosses circular before middle after) :
      BasicMove circular .inverted (before ++ middle ++ moved ++ after)
        (before ++ flip moved ++ middle ++ after)

def Move (circular : Bool) (kind : MoveKind) (source target : Word) : Prop :=
  ∃ source' target', sameOrder circular source source' ∧
    BasicMove circular kind source' target' ∧ sameOrder circular target' target

inductive Path (circular : Bool) (w : Costs) : Word → Word → ℕ → ℚ → Prop
  | empty {source target : Word} (h : sameOrder circular source target) :
      Path circular w source target 0 0
  | step {source next target : Word} {kind : MoveKind} {count : ℕ} {cost : ℚ}
      (hMove : Move circular kind source next) (hTail : Path circular w next target count cost) :
      Path circular w source target (count + 1) (moveCost w kind + cost)

structure Layout where
  strips : List Word
  targetOrder : Word

def expand (strips : List Word) (order : Word) : Word :=
  order.flatMap fun index =>
    let strip := strips[index.natAbs - 1]?.getD []
    if 0 < index then strip else flip strip

def source (layout : Layout) : Word := layout.strips.flatten

def target (layout : Layout) : Word := expand layout.strips layout.targetOrder

def Layout.Valid (layout : Layout) : Prop :=
  layout.strips ≠ [] ∧
  (∀ strip ∈ layout.strips, strip ≠ []) ∧
  (source layout).all (· != 0) = true ∧
  ((source layout).map Int.natAbs).Nodup ∧
  List.Perm (layout.targetOrder.map Int.natAbs)
    ((List.range layout.strips.length).map (· + 1))

def lengths (layout : Layout) (allocation : List ℕ) : List ℕ :=
  List.zipWith (fun n c => min n (2 * (c + 1))) (layout.strips.map List.length) allocation

def freshStrips : ℕ → List ℕ → List Word
  | _, [] => []
  | first, n :: ns =>
      ((List.range n).map fun i => Int.ofNat (first + i)) :: freshStrips (first + n) ns

def reduce (layout : Layout) (allocation : List ℕ) : Layout :=
  ⟨freshStrips 1 (lengths layout allocation), layout.targetOrder⟩

end StrictITT
