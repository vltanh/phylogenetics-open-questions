module

public import LevelTwoMarkers.RouteDefs

@[expose] public section

namespace LevelTwoMarkers

variable {L K : Type}

/-- A marker provides a seed or a surviving candidate. -/
def contests (test : L → L → K ⊕ L) (a : L) : List L → (K ⊕ L) × ℕ
  | [] => (.inr a, 0)
  | b :: xs => match test a b with
    | .inl k => (.inl k, 1)
    | .inr c => let z := contests test c xs
                (z.1, z.2 + 1)

def seek (scan : L → L → Option K) (a : L) : List L → Option K × ℕ
  | [] => (none, 0)
  | b :: xs => match scan a b with
    | some k => (some k, 1)
    | none => let z := seek scan a xs
              (z.1, z.2 + 1)

def discover (test : L → L → K ⊕ L) (scan : L → L → Option K) (a : L) (xs : List L) :
    Option K × ℕ :=
  let y := contests test a xs
  match y.1 with
  | .inl k => (some k, y.2)
  | .inr c => let z := seek scan c (a :: xs)
              (z.1, y.2 + z.2)

inductive Shape where
  | a | b | c | d
  deriving DecidableEq

abbrev Side := Fin 6

/-- Arc orbit in the full-sink marker, and membership in the reference arm for shape c.
For shape d use the orientation witness in the full-sink marker itself. -/
def sideView (kind : Shape) (i : Side) : ℕ × Bool :=
  if kind = .c then
    (if i.val < 2 then 0 else 1 + i.val % 2, decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3))
  else (i.val, false)

abbrev Words (L : Type) := Side → List L

def bucket (kind : Shape) (labels : List L) (locate : L → ℕ × Bool) (i : Side) : List L :=
  labels.filter (fun x => decide (locate x = sideView kind i))

def comparisonPair [DecidableEq L] (x y : L) : L → Bool :=
  fun z => decide (z = x ∨ z = y)

def DistinctSides (xs : List L) (R : Words L) : Prop :=
  xs.Nodup ∧ (∀ i, (R i).Nodup) ∧
  (∀ i x, x ∈ R i → x ∈ xs) ∧ (∀ x ∈ xs, ∃! i, x ∈ R i)

def Reads [DecidableEq L] (kind : Shape) (R : Words L)
    (locate : L → ℕ × Bool) (cmp : Side → L → L → Bool) : Prop :=
  (∀ i x, x ∈ R i → locate x = sideView kind i) ∧
  ∀ i x y, x ∈ R i → y ∈ R i → x ≠ y →
    (cmp i x y = true ↔ projectSide (comparisonPair x y) (R i) = [x,y])

end LevelTwoMarkers
