module

public import LevelTwoMarkers.MarkerDefs

@[expose] public section

namespace LevelTwoMarkers

variable {L : Type}

/-- A merge records precisely the head comparisons it requests. -/
def mergeLog (cmp : L → L → Bool) : List L → List L → List (L × L)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x, y) ::
      (if cmp x y then mergeLog cmp xs (y :: ys) else mergeLog cmp (x :: xs) ys)

def tracedSort (cmp : L → L → Bool) : ℕ → List L → List L × List (L × L)
  | 0, xs => (xs, [])
  | d+1, xs =>
    let i := xs.length / 2
    let a := tracedSort cmp d (xs.take i)
    let b := tracedSort cmp d (xs.drop i)
    (List.merge a.1 b.1 cmp, a.2 ++ b.2 ++ mergeLog cmp a.1 b.1)

def assemble (kind : Shape) (xs : List L) (locate : L → ℕ × Bool)
    (cmp : Side → L → L → Bool) (i : Side) : List L × List (L × L) :=
  tracedSort (cmp i) (xs.length.log2 + 1) (bucket kind xs locate i)

end LevelTwoMarkers
