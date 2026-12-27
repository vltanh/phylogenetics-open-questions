module

public import TreeDomination.RationalTables

@[expose] public section

namespace TreeDomination

def countAssignments (degrees : List ℕ) : List (List (ℕ × ℕ)) :=
  degrees.foldr (fun d tails => (List.range (d + 1)).flatMap fun k =>
    tails.map fun tail => (d,k) :: tail) [[]]

def countWeight (s : Bool) (counts : ℕ × ℕ) : ℕ :=
  let (d,k) := counts
  let n := if s then k else d - k
  d.choose k * (3 * 3 ^ n + 3 ^ (d - n))

def countLikelihood (s : Bool) (counts : List (ℕ × ℕ)) : ℚ :=
  ((counts.map (countWeight s)).prod : ℚ) / 4 ^ ((counts.map fun c => c.1 + 1).sum)

def countMean (counts : List (ℕ × ℕ)) : ℚ :=
  let plus := countLikelihood true counts
  let minus := countLikelihood false counts
  (plus - minus) / (plus + minus)

def countRows {n : ℕ} (degrees : List ℕ) (means : Fin n → ℚ) (s : Bool) (i : Fin n) : ℚ :=
  ((countAssignments degrees).filterMap fun counts =>
    if countMean counts = means i then some (countLikelihood s counts) else none).sum

def pCountRows := countRows [2, 2] pMeans
def qCountRows := countRows [1, 3] qMeans
def uCountRows := countRows [3, 1, 1, 1, 1, 1] uMeans
def vCountRows := countRows [2, 2, 2, 2] vMeans

theorem count_rows_agree :
    (∀ s a, pCountRows s a = pRows s a) ∧
    (∀ s a, qCountRows s a = qRows s a) ∧
    (∀ s a, uCountRows s a = uRows s a) ∧
    (∀ s a, vCountRows s a = vRows s a) := by
  decide +kernel

end TreeDomination
