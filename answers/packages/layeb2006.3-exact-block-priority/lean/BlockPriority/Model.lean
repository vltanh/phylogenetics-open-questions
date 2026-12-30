import Mathlib

namespace BlockPriority

abbrev Cell := ℕ × ℕ
abbrev PairPath := List (Bool × Bool)
abbrev Library := Cell → ℚ
abbrev RowPair (k : ℕ) := Fin k × Fin k
abbrev BlockPath (k : ℕ) := List (Finset (Fin k))

def increments (step : Bool × Bool) : Cell :=
  (if step.1 then 1 else 0, if step.2 then 1 else 0)

def advance (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)

def endpoint (path : PairPath) : Cell :=
  path.foldl (fun p step => advance p (increments step)) (0, 0)

def pairValid (lengths : Cell) (path : PairPath) : Prop :=
  endpoint path = lengths ∧ ∀ step ∈ path, step.1 = true ∨ step.2 = true

def matchedFrom : Cell → PairPath → List Cell
  | _, [] => []
  | p, step :: tail =>
    let next := advance p (increments step)
    if step.1 && step.2 then next :: matchedFrom next tail
    else matchedFrom next tail

def matched (path : PairPath) : List Cell := matchedFrom (0, 0) path

def pairReward (v : Library) (path : PairPath) : ℚ :=
  ((matched path).map v).sum

def pairResidual (v : Library) (cutoff : ℚ) (path : PairPath) : ℚ :=
  pairReward v path - cutoff * path.length

def precedes (p q : Cell) : Prop := p.1 < q.1 ∧ p.2 < q.2

def supportChain (lengths : Cell) (v : Library) (chain : List Cell) : Prop :=
  chain.Pairwise precedes ∧
    ∀ p ∈ chain, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ lengths.1 ∧ p.2 ≤ lengths.2 ∧ 0 < v p

def offset (p : Cell) : ℚ := (p.1 : ℚ) - p.2

def variation : ℚ → ℚ → List Cell → ℚ
  | d, ending, [] => |ending - d|
  | d, ending, c :: tail => |offset c - d| + variation (offset c) ending tail

def leastWidth (lengths : Cell) (chain : List Cell) : ℚ :=
  ((lengths.1 : ℚ) + lengths.2 + variation 0 (offset lengths) chain) / 2

def chainResidual (lengths : Cell) (v : Library) (cutoff : ℚ) (chain : List Cell) : ℚ :=
  (chain.map v).sum - cutoff * leastWidth lengths chain

def project {k : ℕ} (p : RowPair k) (path : BlockPath k) : PairPath :=
  path.filterMap fun mask =>
    if p.1 ∈ mask ∨ p.2 ∈ mask then
      some (decide (p.1 ∈ mask), decide (p.2 ∈ mask))
    else none

def rowCount {k : ℕ} (i : Fin k) (path : BlockPath k) : ℕ :=
  (path.filter fun mask => decide (i ∈ mask)).length

def blockValid {k : ℕ} (n : Fin k → ℕ) (path : BlockPath k) : Prop :=
  (∀ mask ∈ path, mask.Nonempty) ∧ ∀ i, rowCount i path = n i

def rowPairs (k : ℕ) : Finset (RowPair k) :=
  Finset.univ.filter fun p => p.1 < p.2

structure Block (k : ℕ) where
  lengths : Fin k → ℕ
  weight : RowPair k → ℚ
  reward : RowPair k → Library
  weight_nonneg : ∀ p ∈ rowPairs k, 0 ≤ weight p
  reward_range : ∀ p ∈ rowPairs k, ∀ c, 0 ≤ reward p c ∧ reward p c ≤ 1

inductive LengthConvention | projected | common

def numerator {k : ℕ} (b : Block k) (path : BlockPath k) : ℚ :=
  ∑ p ∈ rowPairs k, b.weight p * pairReward (b.reward p) (project p path)

def denominator {k : ℕ} (b : Block k) (mode : LengthConvention) (path : BlockPath k) : ℚ :=
  match mode with
  | .projected => ∑ p ∈ rowPairs k, b.weight p * (project p path).length
  | .common => (∑ p ∈ rowPairs k, b.weight p) * path.length

def minimumLength {k : ℕ} (b : Block k) (mode : LengthConvention) : ℚ :=
  match mode with
  | .projected => ∑ p ∈ rowPairs k, b.weight p * max (b.lengths p.1) (b.lengths p.2)
  | .common => (∑ p ∈ rowPairs k, b.weight p) *
    ((Finset.univ : Finset (Fin k)).sup b.lengths : ℕ)

def blockResidual {k : ℕ} (b : Block k) (mode : LengthConvention) (cutoff : ℚ)
    (path : BlockPath k) : ℚ :=
  numerator b path - cutoff * denominator b mode path

def PairOptima {k : ℕ} (b : Block k) (cutoff : ℚ) (opt : RowPair k → ℚ) : Prop :=
  ∀ p ∈ rowPairs k,
    IsGreatest {r | ∃ path, pairValid (b.lengths p.1, b.lengths p.2) path ∧
      r = pairResidual (b.reward p) cutoff path} (opt p)

def weightedOptima {k : ℕ} (b : Block k) (opt : RowPair k → ℚ) : ℚ :=
  ∑ p ∈ rowPairs k, b.weight p * opt p

def upper {k : ℕ} (b : Block k) (mode : LengthConvention) (cutoff : ℚ)
    (opt optZero : RowPair k → ℚ) : ℚ :=
  match mode with
  | .projected => weightedOptima b opt
  | .common => min (weightedOptima b opt) (weightedOptima b optZero -
    cutoff * minimumLength b .common)

def score {k : ℕ} (b : Block k) (mode : LengthConvention) (outsideP outsideQ : ℚ)
    (path : BlockPath k) : ℚ :=
  (outsideP + numerator b path) / (outsideQ + denominator b mode path)

end BlockPriority
