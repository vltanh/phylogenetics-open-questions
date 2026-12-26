module
public import Mathlib

open scoped BigOperators

@[expose] public noncomputable section

namespace AlignmentScores

attribute [local instance] Classical.propDecidable

/-- A row placement preserves residue identities and their order. -/
structure Placement (n d : ℕ) where
  width : ℕ
  place : Fin n → Fin d → Fin width
  ordered : ∀ i, StrictMono (place i)
  nonempty_columns : ∀ w, ∃ i j, place i j = w

def PairIndex (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def recovered {n d : ℕ} (a : Placement n d) (j : Fin d) : ℕ :=
  ((PairIndex n).filter fun ij => a.place ij.1 j = a.place ij.2 j).card

def candidatePairs {n d : ℕ} (a : Placement n d) : ℕ :=
  ∑ ij ∈ PairIndex n, ∑ j : Fin d,
    (Finset.univ.filter fun k : Fin d => a.place ij.1 j = a.place ij.2 k).card

def colScore {n d : ℕ} (a : Placement n d) : ℝ :=
  ((Finset.univ.filter fun j : Fin d =>
    ∀ i k, a.place i j = a.place k j).card : ℝ) / (d : ℝ)

def pairRecall {n d : ℕ} (a : Placement n d) : ℝ :=
  (∑ j : Fin d, (recovered a j : ℝ)) / ((d * (PairIndex n).card : ℕ) : ℝ)

def pairPrecision {n d : ℕ} (a : Placement n d) : ℝ :=
  (∑ j : Fin d, (recovered a j : ℝ)) / (candidatePairs a : ℝ)

abbrev Column (n r : ℕ) := Fin n → Option (Fin r)

def placedColumns {n d r : ℕ} (data : Fin n → Fin d → Fin r)
    (a : Placement n d) : List (Column n r) :=
  (List.finRange a.width).map fun w i =>
    ((List.finRange d).find? fun j => a.place i j == w).map (data i)

def gaplessColumns {n d r : ℕ} (data : Fin n → Fin d → Fin r) : List (Column n r) :=
  (List.finRange d).map fun j i => some (data i j)

inductive Tree (n : ℕ)
  | leaf (x : Fin n)
  | fork (left right : Tree n)

def Tree.leaves {n : ℕ} : Tree n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => l.leaves ++ r.leaves

def Tree.valid {n : ℕ} (tree : Tree n) : Prop :=
  tree.leaves.Nodup ∧ ∀ x, x ∈ tree.leaves

def Tree.edgeClades {n : ℕ} : Tree n → List (Finset (Fin n))
  | .leaf _ => []
  | .fork l r => l.leaves.toFinset :: r.leaves.toFinset ::
    l.edgeClades ++ r.edgeClades

def displays {n : ℕ} (tree : Tree n) (side : Finset (Fin n)) : Prop :=
  side ∈ tree.edgeClades ∨ Finset.univ \ side ∈ tree.edgeClades

def sameTopology {n : ℕ} (a b : Tree n) : Prop :=
  ∀ side, displays a side ↔ displays b side

def pare {n r : ℕ} (f : Column n r) : Tree n → Fin r → ℕ
  | .leaf x, state => if f x = none ∨ f x = some state then 0 else n
  | .fork l t, state =>
    sInf {m | ∃ left, m = pare f l left + (if left = state then 0 else 1)} +
    sInf {m | ∃ right, m = pare f t right + (if right = state then 0 else 1)}

def siteParsimony {n r : ℕ} (t : Tree n) (f : Column n r) : ℕ :=
  sInf {m | ∃ state, m = pare f t state}

def alignmentParsimony {n r : ℕ} (t : Tree n) (columns : List (Column n r)) : ℕ :=
  (columns.map (siteParsimony t)).sum

def UniqueMinTopology {n : ℕ} (t : Tree n) (score : Tree n → ℝ) : Prop :=
  ∀ u, u.valid → ¬ sameTopology t u → score t < score u

inductive JCParameterTree (n : ℕ)
  | leaf (x : Fin n)
  | fork (left : JCParameterTree n) (pleft : ℝ)
      (right : JCParameterTree n) (pright : ℝ)

def JCParameterTree.topology {n : ℕ} : JCParameterTree n → Tree n
  | .leaf i => .leaf i
  | .fork l _ r _ => .fork l.topology r.topology

def JCParameterTree.valid {n : ℕ} : JCParameterTree n → Prop
  | .leaf _ => True
  | .fork l pl r pr => pl ∈ Set.Icc 0 (1/4) ∧ pr ∈ Set.Icc 0 (1/4) ∧ l.valid ∧ r.valid

def jcTransition (p : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then 1 - 3 * p else p

def jcPartial {n : ℕ} (f : Column n 4) : JCParameterTree n → Fin 4 → ℝ
  | .leaf x, state => if f x = none ∨ f x = some state then 1 else 0
  | .fork l pl r pr, state =>
    (∑ a, jcTransition pl state a * jcPartial f l a) *
    (∑ b, jcTransition pr state b * jcPartial f r b)

def jcAlignment {n : ℕ} (t : JCParameterTree n) (columns : List (Column n 4)) : ℝ :=
  (columns.map fun f => (∑ a, jcPartial f t a) / 4).prod

def jcNegLogOpt {n : ℕ} (t : Tree n) (columns : List (Column n 4)) : ℝ :=
  sInf {v | ∃ u : JCParameterTree n, u.topology = t ∧ u.valid ∧
    0 < jcAlignment u columns ∧ v = -Real.log (jcAlignment u columns)}

def observedLower {n r : ℕ} (f : Column n r) : ℕ :=
  ((Finset.univ.filter fun a => ∃ i, f i = some a).card) - 1

def supportCount {n r : ℕ} (columns : List (Column n r)) (side : Finset (Fin n)) : ℕ :=
  (columns.filter fun f => decide (∃ a b : Fin r, a ≠ b ∧
    ∀ i : Fin n, f i = some (if i ∈ side then a else b))).length

def referenceSplits {n : ℕ} (t : Tree n) (anchor : Fin n) : Finset (Finset (Fin n)) :=
  ((t.edgeClades ++ t.edgeClades.map (fun side => Finset.univ \ side)).toFinset).filter
    fun side => anchor ∈ side ∧ 2 ≤ side.card ∧ side.card ≤ n - 2

end AlignmentScores
