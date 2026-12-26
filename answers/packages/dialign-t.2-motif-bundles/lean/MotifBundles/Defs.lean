import Mathlib

set_option autoImplicit false

namespace MotifBundles

abbrev ColumnPair := ℕ × ℕ

def Before (p q : ColumnPair) : Prop := p.1 < q.1 ∧ p.2 < q.2

def Matching (M : Finset ColumnPair) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Before p q ∨ Before q p

def InGrid (n m : ℕ) (M : Finset ColumnPair) : Prop :=
  ∀ p ∈ M, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ m

structure Run where
  x : ℕ
  y : ℕ
  length : ℕ
deriving DecidableEq

def Run.first (r : Run) : ColumnPair := (r.x, r.y)
def Run.last (r : Run) : ColumnPair := (r.x + r.length - 1, r.y + r.length - 1)
def Run.pairs (r : Run) : Finset ColumnPair :=
  (Finset.range r.length).image (fun k => (r.x + k, r.y + k))

def BeforeRun (r s : Run) : Prop := Before r.last s.first

def ChainPairs (C : List Run) : Finset ColumnPair :=
  C.foldl (fun M r => M ∪ r.pairs) ∅

structure DiagonalMotif where
  run : Run
  weight : ℚ
deriving DecidableEq

structure LocalMotif where
  required : Finset ColumnPair
  weight : ℚ
deriving DecidableEq

def Local (B : List DiagonalMotif) : List LocalMotif :=
  B.map (fun b => ⟨b.run.pairs, b.weight⟩)

def Score (B : List LocalMotif) (M : Finset ColumnPair) : ℚ :=
  (B.map fun b => if b.required ⊆ M then b.weight else 0).sum

def RunScore (B : List DiagonalMotif) (r : Run) : ℚ := Score (Local B) r.pairs
def RunChainScore (B : List DiagonalMotif) (C : List Run) : ℚ :=
  (C.map (RunScore B)).sum

def Starts (B : List DiagonalMotif) : Finset ColumnPair :=
  (B.map (fun b => b.run.first)).toFinset

def Ends (B : List DiagonalMotif) : Finset ColumnPair :=
  (B.map (fun b => b.run.last)).toFinset

def SameDiagonal (p q : ColumnPair) : Prop := p.1 + q.2 = p.2 + q.1

def RunTo (s t : ColumnPair) : Run := ⟨s.1, s.2, t.1 + 1 - s.1⟩

def CanEnd (s t : ColumnPair) : Prop := SameDiagonal s t ∧ s.1 ≤ t.1

def Best (values : Set ℚ) (v : ℚ) : Prop := v ∈ values ∧ ∀ w ∈ values, w ≤ v

def Prior (B : List DiagonalMotif) (E : ColumnPair → ℚ) (s : ColumnPair) : Set ℚ :=
  {v | v = 0 ∨ ∃ u ∈ Ends B, Before u s ∧ v = E u}

def Transition (B : List DiagonalMotif) (E : ColumnPair → ℚ) (t : ColumnPair) : Set ℚ :=
  {v | ∃ s ∈ Starts B, CanEnd s t ∧ ∃ best, Best (Prior B E s) best ∧
    v = best + RunScore B (RunTo s t)}

def Recurrence (B : List DiagonalMotif) (E : ColumnPair → ℚ) : Prop :=
  ∀ t ∈ Ends B, Best (Transition B E t) (E t)

def Values (B : List LocalMotif) (n m : ℕ) : Set ℚ :=
  {v | ∃ M, Matching M ∧ InGrid n m M ∧ Score B M = v}

def Slot (i : ℕ) (side : Bool) : ColumnPair :=
  (i, 3 * i - 2 + if side then 1 else 0)

def CutLibrary (G : List ColumnPair) : List LocalMotif :=
  G.flatMap fun (i, j) =>
    [⟨{Slot i false, Slot j true}, 1⟩, ⟨{Slot i true, Slot j false}, 1⟩]

def CutValue (G : List ColumnPair) (side : ℕ → Bool) : ℕ :=
  (G.filter fun (i, j) => side i != side j).length

def CutMatching (n : ℕ) (side : ℕ → Bool) : Finset ColumnPair :=
  (Finset.Icc 1 n).image fun i => Slot i (side i)

def HasPieces (b : LocalMotif) (pieces : List LocalMotif) : Prop :=
  (∀ p ∈ pieces, 0 ≤ p.weight ∧ p.required ⊆ b.required) ∧
    (pieces.map LocalMotif.weight).sum = b.weight

end MotifBundles
