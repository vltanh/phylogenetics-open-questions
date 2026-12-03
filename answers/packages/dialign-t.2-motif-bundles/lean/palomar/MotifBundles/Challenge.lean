import Mathlib

set_option autoImplicit false

namespace MotifBundlesChallenge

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


theorem merge_equivalence (n m : ℕ) (M : Finset ColumnPair) (hgrid : InGrid n m M) :
    Matching M ↔ ∃ L R : ℕ → ℕ, StrictMono L ∧ StrictMono R ∧
      ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ m → ((i, j) ∈ M ↔ L i = R j) := by
  sorry

theorem chain_score_bound (B : List DiagonalMotif) (C : List Run)
    (hB : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight)
    (hC : C.Pairwise BeforeRun) (positive : ∀ r ∈ C, 0 < r.length) :
    Matching (ChainPairs C) ∧ RunChainScore B C ≤ Score (Local B) (ChainPairs C) := by
  sorry

theorem trimmed_chain (B : List DiagonalMotif) (M : Finset ColumnPair)
    (positive : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight) (hM : Matching M) :
    ∃ C : List Run, C.Pairwise BeforeRun ∧
      (∀ r ∈ C, 0 < r.length ∧ r.first ∈ Starts B ∧ r.last ∈ Ends B) ∧
      ChainPairs C ⊆ M ∧ RunChainScore B C = Score (Local B) M := by
  sorry

theorem sparse_recurrence (B : List DiagonalMotif) (n m : ℕ)
    (positive : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight ∧ InGrid n m b.run.pairs)
    (E : ColumnPair → ℚ) (hE : Recurrence B E) (v : ℚ)
    (top : Best {w | w = 0 ∨ ∃ t ∈ Ends B, w = E t} v) :
    Best (Values (Local B) n m) v := by
  sorry

theorem cut_forward (G : List ColumnPair) (n : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) (side : ℕ → Bool) :
    Matching (CutMatching n side) ∧ InGrid n (3 * n) (CutMatching n side) ∧
      Score (CutLibrary G) (CutMatching n side) = (CutValue G side : ℚ) := by
  sorry

theorem cut_backward (G : List ColumnPair) (n : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) (M : Finset ColumnPair)
    (hM : Matching M) (hgrid : InGrid n (3 * n) M) :
    ∃ side : ℕ → Bool, Score (CutLibrary G) M ≤ (CutValue G side : ℚ) := by
  sorry

theorem cut_threshold (G : List ColumnPair) (n k : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) :
    (∃ M, Matching M ∧ InGrid n (3 * n) M ∧ (k : ℚ) ≤ Score (CutLibrary G) M) ↔
      ∃ side : ℕ → Bool, k ≤ CutValue G side := by
  sorry

theorem split_upper_bound (B : List LocalMotif) (split : LocalMotif → List LocalMotif)
    (h : ∀ b ∈ B, HasPieces b (split b)) (M : Finset ColumnPair) :
    Score B M ≤ Score (B.flatMap split) M := by
  sorry

end MotifBundlesChallenge
