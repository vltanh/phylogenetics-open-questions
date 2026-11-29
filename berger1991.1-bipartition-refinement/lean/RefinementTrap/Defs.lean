import Mathlib

/-! Literal alignments of four singleton strings. A row's value is its column;
`Packed` deletes empty columns. `profile` restricts rows and deletes empty columns.
All scores are sums over the six unordered row pairs. -/
namespace RefinementTrap

abbrev Row := Fin 4
abbrev Alignment := Row → Fin 4
abbrev Pattern := Fin 6 → Bool
abbrev Weights := Fin 6 → ℝ

def Packed (a : Alignment) : Prop :=
  ∀ i j, j < a i → ∃ k, a k = j

instance (a : Alignment) : Decidable (Packed a) := by
  unfold Packed
  infer_instance

def column (a : Alignment) (j : Fin 4) : Finset Row :=
  Finset.univ.filter (fun i => a i = j)

def profile (a : Alignment) (s : Finset Row) : List (Finset Row) :=
  ((List.finRange 4).map (fun j => column a j ∩ s)).filter (fun c => decide (c ≠ ∅))

def Move (a b : Alignment) : Prop :=
  ∃ s : Finset Row, s.Nonempty ∧ s ≠ Finset.univ ∧
    profile a s = profile b s ∧ profile a sᶜ = profile b sᶜ

instance (a b : Alignment) : Decidable (Move a b) := by
  unfold Move
  infer_instance

def edges : Fin 6 → Row × Row := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def pattern (a : Alignment) : Pattern :=
  fun e => decide (a (edges e).1 = a (edges e).2)

def evaluate (w : Weights) (p : Pattern) : ℝ :=
  ∑ e : Fin 6, if p e then w e else 0

def score (w : Weights) (a : Alignment) : ℝ := evaluate w (pattern a)

def start : Alignment := ![0, 0, 1, 1]
def reversed : Alignment := ![1, 1, 0, 0]
def target : Alignment := ![0, 1, 0, 1]
def crossed : Alignment := ![0, 1, 1, 0]
def bridge : Alignment := ![1, 0, 1, 2]

def InBasin (a : Alignment) : Prop := a = start ∨ a = reversed
instance (a : Alignment) : Decidable (InBasin a) := by
  unfold InBasin
  infer_instance

/-- The twelve non-basin equality patterns, each with an actually reachable ordering:
empty; the six single pairs; four triples; all four rows. -/
def competitor : Fin 12 → Alignment := ![
  ![0, 1, 2, 3],
  ![0, 0, 1, 2], ![1, 0, 1, 2], ![1, 0, 2, 1],
  ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 2, 2],
  ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 1, 1], ![0, 1, 1, 1],
  ![0, 0, 0, 0]]

/-- Exactly the twelve strict linear inequalities in Table 1 of the paper. -/
def Cone (w : Weights) : Prop :=
  ∀ i : Fin 12, score w (competitor i) < score w start

/-- Every legal successor outside the two ordered copies loses score. -/
def StrictTrap (w : Weights) : Prop :=
  ∀ a b, InBasin a → Packed b → Move a b →
    InBasin b ∨ score w b < score w a

def paramWeights (u v k : ℝ) : Weights := ![u, v, -k, -k, v, u]

/-- The conventional sum-of-pairs score with constant letter-gap score `-g`.
For two singleton rows in different columns there are exactly two letter-gap
columns after double-gap deletion. -/
def spScore (s : Weights) (g : ℝ) (a : Alignment) : ℝ :=
  ∑ e : Fin 6, if pattern a e then s e else -2 * g

def shiftedScores (w : Weights) (g : ℝ) : Weights := fun e => w e - 2 * g

end RefinementTrap
