import Mathlib

/-!
Definitions for the length-search question in Maiolo et al. (2018).

The pairwise homology is an order-preserving partial matching of positions.
All orders of its unmatched columns have the same PIP likelihood, so this
representation retains the maximum over ordinary pairwise alignments.
The library proves the concrete matching and weight claims, rather than
assuming a length-profile or an upper-bound property.
-/

-- BEGIN SHARED DEFINITIONS
namespace PIPLength

noncomputable section

abbrev Matching := Finset (ℕ × ℕ)

def IsRectMatching (m n : ℕ) (s : Matching) : Prop :=
  (∀ a ∈ s, a.1 < m ∧ a.2 < n) ∧
  (∀ a ∈ s, ∀ b ∈ s, a.1 < b.1 ↔ a.2 < b.2)

def IsMatching (n : ℕ) (s : Matching) : Prop := IsRectMatching n n s

-- C=0, A=1, T=2; the unused fourth nucleotide remains available.
def leftLetter (i : ℕ) : ℕ := if i = 0 then 0 else 1
def rightLetter (n j : ℕ) : ℕ := if j + 1 = n then 0 else 2
def endpoint (n : ℕ) : ℕ × ℕ := (0, n - 1)
def identities (n : ℕ) (s : Matching) : ℕ :=
  (s.filter fun a => leftLetter a.1 = rightLetter n a.2).card
def diagonal (p : ℕ) : Matching := (Finset.range p).image fun i => (i, i)

def pairWeight (g R : ℝ) (n i j : ℕ) : ℝ :=
  g ^ 2 * if leftLetter i = rightLetter n j then R else 1

-- g is each singleton intensity; a matched pair has intensity g² or R g².
def matchingScore (n : ℕ) (g R : ℝ) (s : Matching) : ℝ :=
  (g ^ (2 * (n - s.card)) * ∏ a ∈ s, pairWeight g R n a.1 a.2) /
    ((2 * n - s.card).factorial : ℝ)

def normalizedScore (n : ℕ) (R : ℝ) (s : Matching) : ℝ :=
  R ^ identities n s / ((2 * n - s.card).factorial : ℝ)

def lengthProfile (n : ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  (if k = 2 * n - 1 then R else 1) / (k.factorial : ℝ)

def delayedR (n : ℕ) : ℝ :=
  2 * ((2 * n - 1).factorial : ℝ) / (n.factorial : ℝ)

-- A literal ordinary alignment path, built by appending one last column.
inductive GridPath : Type
  | nil : GridPath
  | pair (tail : GridPath) : GridPath
  | left (tail : GridPath) : GridPath
  | right (tail : GridPath) : GridPath

def GridPath.rows : GridPath → ℕ
  | .nil => 0
  | .pair p => p.rows + 1
  | .left p => p.rows + 1
  | .right p => p.rows

def GridPath.cols : GridPath → ℕ
  | .nil => 0
  | .pair p => p.cols + 1
  | .left p => p.cols
  | .right p => p.cols + 1

def GridPath.pairs : GridPath → Matching
  | .nil => ∅
  | .pair p => insert (p.rows, p.cols) p.pairs
  | .left p => p.pairs
  | .right p => p.pairs

def GridPath.columns : GridPath → ℕ
  | .nil => 0
  | .pair p => p.columns + 1
  | .left p => p.columns + 1
  | .right p => p.columns + 1

def GridPath.raw (N : ℕ) (g R : ℝ) : GridPath → ℝ
  | .nil => 1
  | .pair p => pairWeight g R N p.rows p.cols * p.raw N g R
  | .left p => g * p.raw N g R
  | .right p => g * p.raw N g R

def GridPath.score (N : ℕ) (g R : ℝ) (p : GridPath) : ℝ :=
  p.raw N g R / (p.columns.factorial : ℝ)

def GridPath.lefts (p : GridPath) : ℕ → GridPath
  | 0 => p
  | r + 1 => .left (p.lefts r)

def GridPath.rights (p : GridPath) : ℕ → GridPath
  | 0 => p
  | r + 1 => .right (p.rights r)

def diagonalPath : ℕ → GridPath
  | 0 => .nil
  | p + 1 => .pair (diagonalPath p)

def completionPath (p r : ℕ) : GridPath :=
  ((diagonalPath p).lefts r).rights r

def endpointPath (r : ℕ) : GridPath :=
  (GridPath.pair (GridPath.rights GridPath.nil r)).lefts r

def UnimodalOn (f : ℕ → ℝ) (lo hi : ℕ) : Prop :=
  ∃ mode, lo ≤ mode ∧ mode ≤ hi ∧
    (∀ i j, lo ≤ i → i ≤ j → j ≤ mode → f i ≤ f j) ∧
    (∀ i j, mode ≤ i → i ≤ j → j ≤ hi → f j ≤ f i)

-- Equal-rates four-state substitution transition matrix, with attenuation z.
def jc (z : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1 + 3 * z) / 4 else (1 - z) / 4

def rootPairIntensity (ρ u v z₁ z₂ : ℝ) (a b : Fin 4) : ℝ :=
  ρ * u * v * ∑ r : Fin 4, (1 / 4 : ℝ) * jc z₁ r a * jc z₂ r b

def singletonIntensity (ρ u v : ℝ) : ℝ :=
  ρ * u * (1 - v) / 4 + ρ * (1 - u) / 4

def mismatchIntensity (ρ d z : ℝ) : ℝ := ρ * d * (1 - z) / 16
def matchIntensity (ρ d z : ℝ) : ℝ := ρ * d * (1 + 3 * z) / 16
def gapIntensity (ρ d : ℝ) : ℝ := ρ * (1 - d) / 4

def familyRho (R : ℝ) : ℝ := 8 / (R + 3)
def familyZ (R : ℝ) : ℝ := (R - 1) / (R + 3)
def familyG (R : ℝ) : ℝ := 1 / (R + 3)

-- Literal three-move alignment paths, used for the general stopping certificate.
inductive Alignment (α β : Type*) : List α → List β → Type _
  | nil : Alignment α β [] []
  | pair {x : List α} {y : List β} (a : α) (b : β)
      (tail : Alignment α β x y) : Alignment α β (a :: x) (b :: y)
  | left {x : List α} {y : List β} (a : α)
      (tail : Alignment α β x y) : Alignment α β (a :: x) y
  | right {x : List α} {y : List β} (b : β)
      (tail : Alignment α β x y) : Alignment α β x (b :: y)

structure Weights (α β : Type*) where
  pair : α → β → ℝ
  left : α → ℝ
  right : β → ℝ

def NonnegativeWeights {α β : Type*} (w : Weights α β) : Prop :=
  (∀ a b, 0 ≤ w.pair a b) ∧ (∀ a, 0 ≤ w.left a) ∧ (∀ b, 0 ≤ w.right b)

def Alignment.columns {α β : Type*} {x : List α} {y : List β} :
    Alignment α β x y → ℕ
  | .nil => 0
  | .pair _ _ t => t.columns + 1
  | .left _ t => t.columns + 1
  | .right _ t => t.columns + 1

def Alignment.raw {α β : Type*} (w : Weights α β) {x : List α} {y : List β} :
    Alignment α β x y → ℝ
  | .nil => 1
  | .pair a b t => w.pair a b * t.raw w
  | .left a t => w.left a * t.raw w
  | .right b t => w.right b * t.raw w

def Alignment.suffixScore {α β : Type*} (w : Weights α β)
    {x : List α} {y : List β} (a : Alignment α β x y) (k : ℕ) : ℝ :=
  a.raw w * (k.factorial : ℝ) / ((k + a.columns).factorial : ℝ)

def rawBest {α β : Type*} (w : Weights α β) : List α → List β → ℝ
  | [], [] => 1
  | a :: x, [] => w.left a * rawBest w x []
  | [], b :: y => w.right b * rawBest w [] y
  | a :: x, b :: y =>
      max (w.pair a b * rawBest w x y)
        (max (w.left a * rawBest w x (b :: y))
          (w.right b * rawBest w (a :: x) y))
termination_by x y => x.length + y.length

def suffixBound {α β : Type*} (w : Weights α β) (x : List α) (y : List β)
    (k : ℕ) : ℝ :=
  rawBest w x y * (k.factorial : ℝ) /
    ((k + max x.length y.length).factorial : ℝ)

-- The maximum certified contribution of paths that survive a given frontier.
-- The completed state contributes zero: only paths longer than h are bounded.
def frontierUpper {α β : Type*} (w : Weights α β) :
    ℕ → ℕ → List α → List β → ℝ
  | 0, k, x, y => if x.isEmpty && y.isEmpty then 0 else suffixBound w x y k
  | h + 1, k, [], [] => 0
  | h + 1, k, a :: x, [] =>
      w.left a / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x []
  | h + 1, k, [], b :: y =>
      w.right b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) [] y
  | h + 1, k, a :: x, b :: y =>
      max (w.pair a b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x y)
        (max (w.left a / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) x (b :: y))
          (w.right b / ((k + 1 : ℕ) : ℝ) * frontierUpper w h (k + 1) (a :: x) y))
termination_by h _ _ _ => h

end
end PIPLength
-- END SHARED DEFINITIONS
