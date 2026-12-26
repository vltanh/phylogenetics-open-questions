import Mathlib

/-!
Finite symmetric two-state laws and the literal Fitch intersection/union rule.
`yes` means the true ancestral state; `tie` means the two-element Fitch set.
All main definitions are duplicated verbatim in the independent Challenge.
-/
noncomputable section

namespace CombFitch

open scoped BigOperators

inductive FitchState where
  | yes | no | tie
  deriving DecidableEq

open FitchState

def states : Finset FitchState := {yes, no, tie}
def binaryStates : Finset FitchState := {yes, no}

def fitch : FitchState → FitchState → FitchState
  | yes, yes => yes
  | no, no => no
  | yes, no => tie
  | no, yes => tie
  | tie, s => s
  | s, tie => s

def flip : FitchState → FitchState
  | yes => no
  | no => yes
  | tie => tie

abbrev Law := FitchState → ℝ

def total (p : Law) : ℝ := p yes + p no + p tie
def ambiguity (p : Law) : ℝ := p tie
def bias (p : Law) : ℝ := p yes - p no
def accuracy (p : Law) : ℝ := p yes + p tie / 2

def leafLaw (x : ℝ) : Law
  | yes => (1 + x) / 2
  | no => (1 - x) / 2
  | tie => 0

def pureYes : Law
  | yes => 1
  | _ => 0

def edgeLaw (a : ℝ) (p : Law) : Law :=
  fun s => (1 + a) / 2 * p s + (1 - a) / 2 * p (flip s)

/-- The nine cases of the deterministic Fitch rule, grouped by output set. -/
def merge (p q : Law) : Law
  | yes => p yes * q yes + p yes * q tie + p tie * q yes
  | no => p no * q no + p no * q tie + p tie * q no
  | tie => p yes * q no + p no * q yes + p tie * q tie

def pushforward (p q : Law) (s : FitchState) : ℝ :=
  ∑ i ∈ states, ∑ j ∈ states, if fitch i j = s then p i * q j else 0

/-- An n+1-leaf comb with all internal evolutionary edges contracted.
The binary resolution, and hence the Fitch rule, is retained. -/
def collapsedLaw (x : ℝ) : ℕ → Law
  | 0 => leafLaw x
  | n + 1 => merge (collapsedLaw x n) (leafLaw x)

/-- Product of the first n successive edge correlations. -/
def pathProduct (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => a n * pathProduct a n

/-- A genuine ultrametric comb with n internal vertices and n+1 leaves for n≥1.
The value at n=0 is a virtual known-state leaf used only in the recursion. -/
def combLaw (a : ℕ → ℝ) : ℕ → Law
  | 0 => pureYes
  | n + 1 =>
      merge (edgeLaw (a n) (combLaw a n)) (leafLaw (pathProduct a (n + 1)))

def factor (x : ℝ) : ℝ := (1 - x ^ 2) / 4

/-- The selected correlations occur in order from the root toward the leaves. -/
def selected (a : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | 1 => []
  | n + 2 => pathProduct a (n + 1) :: selected a n

def gain : List ℝ → ℝ
  | [] => 1
  | x :: xs => 1 + factor x * gain xs

def defect (xs : List ℝ) : ℝ := 4 / 3 - gain xs

def Valid (xs : List ℝ) : Prop := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1

def geometric (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + q * geometric q n

/-- A missing selected depth has correlation one; it cannot support saturation. -/
def coord : List ℝ → ℕ → ℝ
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, j + 1 => coord xs j

def energy : List ℝ → ℝ
  | [] => 0
  | x :: xs => x ^ 2 + energy xs / 4

def prefixEnergy (xs : List ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => coord xs j ^ 2 + prefixEnergy xs (j + 1) m / 4

/-- The usual epsilon definition of convergence to zero, with absolute error. -/
def TendsZero (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n| < ε

def Saturates (s : ℕ → List ℝ) : Prop := TendsZero (fun n => defect (s n))

def Grows (r : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ r n

def majorityThree (a b c : FitchState) : FitchState := if a = b then a else c

/-- The true three-way star: parsimony is majority, not binary Fitch contraction. -/
def starThreeLaw (x : ℝ) (s : FitchState) : ℝ :=
  ∑ a ∈ binaryStates, ∑ b ∈ binaryStates, ∑ c ∈ binaryStates,
    if majorityThree a b c = s then leafLaw x a * leafLaw x b * leafLaw x c else 0

def balancedFourLaw (x : ℝ) : Law :=
  merge (merge (leafLaw x) (leafLaw x)) (merge (leafLaw x) (leafLaw x))

end CombFitch
