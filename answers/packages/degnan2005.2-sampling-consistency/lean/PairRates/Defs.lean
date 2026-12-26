import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge. -/
namespace PairRates

inductive PairState where
  | separate | left | right | merged
  deriving DecidableEq, Fintype

/-- Backward generator after collapsing states in which the observed pair has merged. -/
def generator (a b c y z : ℝ) (f : PairState → ℝ) : PairState → ℝ
  | .separate => a * (f .merged - f .separate) +
      b * (f .left - f .separate) + c * (f .right - f .separate)
  | .left => y * (f .merged - f .left)
  | .right => z * (f .merged - f .right)
  | .merged => 0

def unmerged : PairState → ℝ
  | .separate | .left | .right => 1
  | .merged => 0

def iterateGenerator (a b c y z : ℝ) : ℕ → PairState → ℝ
  | 0 => unmerged
  | k + 1 => generator a b c y z (iterateGenerator a b c y z k)

def jet (a b c y z : ℝ) (k : ℕ) : ℝ :=
  iterateGenerator a b c y z k .separate

def defect2 (a b c y z : ℝ) : ℝ :=
  a * (a + b + c) - b * y - c * z - a ^ 2

def defect3 (a b c y z : ℝ) : ℝ :=
  -a * (a + b + c) ^ 2 + b * y * (a + b + c + y) +
    c * z * (a + b + c + z) + a ^ 3

def PairCompatible (a b c y z : ℝ) : Prop :=
  defect2 a b c y z = 0 ∧ defect3 a b c y z = 0

/-- a,b,c are the singleton rates 12,13,23; x,y,z are the remaining
    merger rates after those respective first mergers. -/
def TripleCompatible (a b c x y z : ℝ) : Prop :=
  PairCompatible a b c y z ∧
  PairCompatible b a c x z ∧
  PairCompatible c a b x y

def LocalRule (a b c x y z : ℝ) : Prop :=
  (a = 0 ∨ (x = b ∧ b = c)) ∧
  (b = 0 ∨ (y = a ∧ a = c)) ∧
  (c = 0 ∨ (z = a ∧ a = b))

def InitialRule (a b c : ℝ) : Prop :=
  (a = 0 ∨ b = c) ∧ (b = 0 ∨ a = c) ∧ (c = 0 ∨ a = b)

def HasExtension (a b c : ℝ) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ TripleCompatible a b c x y z

/-- A symmetric nonnegative kernel is checked on every ordered distinct triple. -/
def KernelCompatible {α : Type*} (q : α → α → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    HasExtension (q i j) (q i k) (q j k)

/-- Endpoints of a positive edge have identical rates to every third vertex. -/
def CliqueKernel {α : Type*} (q : α → α → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    q i j = 0 ∨ q i k = q j k

def SameComponent {α : Type*} (q : α → α → ℝ) (i j : α) : Prop :=
  i = j ∨ 0 < q i j

end PairRates
