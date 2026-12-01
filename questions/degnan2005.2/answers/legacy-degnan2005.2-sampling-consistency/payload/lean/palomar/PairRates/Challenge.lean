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

namespace PairRatesChallenge

open PairRates

theorem generator_jets (a b c y z : ℝ) :
    jet a b c y z 1 = -a ∧
    jet a b c y z 2 = a ^ 2 + defect2 a b c y z ∧
    jet a b c y z 3 = -a ^ 3 + defect3 a b c y z := by
  sorry

theorem defect_identity (a b c y z : ℝ) :
    defect3 a b c y z + (3 * a + b + c) * defect2 a b c y z =
      b * (y - a) ^ 2 + c * (z - a) ^ 2 := by
  sorry

theorem pair_compatible_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PairCompatible a b c y z ↔
      (b = 0 ∨ y = a) ∧ (c = 0 ∨ z = a) := by
  sorry

theorem all_orders_iff (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ k : ℕ, jet a b c y z k = (-a) ^ k) ↔ PairCompatible a b c y z := by
  sorry

theorem third_defect_nonnegative (a b c y z : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : defect2 a b c y z = 0) : 0 ≤ defect3 a b c y z := by
  sorry

theorem triple_compatible_iff (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    TripleCompatible a b c x y z ↔ LocalRule a b c x y z := by
  sorry

theorem positive_rigidity (a b c x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    TripleCompatible a b c x y z ↔
      a = b ∧ b = c ∧ x = a ∧ y = a ∧ z = a := by
  sorry

theorem extension_iff (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasExtension a b c ↔ InitialRule a b c := by
  sorry

theorem second_order_unique (a b c x y z : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : defect2 a b c y z = 0)
    (h2 : defect2 b a c x z = 0)
    (h3 : defect2 c a b x y = 0) :
    x = b * c / a ∧ y = a * c / b ∧ z = a * b / c := by
  sorry

theorem second_order_calibration (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    defect2 a b c (a * c / b) (a * b / c) = 0 ∧
    defect2 b a c (b * c / a) (a * b / c) = 0 ∧
    defect2 c a b (b * c / a) (a * c / b) = 0 := by
  sorry

theorem sharp_order_witness :
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 1 1 2 2 (1 / 2) = 0 ∧
    defect2 2 1 1 2 2 = 0 ∧
    defect3 1 1 2 2 (1 / 2) = (3 / 2 : ℝ) := by
  sorry

theorem kernel_characterization {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (hnonneg : ∀ i j, 0 ≤ q i j) :
    KernelCompatible q ↔ CliqueKernel q := by
  sorry

theorem component_equivalence {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q) :
    Equivalence (SameComponent q) := by
  sorry

theorem component_edge_uniform {α : Type*} (q : α → α → ℝ)
    (hsym : ∀ i j, q i j = q j i) (h : CliqueKernel q)
    (i j k l : α) (hij : i ≠ j) (hkl : k ≠ l)
    (hcj : SameComponent q i j) (hck : SameComponent q i k)
    (hcl : SameComponent q i l) : q i j = q k l := by
  sorry

end PairRatesChallenge
