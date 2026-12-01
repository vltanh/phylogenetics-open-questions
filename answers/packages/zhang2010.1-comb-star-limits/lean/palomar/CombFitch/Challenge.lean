import Mathlib

noncomputable section

namespace CombFitchChallenge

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

theorem pathProduct_exp («λ» : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    pathProduct (fun j => Real.exp (-«λ» * t j)) n =
      Real.exp (-«λ» * ∑ j ∈ Finset.range n, t j) := by sorry

theorem merge_pushforward (p q : Law) (s : FitchState) :
    merge p q s = pushforward p q s := by sorry

theorem comb_factorization (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a n) = pathProduct a n * gain (selected a n) := by sorry

theorem comb_accuracy (a : ℕ → ℝ) (n : ℕ) :
    accuracy (combLaw a n) = (1 + pathProduct a n * gain (selected a n)) / 2 := by sorry

theorem collapsed_accuracy_closed (x : ℝ) (n : ℕ) :
    accuracy (collapsedLaw x n) =
      1 / 2 + 2 * x / (3 + x ^ 2) * (1 - factor x ^ (n / 2 + 1)) := by sorry

theorem exact_error (x : ℝ) (n : ℕ) :
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) =
      2 * x * (x ^ 2 + 3 * factor x ^ (n / 2 + 1)) / (3 * (3 + x ^ 2)) := by sorry

theorem finite_error_bound (x : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ∧
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ≤
      2 * x ^ 3 / 9 + 2 * x / 3 * (1 / 4 : ℝ) ^ (n / 2 + 1) := by sorry

theorem gain_bounds (xs : List ℝ) (h : Valid xs) : 1 ≤ gain xs ∧ gain xs ≤ 4 / 3 := by sorry

theorem defect_energy (xs : List ℝ) (h : Valid xs) :
    (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 4 ≤ defect xs ∧
    defect xs ≤ (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 3 := by sorry

theorem coord_defect (xs : List ℝ) (h : Valid xs) (j : ℕ) :
    coord xs j ^ 2 ≤ (4 : ℝ) ^ (j + 1) * defect xs := by sorry

theorem prefix_bound (xs : List ℝ) (h : Valid xs) (m : ℕ) :
    defect xs ≤ (1 / 4 : ℝ) ^ m / 3 + prefixEnergy xs 0 m / 3 := by sorry

theorem saturation_iff (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n)) :
    Saturates s ↔ ∀ j : ℕ, TendsZero (fun n => coord (s n) j ^ 2) := by sorry

theorem saturation_forces_growth (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n))
    (hs : Saturates s) : Grows (fun n => (s n).length) := by sorry

theorem collapsed_joint_limit (r : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    Saturates (fun n => List.replicate (r n) (x n)) ↔
      Grows r ∧ TendsZero (fun n => x n ^ 2) := by sorry

theorem gain_le_constant (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs ≤ gain (List.replicate xs.length x) := by sorry

theorem gain_ge_constant (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    gain (List.replicate xs.length y) ≤ gain xs := by sorry

theorem gain_minimum_iff (x : ℝ) (xs : List ℝ) (h : Valid (x :: xs)) :
    gain (x :: xs) = 1 ↔ x = 1 := by sorry

theorem gain_maximum_iff (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs = gain (List.replicate xs.length x) ↔ ∀ u ∈ xs, u = x := by sorry

theorem burst_bound (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    0 ≤ defect xs ∧ defect xs ≤ 4 * y ^ 2 / 9 + 4 / 3 * (1 / 4 : ℝ) ^ (xs.length + 1) := by sorry

theorem hard_star_three_gap (x : ℝ) :
    accuracy (starThreeLaw x) - accuracy (collapsedLaw x 2) = x * (1 - x ^ 2) / 8 := by sorry

theorem hard_star_three_strict (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    accuracy (collapsedLaw x 2) < accuracy (starThreeLaw x) := by sorry

theorem binary_resolution_gap (x : ℝ) :
    accuracy (balancedFourLaw x) - accuracy (collapsedLaw x 3) =
      x * (1 - x ^ 2) / 8 := by sorry

end CombFitchChallenge
