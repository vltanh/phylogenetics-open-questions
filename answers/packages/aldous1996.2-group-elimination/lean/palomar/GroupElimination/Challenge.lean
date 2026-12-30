module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace GroupElimination

/-- Unnormalized labelled binary splitting weights. Index zero means one leaf. -/
structure Weights where
  q : ℕ → ℕ → ℝ
  unit : q 0 0 = 1
  symm : ∀ i j, q i j = q j i
  nonneg : ∀ i j, 0 ≤ q i j
  pascal : ∀ i j, q i j = q (i+1) j + q i (j+1)

/-- Normalizing constant for total size two greater than the index. -/
def scale (w : Weights) : ℕ → ℝ
  | 0 => 1
  | n+1 => scale w n + w.q 0 (n+1)

/-- Here and below, sizes in arguments of `weight` and `split` are ordinary leaf counts. -/
def weight (w : Weights) (a b : ℕ) : ℝ := w.q (a-1) (b-1)
def split (w : Weights) (a b : ℕ) : ℝ := weight w a b / scale w (a+b-2)

/-- Probability a specified group of size c is a clade, among s further labels. -/
def clade (w : Weights) (c : ℕ) : (s : ℕ) → ℝ
  | 0 => 1
  | s+1 => ∑ j : Fin (s+1), ((s+1).choose j : ℝ) *
      split w (c+j) (s+1-j) * clade w c j
termination_by s => s

/-- A fixed labelled topology with the possibility of leaving the inside of a clade unspecified.
At each fork the two sets of labels are specified. An open block has n+1 labels. -/
inductive Pattern where
  | block (n : ℕ)
  | fork (left right : Pattern)

def leaves : Pattern → ℕ
  | .block n => n+1
  | .fork l r => leaves l + leaves r

def mass (w : Weights) : Pattern → ℝ
  | .block _ => 1
  | .fork l r => split w (leaves l) (leaves r) * mass w l * mass w r

/-- Joint probability of the specified clade and this pattern on its complement. -/
def joint (w : Weights) (c : ℕ) : Pattern → ℝ
  | .block n => clade w c (n+1)
  | .fork l r =>
      split w c (leaves l + leaves r) * mass w (.fork l r) +
      split w (c+leaves l) (leaves r) * joint w c l * mass w r +
      split w (leaves l) (c+leaves r) * mass w l * joint w c r

def Elimination (w : Weights) : Prop :=
  ∀ c, 0 < c → ∀ t, joint w c t = clade w c (leaves t) * mass w t

def RootTest (w : Weights) (c i j : ℕ) : Prop :=
    split w c (i+j) * split w i j + split w (c+i) j * clade w c i +
      split w i (c+j) * clade w c j = clade w c (i+j) * split w i j

def RootEquations (w : Weights) : Prop :=
  ∀ c i j, 0 < c → 0 < i → 0 < j → RootTest w c i j

/-- Normalized probability for each prescribed unordered root bipartition.
The indices are one less than the numbers of leaves on the two sides. -/
structure Rule where
  p : ℕ → ℕ → ℝ
  symm : ∀ i j, p i j = p j i
  nonneg : ∀ i j, 0 ≤ p i j
  normalized : ∀ n, ∑ j : Fin (n+1), ((n+1).choose j : ℝ) * p j (n-j) = 1
  sampling : ∀ i j, p (i+1) j + p i (j+1) = (1-p 0 (i+j+1)) * p i j

/-- Mixtures choose one law for the entire random tree, with its clade and restriction.
The coefficients are held fixed across sample sizes. -/
def MixtureElimination (A B C : Weights) (a b d : ℝ) : Prop :=
  ∀ c, 0<c → ∀ t,
    a*joint A c t + b*joint B c t + d*joint C c t =
    (a*clade A c (leaves t) + b*clade B c (leaves t) + d*clade C c (leaves t)) *
    (a*mass A t + b*mass B t + d*mass C t)

def fac (n : ℕ) : ℝ := n.factorial

/-- The odd double factorial (2n-1)!!, including its empty product at n=0. -/
def odd : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1)*odd n

/-- Candidate unnormalized splitting tables, in offset indices. -/
def combTable : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _+1 | _+1, 0 => 1/2
  | _+1, _+1 => 0

def pdaTable (i j : ℕ) : ℝ := odd i * odd j / (2^(i+j) * fac (i+j))

def yuleTable (i j : ℕ) : ℝ := 6 * fac (i+1) * fac (j+1) / fac (i+j+3)

/-- Cross multiplication compares a prescribed survivor split with a singleton split.
The common contribution from deleting a root child cancels. -/
def PairContrast (W : Weights) (i j : ℕ) : Prop :=
  (weight W (2+i) j * clade W 2 i + weight W i (2+j) * clade W 2 j) *
      weight W 1 (i+j-1) =
    (weight W 3 (i+j-1) * clade W 2 1 +
      weight W 1 (2+(i+j-1)) * clade W 2 (i+j-1)) * weight W i j

end GroupElimination
-- END SHARED DEFINITIONS

namespace GroupEliminationChallenge
open GroupElimination

theorem normalized_representation (R : Rule) :
    ∃ W : Weights, ∀ i j, split W (i+1) (j+1) = R.p i j := by
  sorry

theorem pascal_representation (W : Weights) :
    ∃ R : Rule, ∀ i j, R.p i j = split W (i+1) (j+1) := by
  sorry

theorem elimination_iff_root (w : Weights) : Elimination w ↔ RootEquations w := by
  sorry

theorem quartet_equation (W : Weights) (he : Elimination W) (c : ℕ) (hc : 0<c) :
    (2 - 6 * split W 2 2) * weight W (c+2) 2 * clade W c 2 =
    4 * split W 2 2 * (weight W (c+1) 3 * clade W c 1 + weight W (c+3) 1 * clade W c 3) := by
  sorry

theorem determined_by_four (U V : Weights) (hu : Elimination U) (hv : Elimination V)
    (same : split U 2 2 = split V 2 2) : U = V := by
  sorry

theorem four_tests_trichotomy (W : Weights) (h₆ : RootTest W 2 2 2)
    (h₇ : RootTest W 3 2 2) (h₈ : RootTest W 4 2 2) (g₈ : RootTest W 2 2 4) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 := by
  sorry

theorem model_examples :
    (∃ W : Weights, W.q = combTable ∧ Elimination W ∧ split W 2 2 = 0) ∧
    (∃ W : Weights, W.q = pdaTable ∧ Elimination W ∧ split W 2 2 = 1/15) ∧
    (∃ W : Weights, W.q = yuleTable ∧ Elimination W ∧ split W 2 2 = 1/9) := by
  sorry

theorem classification (W : Weights) :
    Elimination W ↔ W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable := by
  sorry

theorem mixture_classification (A B C : Weights)
    (ha : A.q = combTable) (hb : B.q = pdaTable) (hc : C.q = yuleTable)
    (a b d : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) (dn : 0 ≤ d) (one : a+b+d=1) :
    MixtureElimination A B C a b d ↔ a=1 ∨ b=1 ∨ d=1 := by
  sorry

theorem seven_leaf_obstruction : ∃ W : Weights,
    (∀ c t, 0<c → c+leaves t ≤ 7 → joint W c t = clade W c (leaves t)*mass W t) ∧
    (split W 2 2 ≠ 0 ∧ split W 2 2 ≠ 1/15 ∧ split W 2 2 ≠ 1/9) ∧
    ¬ (∀ c t, 0<c → c+leaves t ≤ 8 → joint W c t = clade W c (leaves t)*mass W t) := by
  sorry

theorem pair_contrast_trichotomy (W : Weights) (h₆ : PairContrast W 2 2)
    (h₇ : PairContrast W 2 3) (h₈ : PairContrast W 2 4) (g₈ : PairContrast W 3 3) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 := by
  sorry

theorem pair_contrasts_iff (W : Weights) :
    ((∀ k, k % 2 = 0 → PairContrast W 2 (k+2)) ∧
      PairContrast W 2 3 ∧ PairContrast W 3 3) ↔ Elimination W := by
  sorry

theorem pair_classification (W : Weights) :
    (∀ t, joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
      W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable := by
  sorry

theorem pair_prefix_classification (W : Weights) (n : ℕ) (hn : 6 ≤ n) :
    (∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
      (∀ i j, i+j ≤ n → W.q i j = combTable i j) ∨
      (∀ i j, i+j ≤ n → W.q i j = pdaTable i j) ∨
      (∀ i j, i+j ≤ n → W.q i j = yuleTable i j) := by
  sorry

theorem pair_prefix_elimination_iff (W : Weights) (n : ℕ) (hn : 6 ≤ n) :
    (∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
    (∀ c t, 0<c → c+leaves t ≤ n+2 → joint W c t = clade W c (leaves t) * mass W t) := by
  sorry

theorem pair_seven_leaf_obstruction : ∃ W : Weights,
    (∀ i j, 0 < W.q i j) ∧
    (∀ c t, 0<c → c+leaves t ≤ 7 → joint W c t = clade W c (leaves t) * mass W t) ∧
    1/12 < split W 2 2 ∧ split W 2 2 < 1/9 ∧
    ¬ (∀ t, leaves t ≤ 6 → joint W 2 t = clade W 2 (leaves t) * mass W t) := by
  sorry

end GroupEliminationChallenge
