import Mathlib

/-!
The explicit NMSC quartet map for an ordered sunlet with one sampled lineage
at each cycle vertex. The hybrid leaf is separate from the path leaves
0,...,n+2, so the cycle has n+4 vertices. Only n >= 1 is used in the paper.
The two hybrid-edge lengths and pendant lengths are unobservable here.
-/
noncomputable section
open scoped BigOperators

namespace CycleCF

structure Data where
  hybrid : ℕ → ℕ → ℕ → Fin 3 → ℝ
  tree : ℕ → ℕ → ℕ → ℕ → Fin 3 → ℝ

def path (z : ℕ → ℝ) (i j : ℕ) : ℝ := ∏ r ∈ Finset.Ico i j, z r

def hybridMap (g : ℝ) (z : ℕ → ℝ) (i j k : ℕ) : Fin 3 → ℝ :=
  ![g * (1 - 2 * path z i j / 3) + (1 - g) * path z j k / 3,
    g * path z i j / 3 + (1 - g) * path z j k / 3,
    g * path z i j / 3 + (1 - g) * (1 - 2 * path z j k / 3)]

def treeMap (z : ℕ → ℝ) (j k : ℕ) : Fin 3 → ℝ :=
  ![1 - 2 * path z j k / 3, path z j k / 3, path z j k / 3]

def modelData (g : ℝ) (z : ℕ → ℝ) : Data :=
  ⟨hybridMap g z, fun _i j k _l => treeMap z j k⟩

def Law (n : ℕ) (g : ℝ) (z : ℕ → ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ ∀ i, i ≤ n + 1 → 0 < z i ∧ z i ≤ 1

structure Matches (n : ℕ) (D : Data) (g : ℝ) (z : ℕ → ℝ) : Prop where
  hybrid : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k = hybridMap g z i j k
  tree : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l = treeMap z j k

def left (n : ℕ) (D : Data) (i j : ℕ) : ℝ :=
  D.hybrid i j (n + 2) 0 - D.hybrid i j (n + 2) 1

def right (D : Data) (i j : ℕ) : ℝ :=
  D.hybrid 0 i j 2 - D.hybrid 0 i j 1

def ell (n : ℕ) (D : Data) (i : ℕ) : ℝ := left n D i (i + 1)
def rho (D : Data) (i : ℕ) : ℝ := right D i (i + 1)
def gap (n : ℕ) (D : Data) (i : ℕ) : ℝ := ell n D i + rho D i

/-- Every entry is a polynomial of degree at most two in raw CF coordinates. -/
structure Quadratic (n : ℕ) (D : Data) : Prop where
  hybrid_sum : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 0 + D.hybrid i j k 1 + D.hybrid i j k 2 = 1
  hybrid_left : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 0 - D.hybrid i j k 1 = left n D i j
  hybrid_right : ∀ i j k, i < j → j < k → k ≤ n + 2 →
    D.hybrid i j k 2 - D.hybrid i j k 1 = right D j k
  tree_sum : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l 0 + D.tree i j k l 1 + D.tree i j k l 2 = 1
  tree_equal : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    D.tree i j k l 1 = D.tree i j k l 2
  tree_gap : ∀ i j k l, i < j → j < k → k < l → l ≤ n + 2 →
    3 * D.tree i j k l 1 + left n D j k + right D j k = 1
  left_step : ∀ i j, i < j → j ≤ n →
    left n D i (j + 1) = left n D i j + ell n D j - left n D i j * gap n D j
  right_step : ∀ i j, 1 ≤ i → i + 1 < j → j ≤ n + 2 →
    right D i j = right D (i + 1) j + rho D i - right D (i + 1) j * gap n D i
  ratio : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
    ell n D i * rho D j = ell n D j * rho D i

structure Bounds (n : ℕ) (D : Data) : Prop where
  left_endpoint : 0 ≤ ell n D 0
  right_endpoint : 0 ≤ rho D (n + 1)
  internal : ∀ i, 1 ≤ i → i ≤ n →
    0 ≤ ell n D i ∧ 0 ≤ rho D i ∧ gap n D i < 1

structure Anchor (n : ℕ) (D : Data) (p : ℕ) : Prop where
  lower : 1 ≤ p
  upper : p ≤ n
  left_pos : 0 < ell n D p
  right_pos : 0 < rho D p
  left_endpoint : gap n D p * ell n D 0 < ell n D p
  right_endpoint : gap n D p * rho D (n + 1) < rho D p

def ZeroInterior (n : ℕ) (D : Data) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ell n D i = 0 ∧ rho D i = 0

def Collapsed (n : ℕ) (D : Data) : Prop :=
  ZeroInterior n D ∧ ell n D 0 + rho D (n + 1) < 1

def Certificate (n : ℕ) (D : Data) : Prop :=
  Quadratic n D ∧ Bounds n D ∧ ((∃ p, Anchor n D p) ∨ Collapsed n D)

def recoveredGamma (n : ℕ) (D : Data) (p : ℕ) : ℝ :=
  ell n D p / gap n D p

def recoveredEdges (n : ℕ) (D : Data) (g : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 - ell n D 0 / g
  else if i = n + 1 then 1 - rho D (n + 1) / (1 - g)
  else 1 - gap n D i

def inadmissibleEdges (i : ℕ) : ℝ := if i = 0 then -1 / 5 else 9 / 10
def inadmissibleData : Data := modelData (1 / 2) inadmissibleEdges

end CycleCF
