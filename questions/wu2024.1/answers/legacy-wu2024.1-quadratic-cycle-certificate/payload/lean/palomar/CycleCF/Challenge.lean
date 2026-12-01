import Mathlib

noncomputable section
open scoped BigOperators
namespace CycleCFChallenge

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

theorem quadratic_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (h : Matches n D g z) : Quadratic n D := by
  sorry

theorem bounds_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Bounds n D := by
  sorry

theorem branch_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) :
    (∃ p, Anchor n D p) ∨ Collapsed n D := by
  sorry

theorem certificate_of_matches {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) : Certificate n D := by
  sorry

theorem left_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) :
    left n D i j = g * (1 - path z i j) := by
  sorry

theorem right_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 2) :
    right D i j = (1 - g) * (1 - path z i j) := by
  sorry

theorem matches_of_edge_factors {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hr : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i) :
    Matches n D g z := by
  sorry

theorem anchor_gamma_domain {n : ℕ} {D : Data} {p : ℕ} (ha : Anchor n D p) :
    0 < recoveredGamma n D p ∧ recoveredGamma n D p < 1 ∧
      ell n D 0 < recoveredGamma n D p ∧
      rho D (n + 1) < 1 - recoveredGamma n D p := by
  sorry

theorem anchor_balance {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (ha : Anchor n D p) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    ell n D i = recoveredGamma n D p * gap n D i ∧
      rho D i = (1 - recoveredGamma n D p) * gap n D i := by
  sorry

theorem anchored_reconstruction {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (ha : Anchor n D p) :
    Law n (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) ∧
      Matches n D (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) := by
  sorry

theorem collapsed_reconstruction {n : ℕ} {D : Data} {g : ℝ}
    (hq : Quadratic n D) (hb : Bounds n D) (hz : ZeroInterior n D)
    (hlo : ell n D 0 < g) (hhi : g < 1 - rho D (n + 1)) :
    Law n g (recoveredEdges n D g) ∧ Matches n D g (recoveredEdges n D g) := by
  sorry

theorem complete_certificate {n : ℕ} {D : Data} (h : Certificate n D) :
    ∃ g z, Law n g z ∧ Matches n D g z := by
  sorry

theorem realizable_iff_certificate (n : ℕ) (D : Data) :
    (∃ g z, Law n g z ∧ Matches n D g z) ↔ Certificate n D := by
  sorry

theorem gamma_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ} {p : ℕ}
    (h : Matches n D g z) (ha : Anchor n D p) : recoveredGamma n D p = g := by
  sorry

theorem edge_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (i : ℕ) (hin : i ≤ n + 1) :
    recoveredEdges n D g i = z i := by
  sorry

theorem anchored_parameters_unique {n : ℕ} {D : Data} {p : ℕ}
    {g₁ g₂ : ℝ} {z₁ z₂ : ℕ → ℝ} (ha : Anchor n D p)
    (hl₁ : Law n g₁ z₁) (h₁ : Matches n D g₁ z₁)
    (hl₂ : Law n g₂ z₂) (h₂ : Matches n D g₂ z₂) :
    g₁ = g₂ ∧ ∀ i, i ≤ n + 1 → z₁ i = z₂ i := by
  sorry

theorem collapsed_fiber_necessary {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (hz : ZeroInterior n D) :
    ell n D 0 < g ∧ g < 1 - rho D (n + 1) ∧
      (∀ i, i ≤ n + 1 → z i = recoveredEdges n D g i) ∧
      (∀ i, 1 ≤ i → i ≤ n → z i = 1) := by
  sorry

theorem pivot_independence {n : ℕ} {D : Data} {p q : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (hp : Anchor n D p) (hqa : Anchor n D q) :
    recoveredGamma n D p = recoveredGamma n D q := by
  sorry

theorem collapsed_interval_nonempty {n : ℕ} {D : Data} (hc : Collapsed n D) :
    ∃ g : ℝ, ell n D 0 < g ∧ g < 1 - rho D (n + 1) := by
  sorry

theorem collapsed_two_distinct_parameters {n : ℕ} {D : Data}
    (hq : Quadratic n D) (hb : Bounds n D) (hc : Collapsed n D) :
    ∃ g₁ g₂ z₁ z₂, g₁ < g₂ ∧ Law n g₁ z₁ ∧ Matches n D g₁ z₁ ∧
      Law n g₂ z₂ ∧ Matches n D g₂ z₂ := by
  sorry

theorem inequalities_are_essential :
    Quadratic 1 inadmissibleData ∧ ¬ ∃ g z, Law 1 g z ∧ Matches 1 inadmissibleData g z := by
  sorry

theorem inadmissible_data_positive :
    (∀ i j k, i < j → j < k → k ≤ 3 → ∀ a, 0 < inadmissibleData.hybrid i j k a) ∧
    (∀ i j k l, i < j → j < k → k < l → l ≤ 3 → ∀ a,
      0 < inadmissibleData.tree i j k l a) := by
  sorry
end CycleCFChallenge
