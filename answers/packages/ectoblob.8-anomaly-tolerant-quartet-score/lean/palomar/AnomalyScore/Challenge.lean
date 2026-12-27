import Mathlib

/-! Standalone statements; deliberate placeholders are confined to this file. -/

-- BEGIN SHARED DEFINITIONS
namespace AnomalyScore

open scoped BigOperators

attribute [local instance] Classical.propDecidable

def Distinct4 {X : Type*} (w x y z : X) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

def Resolved (s t u : ℝ) : Prop :=
  (s < t ∧ t = u) ∨ (t < s ∧ s = u) ∨ (u < s ∧ s = t)

/-- A concrete, fully resolved finite tree-metric encoding.  The standard
Buneman representation theorem is background, not an axiom of this type. -/
structure IsTreeMetric {X : Type*} (d : X → X → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  resolved : ∀ w x y z, Distinct4 w x y z →
    Resolved (d w x + d y z) (d w y + d x z) (d w z + d x y)

inductive Resolution where
  | first
  | second
  | third
  deriving DecidableEq, Fintype

noncomputable def choose (s t : ℝ) : Resolution :=
  if s < t then .first else if t < s then .second else .third

/-- On a resolved tree metric the smallest of the three pair sums identifies
the displayed quartet.  The third sum is unnecessary for this selector. -/
noncomputable def topology {X : Type*} (d : X → X → ℝ) (w x y z : X) : Resolution :=
  choose (d w x + d y z) (d w y + d x z)

/-- Literal gluing of the restrictions to `A ∪ {b}` and `B ∪ {a}` through an
extra edge of length one.  The two proxy leaves are suppressed after gluing. -/
def graftDist {A B : Type*} (d : A ⊕ B → A ⊕ B → ℝ) (a : A) (b : B) :
    A ⊕ B → A ⊕ B → ℝ
  | .inl x, .inl y => d (.inl x) (.inl y)
  | .inr x, .inr y => d (.inr x) (.inr y)
  | .inl x, .inr y => d (.inl x) (.inr b) + 1 + d (.inl a) (.inr y)
  | .inr x, .inl y => d (.inl y) (.inr b) + 1 + d (.inl a) (.inr x)

/-- The five disjoint classes of quartets with respect to a fixed bipartition.
The `left`/`right` scores do not depend on the singleton across the split:
this is the explicit singleton-replacement hypothesis of the main theorem.
Ordered embeddings are normalized by 24, 6, and 4 below. -/
structure BridgeWeights (A B : Type*) where
  insideA : (Fin 4 ↪ A) → Resolution → ℝ
  insideB : (Fin 4 ↪ B) → Resolution → ℝ
  left : (Fin 3 ↪ A) → Resolution → ℝ
  right : (Fin 3 ↪ B) → Resolution → ℝ
  cross : (Fin 2 ↪ A) → (Fin 2 ↪ B) → Resolution → ℝ

noncomputable def insideScore {A B : Type*} [Fintype A] [Fintype B]
    (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ) : ℝ :=
  (∑ q : Fin 4 ↪ A, W.insideA q
    (topology d (.inl (q 0)) (.inl (q 1)) (.inl (q 2)) (.inl (q 3)))) / 24 +
  (∑ q : Fin 4 ↪ B, W.insideB q
    (topology d (.inr (q 0)) (.inr (q 1)) (.inr (q 2)) (.inr (q 3)))) / 24

noncomputable def leftScore {A B : Type*} [Fintype A]
    (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ) (b : B) : ℝ :=
  (∑ q : Fin 3 ↪ A, W.left q
    (topology d (.inl (q 0)) (.inl (q 1)) (.inl (q 2)) (.inr b))) / 6

noncomputable def rightScore {A B : Type*} [Fintype B]
    (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ) (a : A) : ℝ :=
  (∑ q : Fin 3 ↪ B, W.right q
    (topology d (.inr (q 0)) (.inr (q 1)) (.inr (q 2)) (.inl a))) / 6

noncomputable def crossScore {A B : Type*} [Fintype A] [Fintype B]
    (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ) : ℝ :=
  (∑ q : Fin 2 ↪ A, ∑ r : Fin 2 ↪ B, W.cross q r
    (topology d (.inl (q 0)) (.inl (q 1)) (.inr (r 0)) (.inr (r 1)))) / 4

noncomputable def crossMaximum {A B : Type*} [Fintype A] [Fintype B]
    (W : BridgeWeights A B) : ℝ :=
  (∑ q : Fin 2 ↪ A, ∑ r : Fin 2 ↪ B, W.cross q r .first) / 4

noncomputable def score {A B : Type*} [Fintype A] [Fintype B]
    (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ) : ℝ :=
  insideScore W d + (∑ b, leftScore W d b) + (∑ a, rightScore W d a) + crossScore W d

def CrossDominant {A B : Type*} (W : BridgeWeights A B) : Prop :=
  ∀ q r, W.cross q r .second < W.cross q r .first ∧
    W.cross q r .third < W.cross q r .first

def DisplaysBridge {A B : Type*} (d : A ⊕ B → A ⊕ B → ℝ) : Prop :=
  ∀ (q : Fin 2 ↪ A) (r : Fin 2 ↪ B),
    topology d (.inl (q 0)) (.inl (q 1)) (.inr (r 0)) (.inr (r 1)) = .first

def centeredSquare (p : ℝ) : ℝ := (3 * p - 1) ^ 2

def quadratic (A B C x : ℝ) : ℝ := A * x ^ 2 + B * x + C

def UniversalCut (f : ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → p + 2 * q = 1 → p ≠ q → f q < f p

noncomputable def unbiasedCountScore (m k : ℝ) : ℝ :=
  9 * k * (k - 1) / (m * (m - 1)) - 6 * k / m + 1

def integerCountScore (m k : ℝ) : ℝ := 3 * k ^ 2 - (2 * m + 1) * k

end AnomalyScore
-- END SHARED DEFINITIONS

namespace AnomalyScoreChallenge

open AnomalyScore
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]
attribute [local instance] Classical.propDecidable

theorem centered_square_gap {p q : ℝ} (h : p + 2 * q = 1) :
    centeredSquare p - centeredSquare q = 3 * (p - q) ^ 2 := by
  sorry

theorem quadratic_characterization (A B C : ℝ) :
    UniversalCut (quadratic A B C) ↔ 0 < A ∧ B = -(2 / 3 : ℝ) * A := by
  sorry

theorem graft_isTreeMetric {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a : A) (b : B) : IsTreeMetric (graftDist d a b) := by
  sorry

theorem graft_sum_identity (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) :
    (∑ a : A, ∑ b : B, score W (graftDist d a b)) =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        (score W d + crossMaximum W - crossScore W d) := by
  sorry

theorem exists_graft_ge_gain [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d) :
    ∃ a : A, ∃ b : B, score W d + crossMaximum W - crossScore W d ≤
      score W (graftDist d a b) := by
  sorry

theorem optimizer_contains_bridge [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) (hW : CrossDominant W)
    {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (hmax : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e → score W e ≤ score W d) :
    DisplaysBridge d := by
  sorry

theorem approximate_optimizer_deficit [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (empirical : (A ⊕ B → A ⊕ B → ℝ) → ℝ) (E η : ℝ)
    (herr : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      |empirical e - score W e| ≤ E)
    (hfit : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      empirical e ≤ empirical d + η) :
    crossMaximum W - crossScore W d ≤ 2 * E + η := by
  sorry

theorem centered_square_lipschitz {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |centeredSquare p - centeredSquare q| ≤ 12 * |p - q| := by
  sorry

theorem unbiased_integer_identity {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k = 3 * integerCountScore m k / (m * (m - 1)) + 1 := by
  sorry

theorem unbiased_plugin_difference {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k - centeredSquare (k / m) =
      -9 * (k / m) * (1 - k / m) / (m - 1) := by
  sorry

theorem ordered_pair_count_identity (m k : ℝ) :
    4 * k * (k - 1) - 4 * k * (m - k) + (m - k) * (m - k - 1) =
      9 * k * (k - 1) - 6 * k * (m - 1) + m * (m - 1) := by
  sorry

theorem independent_pair_kernel (p : ℝ) :
    4 * p ^ 2 - 4 * p * (1 - p) + (1 - p) ^ 2 = centeredSquare p := by
  sorry

end AnomalyScoreChallenge
