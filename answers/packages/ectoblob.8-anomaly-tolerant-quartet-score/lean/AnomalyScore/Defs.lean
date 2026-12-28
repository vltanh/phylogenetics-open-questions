import Mathlib

/-!
# Objects in the anomaly-tolerant quartet-score statements

The block below is copied verbatim to the independent Palomar Challenge.  Trees
are finite four-point metrics, with a strict four-point condition on distinct
taxa.  No network coalescent process is defined in this formalization.
-/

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
