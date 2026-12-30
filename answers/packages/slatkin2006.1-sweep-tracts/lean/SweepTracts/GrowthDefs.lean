module

public import SweepTracts.PedigreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-- Local frequency regularity in backward time. A class rare at i
was small throughout the preceding two blocks in backward time. -/
def regularFrequency (B m : ℕ) (r u : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i ≤ B, f i ≤ r → ∀ j ≤ i, i ≤ j + 2*m → f j ≤ u

/-- Active mass and cumulative first mergers in one parental class. -/
def classFlow (B : ℕ) (t r a : ℝ) (f x z : ℕ → ℝ) : Prop :=
  z 0 = 0 ∧ x 0 ≤ f 0 ∧ (∀ i ≤ B, 0 ≤ x i ∧ x i ≤ 1) ∧
  ∀ i < B, z i ≤ z (i+1) ∧
    x (i+1) + z (i+1) ≤ t*x i + (1-t)*f (i+1) + z i ∧
    (r < f (i+1) → z (i+1) ≤ z i + a)

def blockCost (m : ℕ) (t u a : ℝ) : ℝ := t^m + (m+1:ℝ)*u + m*a

variable {A : Type*} [Fintype A] [DecidableEq A]

def bit (g : A → Bool) (c : Bool) (i : A) : ℝ := if g i = c then 1 else 0

def frequency (g : A → Bool) (c : Bool) : ℝ := (∑ i, bit g c i) / Fintype.card A

/-- A retained parental row is uniform within the child's carrier class. -/
def selectedRow (t : ℝ) (g h : A → Bool) (i j : A) : ℝ :=
  t * bit h (g i) j / (∑ x, bit h (g i) x) + (1-t) / Fintype.card A

def compatible (B : ℕ) (g : ℕ → A → Bool) : Prop :=
  (∀ a, g 0 a = true) ∧ ∀ i < B, ∀ a, 0 < ∑ x, bit (g (i+1)) (g i a) x

def trial (t : ℝ) (g : ℕ → A → Bool) (i : ℕ) : A → A → ℝ :=
  selectedRow t (g i) (g (i+1))

/-- One backward step stopped at the first merger. -/
def stopped (P : A → A → ℝ) (f : A → A → ℝ) (x y : A) : ℝ :=
  ∑ i, ∑ j, P x i * P y j * (if i = j then 0 else f i j)

def alive (P : ℕ → A → A → ℝ) (x y : A) : ℕ → (A → A → ℝ) → ℝ
  | 0, f => f x y
  | i+1, f => alive P x y i (stopped (P i) f)

def merged (P : A → A → ℝ) (g : A → Bool) (c : Bool) (x y : A) : ℝ :=
  ∑ i, P x i * P y i * bit g c i

def mergers (P : ℕ → A → A → ℝ) (g : ℕ → A → Bool) (x y : A) (c : Bool) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, alive P x y j (merged (P j) (g (j+1)) c)

def tagged (P : ℕ → A → A → ℝ) (g : ℕ → A → Bool) (x y : A) (c : Bool) (i : ℕ) : ℝ :=
  alive P x y i (fun a _ => bit (g i) c a)

def noneMerge (P : ℕ → A → A → ℝ) (B : ℕ) (x y : A) : ℝ :=
  stayApart ((List.range B).map P) x y

def selectedFailure (t : ℝ) (g : ℕ → A → Bool) (B : ℕ) (x y : A) : ℝ :=
  noneMerge (trial t g) B x y

end SweepTracts
