import Mathlib

open scoped BigOperators

namespace NonnegativeOLS

def dot {P : Type*} [Fintype P] (r v : P → ℝ) : ℝ := ∑ p, r p * v p
def loss {P : Type*} [Fintype P] (r : P → ℝ) : ℝ := ∑ p, (r p)^2
def lin {E P : Type*} [Fintype E] (A : E → P → ℝ) (w : E → ℝ) : P → ℝ :=
  fun p => ∑ e, w e * A e p
def residual {E P : Type*} [Fintype E] (A : E → P → ℝ)
    (w : E → ℝ) (d : P → ℝ) : P → ℝ := fun p => lin A w p - d p
def score {E P : Type*} [Fintype E] [Fintype P] (A : E → P → ℝ)
    (w : E → ℝ) (d : P → ℝ) : ℝ := loss (residual A w d)

def LocalRay {P : Type*} [Fintype P] (r v : P → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ →
    loss r ≤ loss (fun p => r p + t * v p)

def Free {P : Type*} [Fintype P] (r v : P → ℝ) : Prop :=
  LocalRay r v ∧ LocalRay r (fun p => -v p)

/-- The zero-row residual matrix and two-block directional inequalities
    obtained at a contracted multifurcation. -/
def BlockCertificate {P : Type*} [Fintype P] (r v : P → ℝ) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Fin k → ℝ) (side : Fin k → Bool),
    (∀ i, C i i = 0) ∧
    (∀ i, (∑ j, C i j) = 0) ∧
    (∀ i j, i ≠ j → 0 ≤ (∑ l, C i l) + (∑ l, C j l) - 2*C i j) ∧
    dot r v = ∑ i, ∑ j, if side i = true ∧ side j = false then C i j else 0

def Feasible {S E : Type*} (pendant : S → E → Prop) (t : S) (w : E → ℝ) : Prop :=
  ∀ e, ¬ pendant t e → 0 ≤ w e

def Best {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (t : S) (w : E → ℝ) : Prop :=
  ∀ (s : S) (z : E → ℝ), Feasible pendant s z →
    score (A t) w d ≤ score (A s) z d

/-- Explicit interface for the graph-to-matrix part of the manuscript.
    All binary topologies have the same number of edges. -/
def Refined {S E P : Type*} [Fintype E] [Fintype P]
    (A : S → E → P → ℝ) (pendant : S → E → Prop) (d : P → ℝ)
    (t : S) (w : E → ℝ) (s : S) (v : E → ℝ) : Prop :=
  Feasible pendant s v ∧ lin (A t) w = lin (A s) v ∧
  (∀ e, Free (residual (A s) v d) (A s e) ∨
      BlockCertificate (residual (A s) v d) (A s e)) ∧
  (∀ e, pendant s e →
    (∀ f, dot (residual (A s) v d) (A s f) = 0) →
    ∃ (a b c : ℝ), c ≤ a+b ∧ 2*v e = a+b-c)

def loss3 (x y z : ℝ) : ℝ :=
  (x+y-1)^2 + (x+z-1)^2 + (y+z-3)^2

def FourPoint (x y z : ℝ) : Prop :=
  (x=y ∧ z≤x) ∨ (x=z ∧ y≤x) ∨ (y=z ∧ x≤y)

end NonnegativeOLS
