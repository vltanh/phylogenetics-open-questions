import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace MatrixTraining
noncomputable section
open Classical

structure Atom (I : Type) where
  rate : ℝ
  pattern : I → ℝ

def Distribution {A : Type} [Fintype A] (w : A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

def RateOne {A I : Type} [Fintype A] (bank : A → Atom I) (w : A → ℝ) : Prop :=
  Distribution w ∧ ∑ a, w a * (bank a).rate = 1

def mixture {A I : Type} [Fintype A] (bank : A → Atom I) (w : A → ℝ) (i : I) : ℝ :=
  ∑ a, w a * (bank a).pattern i

def segment {I : Type} (left right : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  t * left i + (1 - t) * right i

def balancedWeight (r₁ r₂ : ℝ) : ℝ :=
  (r₂ - 1) / (r₂ - r₁)

def BalancedBundle {A I : Type} (bank : A → Atom I) (u : I → ℝ) : Prop :=
  (∃ a, (bank a).rate = 1 ∧ u = (bank a).pattern) ∨
  ∃ a b, (bank a).rate < 1 ∧ 1 < (bank b).rate ∧
    u = segment (bank a).pattern (bank b).pattern (balancedWeight (bank a).rate (bank b).rate)

def UnitPair {A I : Type} (bank : A → Atom I) (u : I → ℝ) : Prop :=
  ∃ a b, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    (bank a).rate = 1 ∧ (bank b).rate = 1 ∧
    u = segment (bank a).pattern (bank b).pattern t

def logLikelihood {I : Type} [Fintype I] (counts : I → ℕ) (p : I → ℝ) : ℝ :=
  ∑ i, (counts i : ℝ) * Real.log (p i)

def likelihood {I : Type} [Fintype I] (counts : I → ℕ) (p : I → ℝ) : ℝ :=
  ∏ i, p i ^ counts i

def siteCount {I : Type} [Fintype I] (counts : I → ℕ) : ℕ :=
  ∑ i, counts i

def massScore {I : Type} [Fintype I] (counts : I → ℕ) (z u : I → ℝ) : ℝ :=
  ∑ i, (counts i : ℝ) * u i / z i

def FluxShape {d : ℕ} (f : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j ∧ f i j = f j i) ∧ (∀ i, f i i = 0) ∧
    (∑ i, ∑ j, f i j) = 2

def FluxGenerator {d : ℕ} (r : ℝ) (pi : Fin d → ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if i = j then -(∑ k ∈ Finset.univ.erase i, r * f i k / (2 * pi i))
    else r * f i j / (2 * pi i)

def Generator {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

def EntryTransition {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  NormedSpace.exp (t • Q)

def PoissonPartial (x : ℝ) (J : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (J + 1), x ^ k / (k.factorial : ℝ)

def PoissonRemainder (x : ℝ) (J : ℕ) : ℝ :=
  (x ^ (J + 1) / ((J + 1).factorial : ℝ)) / (1 - x / (J + 2 : ℕ))

def MatrixPartial {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) (J : ℕ)
    (i j : Fin d) : ℝ :=
  ∑ k ∈ Finset.range (J + 1), x ^ k / (k.factorial : ℝ) * (P ^ k) i j

inductive SiteTree (d : ℕ) where
  | observe (state : Option (Fin d))
  | edge (time : ℝ) (child : SiteTree d)
  | independent (left right : SiteTree d)

def NonnegativeTree {d : ℕ} : SiteTree d → Prop
  | .observe _ => True
  | .edge t child => 0 ≤ t ∧ NonnegativeTree child
  | .independent left right => NonnegativeTree left ∧ NonnegativeTree right

def TotalTime {d : ℕ} : SiteTree d → ℝ
  | .observe _ => 0
  | .edge t child => t + TotalTime child
  | .independent left right => TotalTime left + TotalTime right

def Conditional {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : SiteTree d → Fin d → ℝ
  | .observe x, i => if x = none ∨ x = some i then 1 else 0
  | .edge t child, i => ∑ j, EntryTransition Q t i j * Conditional Q child j
  | .independent left right, i => Conditional Q left i * Conditional Q right i

def PatternProbability {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (pi : Fin d → ℝ) (tree : SiteTree d) : ℝ :=
  ∑ i, pi i * Conditional Q tree i

end
end MatrixTraining
