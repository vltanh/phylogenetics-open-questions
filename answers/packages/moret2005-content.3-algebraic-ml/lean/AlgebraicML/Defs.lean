import Mathlib

open scoped BigOperators

namespace AlgebraicML

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ

noncomputable def evaluate {d : ℕ} (p : Poly d) (x : Point d) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) x p

inductive Region (d : ℕ) where
  | nonnegative (p : Poly d)
  | complement (r : Region d)
  | intersection (r s : Region d)
  | union (r s : Region d)

def Region.contains {d : ℕ} : Region d → Point d → Prop
  | .nonnegative p, x => 0 ≤ evaluate p x
  | .complement r, x => ¬ r.contains x
  | .intersection r s, x => r.contains x ∧ s.contains x
  | .union r s, x => r.contains x ∨ s.contains x

def Region.carrier {d : ℕ} (r : Region d) : Set (Point d) :=
  {x | r.contains x}

noncomputable def likelihood {d s : ℕ} (p : Fin s → Poly d)
    (m : Fin s → ℕ) (x : Point d) : ℝ :=
  ∏ j : Fin s, (evaluate (p j) x) ^ (m j)

noncomputable def logLikelihood {d s : ℕ} (p : Fin s → Poly d)
    (m : Fin s → ℕ) (x : Point d) : ℝ :=
  ∑ j : Fin s, (m j : ℝ) * Real.log (evaluate (p j) x)

def positivePart {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) : Set (Point d) :=
  {x | x ∈ r.carrier ∧ ∀ j, 0 < m j → 0 < evaluate (p j) x}

def Tan {d : ℕ} (K : Set (Point d)) (x v : Point d) : Prop :=
  ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∃ y ∈ K,
      (∑ k : Fin d, (y k - x k - t * v k) ^ 2) < ε^2 * t^2

noncomputable def dirLog {d s : ℕ} (p : Fin s → Poly d)
    (m : Fin s → ℕ) (x v : Point d) : ℝ :=
  deriv (fun t : ℝ => logLikelihood p m (fun k => x k + t * v k)) 0

def stationary {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) : Set (Point d) :=
  {x | x ∈ positivePart r p m ∧
    ∀ v, Tan (positivePart r p m) x v → dirLog p m x v ≤ 0}

def Maximizes {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) (x : Point d) : Prop :=
  x ∈ r.carrier ∧ ∀ y ∈ r.carrier, likelihood p m y ≤ likelihood p m x

end AlgebraicML
