import Mathlib

open scoped BigOperators

namespace ContinuousLikelihood

noncomputable section

abbrev Law (Ω : Type*) := Ω → ℝ

def ProbabilityLaw {Ω : Type*} [Fintype Ω] (p : Law Ω) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def tv {Ω : Type*} [Fintype Ω] (p q : Law Ω) : ℝ :=
  (∑ x, |p x - q x|) / 2

def affinity {Ω : Type*} [Fintype Ω] (p q : Law Ω) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

def roundRow {r : ℕ} (m : ℕ) (p : Law (Fin r)) : Law (Fin r) :=
  fun i => ((⌈(m : ℝ) * p i⌉ : ℤ) : ℝ) / ∑ j, ((⌈(m : ℝ) * p j⌉ : ℤ) : ℝ)

def likelihood {Ω : Type*} {k : ℕ} (p : Law Ω) (x : Fin k → Ω) : ℝ :=
  ∏ i, p (x i)

def independentMass {Ω : Type*} [Fintype Ω] {k : ℕ} (p : Law Ω)
    (E : Set (Fin k → Ω)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x ∈ E), likelihood p x

def Competitive {Ω : Type*} {k : ℕ} (p : Law Ω) (wrong : Set (Law Ω))
    (b : ℝ) : Set (Fin k → Ω) :=
  {x | ∃ q ∈ wrong, Real.exp (-(k : ℝ) * b) * likelihood p x ≤ likelihood q x}

def CompetitiveSup {Ω : Type*} {k : ℕ} (p : Law Ω) (wrong : Set (Law Ω))
    (b : ℝ) : Set (Fin k → Ω) :=
  {x | wrong.Nonempty ∧ Real.exp (-(k : ℝ) * b) * likelihood p x ≤
    sSup (Set.range fun q : wrong => likelihood q.1 x)}

def Envelope {Ω : Type*} (c : ℝ) (wrong : Set (Law Ω))
    (grid : Finset (Law Ω)) : Prop :=
  ∀ q ∈ wrong, ∃ q' ∈ grid, ∀ x, q x ≤ Real.exp c * q' x

def ProbabilityMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∑ i, ∑ j, A i j = 1

end

end ContinuousLikelihood
