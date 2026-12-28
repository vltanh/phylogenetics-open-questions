import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge.
The project uses finite probability arrays, so no measure-theoretic convention
about zero densities is hidden in a logarithm. Candidates below are positive;
empirical probabilities may be zero, with `0 * Real.log 0 = 0`.
-/

open scoped BigOperators

namespace GTRGaps

def IsProbability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsPositiveProbability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 < p a) ∧ ∑ a, p a = 1

noncomputable def divergence {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a, p a * (Real.log (p a) - Real.log (q a))

noncomputable def score {C : Type*} [Fintype C] {A : C → Type*}
    [∀ c, Fintype (A c)] (k : C → ℝ) (r p : ∀ c, A c → ℝ) : ℝ :=
  ∑ c, k c * ∑ a, r c a * Real.log (p c a)

noncomputable def regret {C : Type*} [Fintype C] {A : C → Type*}
    [∀ c, Fintype (A c)] (k : C → ℝ) (r p : ∀ c, A c → ℝ) : ℝ :=
  ∑ c, k c * divergence (r c) (p c)

noncomputable def mean {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * X ω

noncomputable def histogram {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] (sample : I → A) (a : A) : ℝ :=
  (∑ i, if sample i = a then (1 : ℝ) else 0) / Fintype.card I

noncomputable def spectral {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (a : A → ℝ) : Matrix A A ℝ :=
  U * Matrix.diagonal a * U.transpose

noncomputable def spectralExp {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (a : A → ℝ) : Matrix A A ℝ :=
  spectral U (fun i ↦ Real.exp (a i))

def Orthonormal {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) : Prop := U.transpose * U = 1 ∧ U * U.transpose = 1

noncomputable def weightedTrace {A : Type*} [Fintype A]
    (π : A → ℝ) (S : Matrix A A ℝ) : ℝ := ∑ i, π i * S i i

noncomputable def symmetrize {A : Type*} (π : A → ℝ)
    (P : Matrix A A ℝ) : Matrix A A ℝ :=
  fun i j ↦ P i j / (Real.sqrt (π i) * Real.sqrt (π j))

noncomputable def generator {A : Type*} (π : A → ℝ)
    (S : Matrix A A ℝ) : Matrix A A ℝ :=
  fun i j ↦ S i j * Real.sqrt (π j) / Real.sqrt (π i)

end GTRGaps
