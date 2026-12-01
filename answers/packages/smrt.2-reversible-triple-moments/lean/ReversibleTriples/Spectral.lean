module

public import ReversibleTriples.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ReversibleTriples

open scoped BigOperators

/-- Detailed balance moves an eigenfunction across an internal edge. -/
theorem pull_eigenfunction {S : Type*} [Fintype S]
    (π k : S → ℝ) (K : S → S → ℝ) (e : ℝ)
    (balance : ∀ x y, π x * K x y = π y * K y x)
    (eigen : ∀ x, kernelAction K k x = e * k x) (y : S) :
    (∑ x, π x * K x y * k x) = π y * e * k y := by
  calc
    _ = ∑ x, π y * (K y x * k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [balance x y]
      ring
    _ = π y * kernelAction K k y := by
      simp only [kernelAction, Finset.mul_sum]
    _ = _ := by rw [eigen y]; ring

/-- Lemma 2.2: the finite-state gene-tree moment factors into four
eigenvalues and one stationary triple coefficient. -/
theorem geneMoment_factor {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (ea eb ec ee : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = ea * f u)
    (hB : ∀ u, kernelAction B g u = eb * g u)
    (hC : ∀ u, kernelAction C k u = ec * k u)
    (hK : ∀ u, kernelAction K k u = ee * k u) :
    geneMoment π K A B C f g k =
      ea * eb * ec * ee * tripleCoefficient π f g k := by
  unfold geneMoment
  simp_rw [hA, hB, hC]
  calc
    _ = ∑ v, (ea * eb * ec * f v * g v) *
        (∑ u, π u * K u v * k u) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, (ea * eb * ec * f v * g v) * (π v * ee * k v) := by
      simp_rw [pull_eigenfunction π k K ee balance hK]
    _ = ea * eb * ec * ee * tripleCoefficient π f g k := by
      unfold tripleCoefficient
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- The spectral form of Lemma 2.2, at arbitrary pendant and internal exposures. -/
theorem geneMoment_spectral {S : Type*} [Fintype S]
    (π f g k : S → ℝ) (K A B C : S → S → ℝ) (α β γ ε x y z : ℝ)
    (balance : ∀ u v, π u * K u v = π v * K v u)
    (hA : ∀ u, kernelAction A f u = Real.exp (-x * α) * f u)
    (hB : ∀ u, kernelAction B g u = Real.exp (-y * β) * g u)
    (hC : ∀ u, kernelAction C k u = Real.exp (-z * γ) * k u)
    (hK : ∀ u, kernelAction K k u = Real.exp (-z * ε) * k u) :
    geneMoment π K A B C f g k =
      tripleCoefficient π f g k * Real.exp (-(x * α + y * β + z * (γ + ε))) := by
  rw [geneMoment_factor π f g k K A B C
    (Real.exp (-x * α)) (Real.exp (-y * β)) (Real.exp (-z * γ))
    (Real.exp (-z * ε)) balance hA hB hC hK]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have hexp : -x * α + -y * β + -z * γ + -z * ε =
      -(x * α + y * β + z * (γ + ε)) := by ring
  rw [hexp]
  ring

/-- One-coordinate inversion, with completeness stated as an explicit finite sum. -/
theorem synthesise_analyse {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S]
    (φ ψ : I → S → ℝ)
    (complete : ∀ x y, (∑ i, ψ i x * φ i y) = if x = y then 1 else 0)
    (f : S → ℝ) (x : S) : synthesise ψ (analyse φ f) x = f x := by
  unfold synthesise analyse
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (∑ i, ψ i x * φ i y) * f y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = f x := by simp_rw [complete]; simp

/-- Theorem 3.2: all site-pattern probabilities are recovered from all
spectral moments by tensor-product inversion. -/
theorem triple_inversion {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S]
    (φ ψ : I → S → ℝ)
    (complete : ∀ x y, (∑ i, ψ i x * φ i y) = if x = y then 1 else 0)
    (p : S → S → S → ℝ) (a b c : S) :
    synthesiseTriple ψ (analyseTriple φ p) a b c = p a b c := by
  unfold synthesiseTriple analyseTriple
  simp_rw [synthesise_analyse φ ψ complete]

end ReversibleTriples

end
