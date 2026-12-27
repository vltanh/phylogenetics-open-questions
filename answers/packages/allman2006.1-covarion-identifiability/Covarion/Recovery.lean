import Covarion.Emission
import Covarion.Classes
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Entrywise positivity of the CTMC transition matrix and recovery of the
class labels from a pendant factor in common generator coordinates. -/
namespace Covarion
open Matrix
open scoped BigOperators

variable {H : Type*} [Fintype H] [DecidableEq H]

private theorem nonneg_power (A : Matrix H H ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hA k j))

/-- Adding a scalar diagonal to an irreducible generator gives a nonnegative
matrix in which some power reaches every ordered pair. These are finite-state
conditions on the generator, independent of time. -/
theorem positive_flow_of_shift (Q A : Matrix H H ℝ) (shift : ℝ)
    (eq : Q = A + (-shift) • (1 : Matrix H H ℝ)) (hA : ∀ i j, 0 ≤ A i j)
    (reach : ∀ i j, ∃ n : ℕ, 0 < (A ^ n) i j) (t : ℝ) (ht : 0 < t) (i j : H) :
    0 < flow Q t i j := by
  letI : NormedRing (Matrix H H ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix H H ℝ) := Matrix.linftyOpNormedAlgebra
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have he : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) * (A ^ n) i j)
      (flow A t i j) := by
    have h := Pi.hasSum.mp (Pi.hasSum.mp hs i) j
    simpa only [flow, smul_pow, Matrix.smul_apply, smul_eq_mul, mul_assoc] using h
  obtain ⟨n, hn⟩ := reach i j
  have gp : 0 < flow A t i j := by
    rw [← he.tsum_eq]
    exact he.summable.tsum_pos (fun b => mul_nonneg (by positivity) (nonneg_power A hA b i j))
      n (mul_pos (by positivity) hn)
  let a := t * -shift
  have split : t • Q = t • A + algebraMap ℝ (Matrix H H ℝ) a := by
    rw [eq, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one]
  unfold flow
  rw [split, Matrix.exp_add_of_commute ℝ _ _ (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) gp

variable {C B : Type*} [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]
  [Nonempty C] [Nontrivial B]

/-- In the common hidden coordinates delivered by endpoint recovery, compare
a covarion labeling with an arbitrary competing labeling. Generator support,
a single pendant observation, and finite irreducibility witnesses force the
pendant length and a single global class permutation. -/
theorem recover_class_labels (Q A : Matrix (C × B) (C × B) ℝ) (shift : ℝ)
    (eq : Q = A + (-shift) • (1 : Matrix (C × B) (C × B) ℝ))
    (nonneg : ∀ i j, 0 ≤ A i j) (reach : ∀ i j, ∃ n : ℕ, 0 < (A ^ n) i j)
    (p : C × B ≃ C × B) (active : C → Prop)
    (oneOff : ∀ i j, ¬ active i → ¬ active j → i = j)
    (within : ∀ i, active i → ∀ a b : B, a ≠ b → Q (i,a) (i,b) ≠ 0)
    (allowed : ∀ u v, Q u v ≠ 0 → (p u).1 = (p v).1 ∨ (p u).2 = (p v).2)
    (s t : ℝ)
    (obs : flow Q s * emission Prod.snd = flow Q t * emission (fun h => (p h).2)) :
    s = t ∧ ∃ σ : C ≃ C, ∀ i b, p (i,b) = (σ i,b) := by
  have onto : Function.Surjective (Prod.snd : C × B → B) :=
    fun b => ⟨(Classical.choice ‹Nonempty C›,b), rfl⟩
  obtain ⟨st, eb⟩ := time_and_emission Q (positive_flow_of_shift Q A shift eq nonneg reach)
    onto (onto.comp p.surjective) obs
  have base (i : C) (b : B) : (p (i,b)).2 = b := (congrFun eb (i,b)).symm
  refine ⟨st, class_permutation p base active oneOff ?_⟩
  intro i hi a b hab
  apply (allowed _ _ (within i hi a b hab)).resolve_right
  simpa only [base] using hab

end Covarion
