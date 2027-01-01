module

public import CasterGTR.Internal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Instances.Matrix

/-! # Matrix ratios for rate calibration -/

@[expose] public noncomputable section

open Filter Topology Phylogenetics

namespace CasterGTR.Calibration

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Q M A B C : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f p a b' c : α → ℝ}

/-- A nonzero generator has a decaying mode in every eigenbasis. -/
theorem exists_rate_pos (hQ : IsRateMatrix Q) (hQ0 : Q ≠ 0)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) : ∃ i, 0 < f i := by
  by_contra! h
  apply hQ0
  apply Matrix.toLin'.injective
  rw [map_zero]
  refine b.ext fun i => ?_
  have hi := (h i).antisymm (decay_nonneg hQ hm i)
  funext j
  change ∑ k, Q j k * b i k = 0
  rw [hm i j, hi, neg_zero, zero_mul]

omit [DecidableEq α] in
/-- The matrix scales each basis vector by its designated factor. -/
def scales (b : Module.Basis α ℝ (α → ℝ)) (M : Matrix α α ℝ) (p : α → ℝ) : Prop :=
  ∀ i, M.mulVec (b i) = p i • b i

private theorem scales_diagonal (hM : scales b M p) :
    LinearMap.toMatrix b b M.toLin' = Matrix.diagonal p := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hM j]
  by_cases hij : i = j <;> simp [hij]

/-- Positive factors give a nonzero determinant. -/
theorem scales_unit (hM : scales b M p) (hp : ∀ i, 0 < p i) : IsUnit M.det := by
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, scales_diagonal hM,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne'

private theorem scales_inv (hM : scales b M p) (hp : ∀ i, 0 < p i) :
    scales b M⁻¹ (fun i => (p i)⁻¹) := by
  intro i
  have he := congrArg M⁻¹.mulVec (hM i)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (scales_unit hM hp),
    Matrix.one_mulVec, Matrix.mulVec_smul] at he
  exact (inv_smul_smul₀ (hp i).ne' _).symm.trans (congrArg ((p i)⁻¹ • ·) he.symm)

/-- The calibration statistic formed from the observed matrices. -/
def ratio (A B C : Matrix α α ℝ) : ℝ := (A⁻¹ * B * C⁻¹).trace

/-- In a common eigenbasis, the trace sums the ratios of the mode factors. Paper `lem:matrix`. -/
theorem ratio_eq (hA : scales b A a) (hB : scales b B b') (hC : scales b C c)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ratio A B C = ∑ i, b' i / (a i * c i) := by
  have hs : scales b (A⁻¹ * B * C⁻¹) (fun i => b' i / (a i * c i)) := by
    intro i
    simp only [← Matrix.mulVec_mulVec, scales_inv hC hc i, Matrix.mulVec_smul,
      hB i, scales_inv hA ha i, smul_smul, div_eq_mul_inv, mul_inv_rev]
    congr 1
    ac_rfl
  rw [ratio, ← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℝ b,
    scales_diagonal hs, Matrix.trace_diagonal]

/-- Entrywise convergence suffices when the limiting outer matrices are invertible. -/
theorem ratio_tendsto {A' B' C' : ℕ → Matrix α α ℝ}
    (hA : ∀ i j, Tendsto (fun n => A' n i j) atTop (𝓝 (A i j)))
    (hB : ∀ i j, Tendsto (fun n => B' n i j) atTop (𝓝 (B i j)))
    (hC : ∀ i j, Tendsto (fun n => C' n i j) atTop (𝓝 (C i j)))
    (huA : IsUnit A.det) (huC : IsUnit C.det) :
    Tendsto (fun n => ratio (A' n) (B' n) (C' n)) atTop (𝓝 (ratio A B C)) := by
  have entrywise {X : Matrix α α ℝ} {X' : ℕ → Matrix α α ℝ}
      (h : ∀ i j, Tendsto (fun n => X' n i j) atTop (𝓝 (X i j))) :
      Tendsto X' atTop (𝓝 X) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  have invAt {X : Matrix α α ℝ} (hu : IsUnit X.det) : ContinuousAt Inv.inv X := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  have hprod := (((invAt huA).tendsto.comp (entrywise hA)).mul (entrywise hB)).mul
    ((invAt huC).tendsto.comp (entrywise hC))
  have htrace : Continuous (Matrix.trace : Matrix α α ℝ → ℝ) := continuous_id.matrix_trace
  exact htrace.continuousAt.tendsto.comp hprod

end CasterGTR.Calibration
