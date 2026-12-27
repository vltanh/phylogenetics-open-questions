module
public import VariableCovarion.Results
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

public noncomputable section

open scoped Matrix Matrix.Norms.Operator
open Matrix

namespace VariableCovarion

variable {H A : Type} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]

theorem hidden_exponential_projection (tau : ℝ) (s : RM H) (d : H → ℝ) (r : RM A)
    (hr : generator r) :
    NormedSpace.exp (tau • jointGenerator s d r) * forgetSymbol =
      (forgetSymbol : Matrix (H × A) H ℝ) * NormedSpace.exp (tau • s) := by
  let P : Matrix (H × A) H ℝ := forgetSymbol
  let left : RM (H × A) →L[ℝ] Matrix (H × A) H ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * P
        map_add' := fun M N => Matrix.add_mul M N P
        map_smul' := fun c M => Matrix.smul_mul c M P }
  let right : RM H →L[ℝ] Matrix (H × A) H ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => P * M
        map_add' := fun M N => Matrix.mul_add P M N
        map_smul' := fun c M => Matrix.mul_smul P c M }
  change left (NormedSpace.exp (tau • jointGenerator s d r)) =
    right (NormedSpace.exp (tau • s))
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  rw [left.map_tsum (NormedSpace.expSeries_summable' _),
    right.map_tsum (NormedSpace.expSeries_summable' _)]
  apply tsum_congr
  intro n
  rw [map_smul, map_smul]
  congr 1
  change (tau • jointGenerator s d r) ^ n * P = P * (tau • s) ^ n
  rw [smul_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul, hidden_power_projection s d r hr]

end VariableCovarion
