module
public import CladeIdeal.Kernel
public import CladeIdeal.PseudoDefs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Polynomial.Basic

/-! Affine clade coordinates and the global cubic inverse for the pseudocaterpillar. -/
@[expose] public section
namespace CladeIdeal.Pseudo
open MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem cladeParam_factor : cladeParam = normalParam.comp linearMap := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [cladeParam, normalParam, linearMap, probabilities,
    normalCoordinates, linearClades] <;>
    change (_ : MvPolynomial (Fin 3) ℚ) = _ <;> polynomial

theorem coordinate_section : linearMap.comp coordinateMap = AlgHom.id ℚ P10 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [linearMap, coordinateMap, linearClades, affineCoordinates] <;>
    change (_ : MvPolynomial (Fin 10) ℚ) = _ <;> polynomial

/-- The cubic identity is unconditional, including x = y and nonphysical parameters. -/
theorem inverse_z : normalParam zPolynomial = X 2 := by
  simp [normalParam, zPolynomial, normalCoordinates]
  change (_ : MvPolynomial (Fin 3) ℚ) = _
  polynomial

theorem inverse_x : normalParam xPolynomial = X 0 := by
  simp only [xPolynomial, map_mul, map_add, map_sub, inverse_z]
  simp [normalParam, normalCoordinates]
  change (_ : MvPolynomial (Fin 3) ℚ) = _
  polynomial

theorem inverse_y : normalParam yPolynomial = X 1 := by
  simp only [yPolynomial, map_mul, map_add, map_sub, inverse_z]
  simp [normalParam, normalCoordinates]
  change (_ : MvPolynomial (Fin 3) ℚ) = _
  polynomial

theorem parameter_section : normalParam.comp parameterSection = AlgHom.id ℚ P3 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [parameterSection, inverse_x, inverse_y, inverse_z]

theorem chart_unchart : chart.comp unchart = AlgHom.id ℚ P10 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [chart, unchart, inverseG, zPolynomial] <;>
    change (_ : MvPolynomial (Fin 10) ℚ) = _ <;> polynomial

theorem unchart_chart : unchart.comp chart = AlgHom.id ℚ P10 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [chart, unchart, inverseG, zPolynomial] <;>
    change (_ : MvPolynomial (Fin 10) ℚ) = _ <;> polynomial

theorem normalParam_chart : normalParam.comp chart = graphParam := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [chart, graphParam, graphCoordinates, inverse_z] <;>
    simp [normalParam, normalCoordinates] <;>
    change (_ : MvPolynomial (Fin 3) ℚ) = _ <;> polynomial

theorem clade_coordinate_param : cladeParam.comp coordinateMap = normalParam := by
  rw [cladeParam_factor, AlgHom.comp_assoc, coordinate_section]
  rfl

/-- The three survival parameters are polynomial functions of the 25 clade marginals. -/
theorem clade_parameter_section :
    cladeParam.comp (coordinateMap.comp parameterSection) = AlgHom.id ℚ P3 := by
  rw [← AlgHom.comp_assoc, clade_coordinate_param, parameter_section]

end
end CladeIdeal.Pseudo
