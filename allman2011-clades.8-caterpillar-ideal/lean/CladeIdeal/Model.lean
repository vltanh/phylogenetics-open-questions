module
public import CladeIdeal.Kernel
public import CladeIdeal.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Polynomial.Basic

/-! Exact five-taxon caterpillar clade coordinates. Taxa are A,B,C,D,E;
the species tree is ((((A,B):t₁,C):t₂,D):t₃,E). -/
@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cladeParam_factor : cladeParam = normalParam.comp linearMap := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [cladeParam, normalParam, linearMap, probabilities,
    monomials, linearClades] <;>
    change (_ : MvPolynomial (Fin 3) ℚ) = _ <;> polynomial

theorem coordinate_section : linearMap.comp coordinateMap = AlgHom.id ℚ P12 := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [linearMap, coordinateMap, linearClades, affineCoordinates] <;>
    change (_ : MvPolynomial (Fin 12) ℚ) = _ <;> polynomial

end
end CladeIdeal
