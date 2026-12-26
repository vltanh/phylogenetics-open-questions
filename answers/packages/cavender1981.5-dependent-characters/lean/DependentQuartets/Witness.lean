module
public import DependentQuartets.Patterns
public import DependentQuartets.FiniteLaw
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem witness_masses_concrete (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) :
    eventMass (witnessLaw mode q) wrong=q ∧
    eventMass (witnessLaw mode q) (fun x => decide (evidence x = .truth ∨ evidence x = .wrongB))=0 ∧
    (∑ x : Pattern, witnessLaw mode q x)=1 := by
  have q1 : 1-q ≠ 0 := by cases mode <;> simp only [cap] at hc <;> linarith
  have den : 1+q/(1-q) ≠ 0 := by
    have eq : 1+q/(1-q) = 1/(1-q) := by field_simp; ring
    rw [eq]
    exact one_div_ne_zero q1
  cases mode <;> refine ⟨?_,?_,?_⟩ <;>
    norm_num [eventMass, wrong, witnessLaw, cap, varies, evidence, Fin.sum_univ_succ,
      sum_patterns, Fin.exists_fin_succ] <;> field_simp [q1,den] <;> ring

theorem cap_lt_one (mode : Sampling) : cap mode < 1 := by cases mode <;> norm_num [cap]

theorem witness_nonneg (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode)
    (x : Pattern) : 0 ≤ witnessLaw mode q x := by
  have qlt : q < 1 := hc.trans_lt (cap_lt_one mode)
  cases mode with
  | ordinary =>
    simp only [cap] at hc
    dsimp [witnessLaw]
    split_ifs <;> first | positivity | linarith
  | «variable» =>
    simp only [cap] at hc
    have den : 0 < 1-q := by linarith
    have tpos : 0 ≤ q/(1-q) := div_nonneg hq den.le
    have tmax : q/(1-q) ≤ 1 := (div_le_one den).2 (by linarith)
    dsimp [witnessLaw]
    split_ifs <;> first | positivity | linarith

def witnessDistribution (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) : Law Pattern where
  mass := witnessLaw mode q
  nonneg := witness_nonneg mode q hq hc
  normalized := (witness_masses_concrete mode q hq hc).2.2

end DependentQuartets
