import SpiderPCA.Scores

noncomputable section
namespace SpiderPCA

lemma cube_max_nonneg (a : ℝ) : 0 ≤ (max (1-a) 0)^3 := pow_nonneg (le_max_right _ _) _

lemma cube_max_eq_zero (a : ℝ) : (max (1-a) 0)^3 = 0 ↔ 1 ≤ a := by
  rw [pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)]
  constructor
  · intro h
    have := le_max_left (1-a) 0
    linarith
  · intro h
    exact max_eq_right (by linarith)

/-- The separated, genuinely branching population witness. -/
theorem witness_minimum (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    (1:ℝ)/18 ≤ witnessRisk i j a b := by
  have ha := cube_max_nonneg a
  have hb := cube_max_nonneg b
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at hij <;>
    norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] <;> nlinarith

/-- Up to order, every minimizing pair uses rays 0 and 1 and reaches radius one. -/
theorem witness_equality (i j : Fin 3) (hij : i ≠ j) (a b : ℝ) :
    witnessRisk i j a b = (1:ℝ)/18 ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ 1 ≤ a ∧ 1 ≤ b := by
  have ha := cube_max_nonneg a
  have hb := cube_max_nonneg b
  have hza := cube_max_eq_zero a
  have hzb := cube_max_eq_zero b
  constructor
  · intro he
    have hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      fin_cases i <;> fin_cases j <;>
        norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at hij <;>
        norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ] at he <;>
        norm_num <;> nlinarith
    have hz : (max (1-a) 0)^3 = 0 ∧ (max (1-b) 0)^3 = 0 := by
      rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj] at he
        constructor <;> nlinarith
      · norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj] at he
        constructor <;> nlinarith
    exact ⟨hp, hza.mp hz.1, hzb.mp hz.2⟩
  · rintro ⟨hp, ha1, hb1⟩
    rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
      norm_num [witnessRisk, witnessProbability, Fin.sum_univ_succ, hi, hj,
        hza.mpr ha1, hzb.mpr hb1]

end SpiderPCA
