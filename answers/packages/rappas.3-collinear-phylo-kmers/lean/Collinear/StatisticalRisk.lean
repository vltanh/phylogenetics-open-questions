import Collinear.TreeModel

/-! Finite, exact equal-prior decision risks for the two ghost-leaf profiles.
No measure-theoretic or asymptotic assumptions are hidden in these definitions.
The common background sites are retained through a normalized common factor. -/

-- BEGIN RISK DEFINITIONS
namespace Collinear.JC
noncomputable section

abbrev MarkerPair := DNA × DNA

def pairP (x : MarkerPair) : ℚ≥0 := rowX true x.1 * rowY true x.2
def pairQ (x : MarkerPair) : ℚ≥0 := rowY true x.1 * rowX true x.2

def budget (a : DNA) : ℚ≥0 :=
  if a = 0 then 91 / 264 else if a = 1 then 73 / 264 else 46 / 264

def pairEnvelope (x : MarkerPair) : ℚ≥0 := budget x.1 * budget x.2

def repeatedP (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairP (word i)

def repeatedQ (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairQ (word i)

def repeatedEnvelope (m : ℕ) (word : Fin m → MarkerPair) : ℚ≥0 :=
  ∏ i : Fin m, pairEnvelope (word i)

def backgroundLikelihood (n : ℕ) (word : Fin n → DNA) : ℚ≥0 :=
  ∏ i : Fin n, background true (word i)

/- A full read is reindexed into its ordered marker pairs and its B sites.
   These coordinates retain every observed base; n=(2m+1)(k-1) in the alignment. -/
def fullReadP (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedP m word.1 * backgroundLikelihood n word.2

def fullReadQ (m n : ℕ) (word : (Fin m → MarkerPair) × (Fin n → DNA)) : ℚ≥0 :=
  repeatedQ m word.1 * backgroundLikelihood n word.2

def bayesRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) : ℚ≥0 :=
  (∑ x : Ω, min (p x) (q x)) / 2

/- true predicts P, so its conditional error mass is q; false predicts Q. -/
def decisionRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : ℚ≥0 :=
  (∑ x : Ω, if decision x then q x else p x) / 2

def bayesDecision {Ω : Type*} (p q : Ω → ℚ≥0) (x : Ω) : Bool :=
  decide (q x ≤ p x)

def independentTieRisk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) (α : ℚ≥0) : ℚ≥0 :=
  α * decisionRisk p q (fun _ => true) + (1 - α) * decisionRisk p q (fun _ => false)

end
end Collinear.JC
-- END RISK DEFINITIONS

namespace Collinear.JC
noncomputable section

theorem bayes_le_decision {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : bayesRisk p q ≤ decisionRisk p q decision := by
  unfold bayesRisk decisionRisk
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem bayes_decision_attains {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) :
    decisionRisk p q (bayesDecision p q) = bayesRisk p q := by
  unfold decisionRisk bayesRisk
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : q x ≤ p x
  · simp [bayesDecision, h, min_eq_right h]
  · have hp : p x ≤ q x := le_of_lt (lt_of_not_ge h)
    simp [bayesDecision, h, min_eq_left hp]

theorem constant_decision_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1) (b : Bool) :
    decisionRisk p q (fun _ => b) = 1 / 2 := by
  cases b <;> simp [decisionRisk, hp, hq]

theorem independent_tie_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1)
    (α : ℚ≥0) (hα : α ≤ 1) : independentTieRisk p q α = 1 / 2 := by
  rw [independentTieRisk, constant_decision_risk p q hp hq true,
    constant_decision_risk p q hp hq false, ← add_mul]
  rw [add_comm α (1 - α), tsub_add_cancel_of_le hα, one_mul]

theorem common_factor_risk {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (p q : Ω → ℚ≥0) (s : Λ → ℚ≥0) (hs : (∑ y : Λ, s y) = 1) :
    bayesRisk (fun z : Ω × Λ => p z.1 * s z.2)
      (fun z : Ω × Λ => q z.1 * s z.2) = bayesRisk p q := by
  unfold bayesRisk
  rw [Fintype.sum_prod_type]
  simp_rw [← min_mul, ← Finset.mul_sum, hs, mul_one]

theorem pair_masses :
    (∑ x : MarkerPair, pairP x) = 1 ∧
    (∑ x : MarkerPair, pairQ x) = 1 ∧
    (∑ x : MarkerPair, pairEnvelope x) = 1024 / 1089 := by
  norm_num [Fintype.sum_prod_type, pairP, pairQ, pairEnvelope,
    rowX, rowY, budget, Fin.sum_univ_succ]

theorem pair_bayes_risk : bayesRisk pairP pairQ = 1401 / 3872 := by
  norm_num [bayesRisk, Fintype.sum_prod_type, pairP, pairQ,
    rowX, rowY, Fin.sum_univ_succ] <;> decide +kernel

theorem pair_strict_gain : bayesRisk pairP pairQ < 1 / 2 := by
  rw [pair_bayes_risk]
  norm_num

theorem repeated_masses (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedP m word) = 1 ∧
    (∑ word : Fin m → MarkerPair, repeatedQ m word) = 1 := by
  constructor
  · unfold repeatedP
    rw [← Fintype.sum_pow, pair_masses.1, one_pow]
  · unfold repeatedQ
    rw [← Fintype.sum_pow, pair_masses.2.1, one_pow]

theorem background_likelihood_mass (n : ℕ) :
    (∑ word : Fin n → DNA, backgroundLikelihood n word) = 1 := by
  unfold backgroundLikelihood
  rw [← Fintype.sum_pow, (rows_stochastic true).1, one_pow]

theorem full_read_masses (m n : ℕ) :
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadP m n word) = 1 ∧
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadQ m n word) = 1 := by
  constructor
  · unfold fullReadP
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, background_likelihood_mass, mul_one]
    exact (repeated_masses m).1
  · unfold fullReadQ
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, background_likelihood_mass, mul_one]
    exact (repeated_masses m).2

theorem full_read_risk (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) = bayesRisk (repeatedP m) (repeatedQ m) := by
  exact common_factor_risk (repeatedP m) (repeatedQ m)
    (backgroundLikelihood n) (background_likelihood_mass n)

theorem repeated_one_risk : bayesRisk (repeatedP 1) (repeatedQ 1) = bayesRisk pairP pairQ := by
  unfold bayesRisk
  congr 1
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) MarkerPair)
  intro word
  simp [repeatedP, repeatedQ, Fin.prod_univ_one, Equiv.funUnique, Equiv.piUnique]

theorem full_read_one_pair_risk (n : ℕ) :
    bayesRisk (fullReadP 1 n) (fullReadQ 1 n) = 1401 / 3872 := by
  rw [full_read_risk, repeated_one_risk, pair_bayes_risk]

theorem budget_certificate (a : DNA) : rowX true a * rowY true a ≤ (budget a) ^ 2 := by
  fin_cases a <;> norm_num [rowX, rowY, budget] <;> decide +kernel

theorem pair_envelope_certificate (x : MarkerPair) : pairP x * pairQ x ≤ pairEnvelope x ^ 2 := by
  calc
    _ = (rowX true x.1 * rowY true x.1) * (rowX true x.2 * rowY true x.2) := by
      unfold pairP pairQ
      ring
    _ ≤ budget x.1 ^ 2 * budget x.2 ^ 2 :=
      mul_le_mul' (budget_certificate x.1) (budget_certificate x.2)
    _ = _ := by unfold pairEnvelope; ring

theorem repeated_envelope_certificate (m : ℕ) (word : Fin m → MarkerPair) :
    repeatedP m word * repeatedQ m word ≤ repeatedEnvelope m word ^ 2 := by
  unfold repeatedP repeatedQ repeatedEnvelope
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ i : Fin m, pairEnvelope (word i) ^ 2 :=
      Finset.prod_le_prod fun i _ => pair_envelope_certificate (word i)
    _ = _ := Finset.prod_pow _ _ _

theorem min_le_envelope (p q c : ℚ≥0) (h : p * q ≤ c ^ 2) : min p q ≤ c := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ min p q) (by positivity : 0 ≤ c)).mp
  calc
    min p q ^ 2 = min p q * min p q := by rw [pow_two]
    _ ≤ p * q := mul_le_mul' (min_le_left _ _) (min_le_right _ _)
    _ ≤ c ^ 2 := h

theorem repeated_envelope_mass (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedEnvelope m word) = (1024 / 1089 : ℚ≥0) ^ m := by
  unfold repeatedEnvelope
  rw [← Fintype.sum_pow, pair_masses.2.2]

theorem repeated_risk_bound (m : ℕ) :
    bayesRisk (repeatedP m) (repeatedQ m) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  unfold bayesRisk
  calc
    _ ≤ (∑ word : Fin m → MarkerPair, repeatedEnvelope m word) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun word _ =>
        min_le_envelope _ _ _ (repeated_envelope_certificate m word)
    _ = _ := by rw [repeated_envelope_mass]

theorem full_read_risk_bound (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  rw [full_read_risk]
  exact repeated_risk_bound m

theorem full_read_strict_gain (m n : ℕ) (hm : m ≠ 0) :
    bayesRisk (fullReadP m n) (fullReadQ m n) < 1 / 2 := by
  apply lt_of_le_of_lt (full_read_risk_bound m n)
  exact div_lt_div_of_pos_right (pow_lt_one₀ (by norm_num) (by norm_num) hm) (by norm_num)

theorem tied_vote_risk (m n : ℕ) (b : Bool) :
    decisionRisk (fullReadP m n) (fullReadQ m n) (fun _ => b) = 1 / 2 := by
  exact constant_decision_risk _ _ (full_read_masses m n).1 (full_read_masses m n).2 b

end
end Collinear.JC
