import NetworkMDC.Probabilities

/-! Exact expected-score comparison, a uniform open-parameter obstruction,
and the rational witness's tilted moment. Literal graph scores are linked to
these finite vectors by the network module and the integration theorem. -/
open scoped BigOperators
noncomputable section
namespace NetworkMDC

def trueCost : Fin 15 → ℕ := ![0,0,1,1,2,1,1,3,3,2,3,3,1,3,3]
def rivalCost : Fin 15 → ℕ := ![0,1,1,1,2,0,1,2,2,2,2,1,1,2,1]

def scoreDifference (i : Fin 15) : ℤ := (trueCost i : ℤ) - (rivalCost i : ℤ)

def expectedDifference (x y gamma : ℝ) : ℝ :=
  ∑ i : Fin 15, geneProbability x y gamma i *
    ((trueCost i : ℝ) - (rivalCost i : ℝ))

def firstRiskComponent (x y : ℝ) : ℝ := y-1 + x*(2/3-y/2+y^3/3)
def secondRiskComponent (x y : ℝ) : ℝ := x*(-1/3+y/2+y^3/3)

theorem history_gap_true (x y : ℝ) :
    (∑ h : Fin 34, historyMass x y h *
      ((trueCost (historyIndex true h) : ℝ) - (rivalCost (historyIndex true h) : ℝ))) =
      secondRiskComponent x y := by
  simp only [historyIndex_eq_data]
  norm_num [Fin.sum_univ_succ, historyMass, historyIndexData, trueCost,
    rivalCost, secondRiskComponent] <;> ring

theorem history_gap_false (x y : ℝ) :
    (∑ h : Fin 34, historyMass x y h *
      ((trueCost (historyIndex false h) : ℝ) - (rivalCost (historyIndex false h) : ℝ))) =
      firstRiskComponent x y := by
  simp only [historyIndex_eq_data]
  norm_num [Fin.sum_univ_succ, historyMass, historyIndexData, trueCost,
    rivalCost, firstRiskComponent] <;> ring

theorem expected_gap_components (x y gamma : ℝ) :
    expectedDifference x y gamma =
      (1-gamma)*firstRiskComponent x y + gamma*secondRiskComponent x y := by
  unfold expectedDifference
  rw [gene_expectation, history_gap_true, history_gap_false]
  ring

theorem expected_gap_formula (x y gamma : ℝ) :
    expectedDifference x y gamma =
      gamma*(1-x)*(1-y) + x*y^3/3-x*y/2+2*x/3+y-1 := by
  rw [expected_gap_components]
  unfold firstRiskComponent secondRiskComponent
  ring

theorem expected_gap_half (x y : ℝ) :
    expectedDifference x y (1/2) = -1/2+y/2+x/6+x*y^3/3 := by
  rw [expected_gap_formula]
  ring

theorem first_component_lower (x y : ℝ) (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y) :
    (19:ℝ)/256 ≤ firstRiskComponent x y := by
  have hy2 : (9:ℝ)/16 ≤ y^2 := by nlinarith [sq_nonneg (y-3/4)]
  have hf : 0 ≤ y^2/3+y/4-5/16 := by nlinarith
  have hb : (83:ℝ)/192 ≤ 2/3-y/2+y^3/3 := by
    have hp := mul_nonneg (by linarith : 0 ≤ y-3/4) hf
    nlinarith [hp]
  have hb0 : 0 ≤ (2:ℝ)/3-y/2+y^3/3 := by linarith
  have hp := mul_nonneg (by linarith : 0 ≤ x-3/4) hb0
  unfold firstRiskComponent
  nlinarith [hp]

theorem second_component_lower (x y : ℝ) (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y) :
    (35:ℝ)/256 ≤ secondRiskComponent x y := by
  have hf : 0 ≤ y^2/3+y/4+11/16 := by nlinarith [sq_nonneg y]
  have hb : (35:ℝ)/192 ≤ -1/3+y/2+y^3/3 := by
    have hp := mul_nonneg (by linarith : 0 ≤ y-3/4) hf
    nlinarith [hp]
  have hb0 : 0 ≤ -(1:ℝ)/3+y/2+y^3/3 := by linarith
  have hp := mul_nonneg (by linarith : 0 ≤ x-3/4) hb0
  unfold secondRiskComponent
  nlinarith [hp]

/-- The same two network topologies exhibit inconsistency throughout this
entire branch-survival box, for every inheritance probability. -/
theorem uniform_gap (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (19+16*gamma)/256 ≤ expectedDifference x y gamma := by
  have h0 := first_component_lower x y hx hy
  have h1 := second_component_lower x y hx hy
  have hp0 := mul_nonneg (by linarith : 0 ≤ 1-gamma)
    (by linarith : 0 ≤ firstRiskComponent x y-19/256)
  have hp1 := mul_nonneg hg0
    (by linarith : 0 ≤ secondRiskComponent x y-35/256)
  rw [expected_gap_components]
  nlinarith [hp0, hp1]

theorem uniform_gap_positive (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    0 < expectedDifference x y gamma := by
  have h := uniform_gap x y gamma hx hy hg0 hg1
  linarith

def witnessProbabilityData : Fin 15 → ℝ := ![
  1729/20000,1729/20000,1329/20000,2271/20000,1971/20000,2271/20000,
  1542/20000,729/20000,729/20000,1242/20000,729/20000,729/20000,
  1542/20000,729/20000,729/20000]

theorem witness_gene_probability (i : Fin 15) :
    geneProbability (9/10) (9/10) (1/2) i = witnessProbabilityData i := by
  simp only [geneProbability, treeProbability, historyIndex_eq_data]
  fin_cases i <;>
    norm_num [historyMass, historyIndexData, Fin.sum_univ_succ, witnessProbabilityData]

theorem witness_gap : expectedDifference (9/10) (9/10) (1/2) = (3187:ℝ)/10000 := by
  rw [expected_gap_formula]
  norm_num

theorem witness_all_inheritance (gamma : ℝ) :
    expectedDifference (9/10) (9/10) gamma = (3137+100*gamma)/10000 := by
  rw [expected_gap_formula]
  ring

/-- The four possible differences are -1,0,1,2 in this order. -/
def differenceValues : Fin 4 → ℤ := ![-1,0,1,2]
def witnessDifferenceProbability : Fin 4 → ℝ := ![
  1729/20000,11626/20000,5187/20000,1458/20000]

theorem witness_difference_law (j : Fin 4) :
    (∑ i : Fin 15, if scoreDifference i = differenceValues j then
      geneProbability (9/10) (9/10) (1/2) i else 0) =
        witnessDifferenceProbability j := by
  simp only [witness_gene_probability]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, scoreDifference, trueCost,
    rivalCost, differenceValues, witnessProbabilityData, witnessDifferenceProbability]

/-- `2^(-difference)`, represented by its four rational values. -/
def tilt (i : Fin 15) : ℝ :=
  if scoreDifference i = -1 then 2 else
  if scoreDifference i = 0 then 1 else
  if scoreDifference i = 1 then 1/2 else 1/4

theorem tilt_positive (i : Fin 15) : 0 < tilt i := by
  unfold tilt
  split_ifs <;> norm_num

theorem witness_tilted_moment :
    (∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i) =
      (9021:ℝ)/10000 := by
  simp only [witness_gene_probability]
  norm_num [Fin.sum_univ_succ, witnessProbabilityData, tilt,
    scoreDifference, trueCost, rivalCost]

theorem tilt_eq_power_ratio (i : Fin 15) :
    tilt i = (2:ℝ)^(rivalCost i) / (2:ℝ)^(trueCost i) := by
  fin_cases i <;> norm_num [tilt, scoreDifference, trueCost, rivalCost]

theorem two_power_product {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (s.prod fun i => (2:ℝ)^(f i)) = (2:ℝ)^(s.sum f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, pow_add]

def sampleMass {m : ℕ} (z : Fin m → Fin 15) : ℝ :=
  ∏ j, geneProbability (9/10) (9/10) (1/2) (z j)

theorem sampleMass_nonnegative {m : ℕ} (z : Fin m → Fin 15) : 0 ≤ sampleMass z := by
  apply Finset.prod_nonneg
  intro j _
  exact geneProbability_nonnegative (9/10) (9/10) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (z j)

theorem sampleMass_total (m : ℕ) : (∑ z : Fin m → Fin 15, sampleMass z) = 1 := by
  unfold sampleMass
  rw [← Fintype.prod_sum]
  simp [geneProbability_total]

theorem sample_tilt_ratio {m : ℕ} (z : Fin m → Fin 15) :
    (∏ j, tilt (z j)) =
      (2:ℝ)^(∑ j, rivalCost (z j)) / (2:ℝ)^(∑ j, trueCost (z j)) := by
  simp only [tilt_eq_power_ratio]
  rw [Finset.prod_div_distrib, two_power_product, two_power_product]

theorem sample_tilt_at_least_one {m : ℕ} (z : Fin m → Fin 15)
    (h : (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j)) :
    (1:ℝ) ≤ ∏ j, tilt (z j) := by
  rw [sample_tilt_ratio]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^(∑ j, trueCost (z j)))).mpr
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem sample_tilted_total (m : ℕ) :
    (∑ z : Fin m → Fin 15, sampleMass z * ∏ j, tilt (z j)) =
      ((9021:ℝ)/10000)^m := by
  calc
    _ = ∑ z : Fin m → Fin 15,
        ∏ j, (geneProbability (9/10) (9/10) (1/2) (z j) * tilt (z j)) := by
      apply Finset.sum_congr rfl
      intro z _
      exact (Finset.prod_mul_distrib).symm
    _ = (∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i)^m := by
      calc
        _ = ∏ _ : Fin m, ∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i :=
          (Fintype.prod_sum (fun (_ : Fin m) (i : Fin 15) =>
            geneProbability (9/10) (9/10) (1/2) i * tilt i)).symm
        _ = _ := by simp
    _ = _ := by rw [witness_tilted_moment]

/-- Exact probability that the true topology is at least as good as this
one fixed competitor; this includes every tie-breaking rule that returns it. -/
def witnessRecoveryProbability (m : ℕ) : ℝ :=
  ∑ z : Fin m → Fin 15,
    if (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j) then sampleMass z else 0

theorem witnessRecoveryProbability_nonnegative (m : ℕ) :
    0 ≤ witnessRecoveryProbability m := by
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact sampleMass_nonnegative z
  · exact le_refl 0

theorem witness_recovery_bound (m : ℕ) :
    witnessRecoveryProbability m ≤ ((9021:ℝ)/10000)^m := by
  calc
    _ ≤ ∑ z : Fin m → Fin 15, sampleMass z * ∏ j, tilt (z j) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j)
      · rw [if_pos h]
        calc
          sampleMass z = sampleMass z * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sample_tilt_at_least_one z h)
            (sampleMass_nonnegative z)
      · rw [if_neg h]
        exact mul_nonneg (sampleMass_nonnegative z)
          (Finset.prod_nonneg (fun j _ => (tilt_positive (z j)).le))
    _ = _ := sample_tilted_total m

theorem witness_recovery_tends_to_zero :
    Filter.Tendsto witnessRecoveryProbability Filter.atTop (nhds 0) := by
  exact squeeze_zero witnessRecoveryProbability_nonnegative witness_recovery_bound
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 9021/10000) (by norm_num : (9021:ℝ)/10000 < 1))

end NetworkMDC
