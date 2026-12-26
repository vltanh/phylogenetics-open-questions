import GeneWeights.Defs

namespace GeneWeights
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit marginalization of the MSC topology and gene-error channel. -/
theorem observed_formula (r u : ℝ) (t j : Topology) :
    observedProb r u t j = factor r u t j / 3 := by
  fin_cases t <;> fin_cases j <;>
    simp [observedProb, mscProb, errorProb, factor, Fin.sum_univ_succ] <;> ring

theorem msc_probability_vector (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (t : Topology) :
    (∀ g, 0 ≤ mscProb u t g) ∧ ∑ g : Topology, mscProb u t g = 1 := by
  constructor
  · intro g
    unfold mscProb
    split_ifs <;> linarith [hu.1,hu.2]
  · fin_cases t <;> simp [mscProb, Fin.sum_univ_succ] <;> ring

theorem error_probability_vector (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (g : Topology) :
    (∀ j, 0 ≤ errorProb r g j) ∧ ∑ j : Topology, errorProb r g j = 1 := by
  constructor
  · intro j
    unfold errorProb
    split_ifs <;> linarith [hr.1,hr.2]
  · fin_cases g <;> simp [errorProb, Fin.sum_univ_succ] <;> ring

theorem positive_branch_realization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ d : ℝ, 0 < d ∧ u = 1-Real.exp (-d) := by
  refine ⟨-Real.log (1-u), ?_, ?_⟩
  · have h := Real.log_neg (by linarith : 0 < 1-u) (by linarith : 1-u < 1)
    linarith
  · rw [neg_neg, Real.exp_log (by linarith : 0 < 1-u)]
    ring

theorem base_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < 1-u*r := by
  have h := mul_le_mul_of_nonneg_left hr.2 hu0.le
  linarith

theorem high_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) : 0 < 1+2*u*r := by
  nlinarith [mul_nonneg hu0.le hr.1]

theorem factor_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) (t j : Topology) : 0 < factor r u t j := by
  unfold factor
  split_ifs
  · exact high_pos r u hr hu0
  · exact base_pos r u hr hu0 hu1

theorem logWeight_pos (r u : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < logWeight r u := by
  have hb := base_pos r u ⟨hr0.le,hr1⟩ hu0 hu1
  have hd : 1-u*r < 1+2*u*r := by nlinarith [mul_pos hu0 hr0]
  exact sub_pos.mpr (Real.log_lt_log hb hd)

@[simp] theorem logWeight_zero (u : ℝ) : logWeight 0 u = 0 := by simp [logWeight]

theorem logWeight_nonneg (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 ≤ logWeight r u := by
  by_cases h : r=0
  · simp [h]
  · exact (logWeight_pos r u (lt_of_le_of_ne hr.1 (Ne.symm h)) hr.2 hu0 hu1).le

theorem normalizer_pos (n : Panel ι) : 0 < normalizer n := by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun j _ => pow_pos (by norm_num) _)

theorem likelihood_evidence (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) :
    likelihood r u n t = evidence r u n t / normalizer n := by
  unfold likelihood evidence normalizer
  simp_rw [observed_formula, div_pow]
  simp only [Finset.prod_div_distrib]

theorem evidence_pos (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    0 < evidence r u n t := by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun j _ => pow_pos (factor_pos _ _ (hr i) hu0 hu1 t j) _)

theorem log_factor (r u : ℝ) (t j : Topology) :
    Real.log (factor r u t j) = Real.log (1-u*r) +
      if j=t then logWeight r u else 0 := by
  by_cases h : j=t <;> simp [factor, h, logWeight] <;> ring

/-- The model's exact log likelihood, up to a topology-independent term. -/
theorem log_evidence (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (evidence r u n t) = baseline r u n + score (fun i => logWeight (r i) u) n t := by
  unfold evidence
  rw [Real.log_prod (fun i _ => ne_of_gt (Finset.prod_pos
    (fun j _ => pow_pos (factor_pos _ _ (hr i) hu0 hu1 t j) _)))]
  have hrow (i : ι) :
      Real.log (∏ j : Topology, factor (r i) u t j ^ n i j) =
        (∑ j : Topology, (n i j : ℝ)*Real.log (1-u*r i)) +
          logWeight (r i) u * n i t := by
    rw [Real.log_prod (fun j _ => pow_ne_zero _
      (ne_of_gt (factor_pos _ _ (hr i) hu0 hu1 t j)))]
    simp_rw [Real.log_pow, log_factor, mul_add, mul_ite, mul_zero]
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  rfl

/-- Literal log likelihood, including the topology-independent factor 3 per locus. -/
theorem log_likelihood (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (likelihood r u n t) =
      (baseline r u n - Real.log (normalizer n)) +
        score (fun i => logWeight (r i) u) n t := by
  rw [likelihood_evidence,
    Real.log_div (ne_of_gt (evidence_pos r hr u hu0 hu1 n t))
      (ne_of_gt (normalizer_pos n)),log_evidence r hr u hu0 hu1 n t]
  ring

theorem likelihood_order (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (s t : Topology) :
    likelihood r u n s ≤ likelihood r u n t ↔
      score (fun i => logWeight (r i) u) n s ≤ score (fun i => logWeight (r i) u) n t := by
  rw [likelihood_evidence, likelihood_evidence,
    div_le_div_iff_of_pos_right (normalizer_pos n)]
  rw [← Real.log_le_log_iff (evidence_pos r hr u hu0 hu1 n s)
    (evidence_pos r hr u hu0 hu1 n t),
    log_evidence r hr u hu0 hu1 n s, log_evidence r hr u hu0 hu1 n t]
  exact add_le_add_iff_left _

theorem likelihood_winner (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Winner (likelihood r u n) t ↔ Winner (score (fun i => logWeight (r i) u) n) t := by
  unfold Winner
  exact forall_congr' (fun s => likelihood_order r hr u hu0 hu1 n s t)

/-- A finite scalar expectation, not an asymptotic consistency assertion. -/
theorem expectedScore_formula (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) : expectedScore w r u m t s =
      ∑ i, (m i : ℝ)*w i*observedProb (r i) u t s := by
  simp [expectedScore, mul_ite, mul_comm, mul_left_comm, mul_assoc]

/-- Fixed positive weights preserve the true topology's population preference. -/
theorem population_score_gap (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t t - expectedScore w r u m t s =
      u * ∑ i, (m i : ℝ)*w i*r i := by
  rw [expectedScore_formula,expectedScore_formula,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [observed_formula,observed_formula]
  simp [factor,hst]
  ring

theorem population_score_gap_pos (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hu : 0 < u)
    (hex : ∃ i, 0 < m i ∧ 0 < w i ∧ 0 < r i)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t s < expectedScore w r u m t t := by
  apply sub_pos.mp
  rw [population_score_gap w r u m t s hst]
  apply mul_pos hu
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (hr i)
  · obtain ⟨i,hm,hw,hr⟩ := hex
    exact ⟨i,Finset.mem_univ i,mul_pos (mul_pos (by exact_mod_cast hm) hw) hr⟩

end GeneWeights
