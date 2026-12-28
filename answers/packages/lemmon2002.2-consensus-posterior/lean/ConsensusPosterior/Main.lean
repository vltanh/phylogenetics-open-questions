import ConsensusPosterior.Integral
import ConsensusPosterior.Probability

noncomputable section
open scoped BigOperators Topology
open Filter

namespace ConsensusPosterior

theorem strict_rate_bounds {n : ℕ} (x : State n) (i : Fin n) :
    0 ≤ strictRate x i ∧ strictRate x i ≤ 1 := by norm_num [strictRate]

theorem probability_rate_bounds {n : ℕ} (hn : 0 < n) (x : State n) (i : Fin n) :
    0 ≤ probabilityRate x i ∧ probabilityRate x i ≤ 1/2 := by
  classical
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : ((Finset.univ.filter (fun j => x j=x i)).card : ℝ) ≤ n := by
    exact_mod_cast (show (Finset.univ.filter (fun j => x j=x i)).card ≤ n by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => x j=x i))
  have h0 : 0 ≤ ((Finset.univ.filter (fun j => x j=x i)).card : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hnR.le
  have h1 : ((Finset.univ.filter (fun j => x j=x i)).card : ℝ) / n ≤ 1 :=
    (div_le_one hnR).mpr hc
  unfold probabilityRate
  constructor <;> linarith

theorem probability_rate_lower {n : ℕ} (hn : 0 < n) (x : State n)
    (hm : ¬mono x) (i : Fin n) : 1/(2*(n:ℝ)) ≤ probabilityRate x i := by
  classical
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : ∃ j, x j ≠ x i := by
    by_contra hw
    push_neg at hw
    exact hm ⟨x i, funext hw⟩
  obtain ⟨j,hj⟩ := hw
  have hss : Finset.univ.filter (fun k => x k=x i) ⊂ (Finset.univ : Finset (Fin n)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : j ∈ Finset.univ.filter (fun k => x k=x i) := by rw [heq]; simp
    exact hj (Finset.mem_filter.mp hmem).2
  have hcN : (Finset.univ.filter (fun k => x k=x i)).card + 1 ≤ n := by
    simpa using Nat.succ_le_of_lt (Finset.card_lt_card hss)
  have hcR : ((Finset.univ.filter (fun k => x k=x i)).card : ℝ) ≤ (n:ℝ)-1 := by
    have h : ((Finset.univ.filter (fun k => x k=x i)).card : ℝ)+1 ≤ (n:ℝ) := by
      exact_mod_cast hcN
    linarith
  have hd := div_le_div_of_nonneg_right hcR hnR.le
  have heq : (1/(2*(n:ℝ))) = (1-((n:ℝ)-1)/(n:ℝ))/2 := by
    field_simp [ne_of_gt hnR]
    <;> ring
  rw [heq]
  unfold probabilityRate
  linarith

theorem strict_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve strictRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  apply terminal_from_kernel hn strictRate strict_rate_bounds (1/2)
    (by norm_num) (by norm_num) (fun _ _ _ => by norm_num [strictRate]) q hq0 hq1 a

theorem probability_terminal {n : ℕ} (hn : 0 < n)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve probabilityRate (iid (n:=n) q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < 1/(2*(n:ℝ)) := by positivity
  have hδ1 : 1/(2*(n:ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2*(n:ℝ))).mpr
    linarith
  apply terminal_from_kernel hn probabilityRate
    (fun x i => ⟨(probability_rate_bounds hn x i).1,
      le_trans (probability_rate_bounds hn x i).2 (by norm_num)⟩)
    (1/(2*(n:ℝ))) hδ0 hδ1 (probability_rate_lower hn) q hq0 hq1 a

theorem unsettled_le_n {n : ℕ} (x : State n) : unsettled x ≤ n := by
  calc
    unsettled x ≤ badCount x := unsettled_le_bad_count x
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      unfold bad
      split_ifs <;> norm_num
    _ = n := by simp

theorem initial_unsettled_bound {n : ℕ} (q : Quartet → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    expect (iid (n:=n) q) unsettled ≤ n := by
  calc
    _ ≤ ∑ x : State n, iid q x * (n:ℝ) := by
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (unsettled_le_n x) (iid_nonneg q hq0 x))
    _ = n := by rw [← Finset.sum_mul, iid_mass q hq1, one_mul]

theorem strict_tail {n : ℕ} (q : Quartet → ℝ)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (t : ℕ) :
    expect (evolve strictRate (iid (n:=n) q) t) mixed ≤ (n:ℝ)*(1/2)^t := by
  have h := (mixed_mass_bound (n := n) strictRate strict_rate_bounds (1/2) (by norm_num)
    (fun _ _ _ => by norm_num [strictRate]) (iid q) (iid_nonneg q hq0) t).2
  have h' := mul_le_mul_of_nonneg_left (initial_unsettled_bound (n:=n) q hq0 hq1)
    (show 0 ≤ (1-(1/2:ℝ))^t by positivity)
  calc
    _ ≤ (1-(1/2:ℝ))^t * expect (iid (n:=n) q) unsettled := h
    _ ≤ (1-(1/2:ℝ))^t * n := h'
    _ = (n:ℝ)*(1/2)^t := by norm_num; ring

theorem pair_initial_formula : pairInitial = ![(5/9:ℝ), 2/9, 2/9] := by
  funext a
  have hcard : (Finset.univ.filter (fun x : Quartet => x = 0)).card = 1 := by decide
  fin_cases a <;> norm_num [pairInitial, initialBest, Fin.sum_univ_succ, hcard]

theorem population_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => terminal q n 0) atTop (𝓝 1) := by
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h1'
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one h2 h2'
  simpa [terminal] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub ht1).sub ht2

theorem total_variation_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1) :
    Tendsto (fun n => tv3 (terminal q n) exactPosterior) atTop (𝓝 (22/53:ℝ)) := by
  have ht0 := population_limit q h1 h1' h2 h2'
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h1'
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one h2 h2'
  have h : Tendsto
      (fun n => (|terminal q n 0 - (31/53:ℝ)| + |q 1 ^ n - (11/53:ℝ)| +
        |q 2 ^ n - (11/53:ℝ)|)/2) atTop
      (𝓝 ((|1-(31/53:ℝ)| + |0-(11/53:ℝ)| + |0-(11/53:ℝ)|)/2)) :=
    (((ht0.sub tendsto_const_nhds).abs.add
    (ht1.sub tendsto_const_nhds).abs).add
    (ht2.sub tendsto_const_nhds).abs).div_const 2
  norm_num [tv3, terminal, exactPosterior, Fin.sum_univ_succ, add_assoc] at h ⊢
  exact h

theorem finite_error (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior = 22/53 - 2*(2/9:ℝ)^n := by
  have hp0 : 0 ≤ (2/9:ℝ)^n := by positivity
  have hp : (2/9:ℝ)^n ≤ (2/9:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hp1 : (2/9:ℝ)^n - 11/53 ≤ 0 := by norm_num at hp; linarith
  have hp2 : 0 ≤ 1 - (2/9:ℝ)^n - (2/9:ℝ)^n - 31/53 := by
    norm_num at hp; linarith
  simp [tv3, terminal, pair_initial_formula, exactPosterior, Fin.sum_univ_succ,
    abs_of_nonneg hp2, abs_of_nonpos hp1]
  <;> ring

theorem error_increases (n : ℕ) (hn : 2 ≤ n) :
    tv3 (terminal pairInitial n) exactPosterior <
      tv3 (terminal pairInitial (n+1)) exactPosterior := by
  rw [finite_error n hn, finite_error (n+1) (by omega)]
  have hp : 0 < (2/9:ℝ)^n := pow_pos (by norm_num) _
  rw [pow_succ]
  nlinarith

theorem symmetric_tv_limit (q : Quartet → ℝ)
    (h1 : 0 ≤ q 1) (h1' : q 1 < 1) (h2 : 0 ≤ q 2) (h2' : q 2 < 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n => tv3 (terminal q n) (symmetricPosterior p)) atTop (𝓝 (1-p)) := by
  have ht0 := population_limit q h1 h1' h2 h2'
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h1'
  have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one h2 h2'
  have h : Tendsto
      (fun n => (|terminal q n 0-p| + |q 1^n-(1-p)/2| + |q 2^n-(1-p)/2|)/2)
      atTop (𝓝 ((|1-p| + |0-(1-p)/2| + |0-(1-p)/2|)/2)) :=
    (((ht0.sub tendsto_const_nhds).abs.add
      (ht1.sub tendsto_const_nhds).abs).add
      (ht2.sub tendsto_const_nhds).abs).div_const 2
  have hn : 0-(1-p)/2 ≤ 0 := by linarith
  have heq : (|1-p| + |0-(1-p)/2| + |0-(1-p)/2|)/2 = 1-p := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp1), abs_of_nonpos hn]
    ring
  rw [heq] at h
  simpa [tv3, terminal, symmetricPosterior, Fin.sum_univ_succ, add_assoc] using h

theorem saturation_error_limit :
    Tendsto (fun x : ℝ => 1-posterior0 x) (𝓝[>] (0:ℝ)) (𝓝 (2/3:ℝ)) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ))
    (𝓝[>] (0:ℝ)) (𝓝 1)).sub posterior_saturation_limit
  rw [show (1 : ℝ) - 1/3 = 2/3 by norm_num] at h
  exact h

end ConsensusPosterior
