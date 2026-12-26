import GeneWeights.Panels

open scoped BigOperators Topology
namespace GeneWeights

/-- The three-locus probabilities are obtained from the actual latent channel. -/
theorem witness_low_likelihoods :
    likelihood witnessReliability (1/2) (witnessPanel 1) 0 = 28/675 ∧
    likelihood witnessReliability (1/2) (witnessPanel 1) 1 = 49/1080 ∧
    likelihood witnessReliability (1/2) (witnessPanel 1) 2 = 2/135 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]

theorem witness_high_likelihoods :
    likelihood witnessReliability (19/20) (witnessPanel 1) 0 = 93217/2700000 ∧
    likelihood witnessReliability (19/20) (witnessPanel 1) 1 = 2783/84375 ∧
    likelihood witnessReliability (19/20) (witnessPanel 1) 2 = 22103/5400000 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]

/-- Explicit strict reversal, with a third topology strictly worse in each model. -/
theorem three_gene_reversal :
    (∀ t : Topology, t ≠ 1 →
      likelihood witnessReliability (1/2) (witnessPanel 1) t <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood witnessReliability (19/20) (witnessPanel 1) t <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0) := by
  obtain ⟨h0,h1,h2⟩ := witness_low_likelihoods
  obtain ⟨g0,g1,g2⟩ := witness_high_likelihoods
  constructor
  · intro t ht
    fin_cases t
    · change likelihood witnessReliability (1/2) (witnessPanel 1) 0 <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1
      rw [h0,h1]
      norm_num
    · exact False.elim (ht rfl)
    · change likelihood witnessReliability (1/2) (witnessPanel 1) 2 <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1
      rw [h2,h1]
      norm_num
  · intro t ht
    fin_cases t
    · exact False.elim (ht rfl)
    · change likelihood witnessReliability (19/20) (witnessPanel 1) 1 <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0
      rw [g1,g0]
      norm_num
    · change likelihood witnessReliability (19/20) (witnessPanel 1) 2 <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0
      rw [g2,g0]
      norm_num

/-- A single fixed score vector cannot agree with both actual likelihood decisions. -/
theorem witness_no_common_weights (w : Fin 3 → ℝ) :
    ¬((∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (1/2) (witnessPanel 1)) t) ∧
      (∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (19/20) (witnessPanel 1)) t)) := by
  rintro ⟨hl,hh⟩
  obtain ⟨hlo,hhi⟩ := three_gene_reversal
  have hw : Winner (score w (witnessPanel 1)) 1 := (hl 1).2 (by
    intro t
    by_cases ht : t=1
    · subst t; exact le_refl _
    · exact (hlo t ht).le)
  have hwrong := (hh 1).1 hw 0
  have hstrict := hhi 1 (by decide)
  linarith

/-- Exact branch-signal crossing polynomial for the three-gene panel. -/
theorem witness_difference (u : ℝ) :
    likelihood witnessReliability u (witnessPanel 1) 0 -
      likelihood witnessReliability u (witnessPanel 1) 1 =
        u*(24*u^2-16*u-5)/900 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]
  ring

/-- Ternary decisions need not move only once: the winner returns at higher signal. -/
theorem returning_winner :
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (1/20) (witnessPanel 1) t <
        likelihood returningReliability (1/20) (witnessPanel 1) 0) ∧
    (∀ t : Topology, t ≠ 1 →
      likelihood returningReliability (1/4) (witnessPanel 1) t <
        likelihood returningReliability (1/4) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (3/4) (witnessPanel 1) t <
        likelihood returningReliability (3/4) (witnessPanel 1) 0) := by
  constructor
  · intro t ht
    fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
      witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *
  · constructor
    · intro t ht
      fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
        witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *
    · intro t ht
      fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
        witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *

theorem returning_difference (u : ℝ) :
    likelihood returningReliability u (witnessPanel 1) 0 -
      likelihood returningReliability u (witnessPanel 1) 1 =
        u*(648*u^2-400*u+25)/22500 := by
  norm_num [likelihood,returningReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]
  ring

theorem witness_repeat (u : ℝ) (t : Topology) (k : ℕ) :
    likelihood witnessReliability u (witnessPanel k) t =
      likelihood witnessReliability u (witnessPanel 1) t ^ k := by
  fin_cases t <;>
    simp [likelihood,witnessPanel,witnessCall,Fin.prod_univ_succ,mul_pow]

theorem witness_low_posterior (k : ℕ) :
    posterior witnessReliability (1/2) (witnessPanel k) 1 =
      1/(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) := by
  obtain ⟨h0,h1,h2⟩ := witness_low_likelihoods
  unfold posterior
  rw [Fin.sum_univ_three, add_assoc, witness_repeat (1/2) 0 k,
    witness_repeat (1/2) 1 k, witness_repeat (1/2) 2 k, h0, h1, h2]
  have ha : (28/675 : ℝ)^k = (32/35 : ℝ)^k*(49/1080 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  have hc : (2/135 : ℝ)^k = (16/49 : ℝ)^k*(49/1080 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  rw [ha,hc]
  have he : (32/35 : ℝ)^k*(49/1080 : ℝ)^k+
      ((49/1080 : ℝ)^k+(16/49 : ℝ)^k*(49/1080 : ℝ)^k) =
      (49/1080 : ℝ)^k*(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) := by ring
  rw [he]
  simpa using mul_div_mul_left (1 : ℝ)
    (1+(32/35 : ℝ)^k+(16/49 : ℝ)^k)
    (pow_ne_zero k (by norm_num : (49/1080 : ℝ) ≠ 0))

theorem witness_high_posterior (k : ℕ) :
    posterior witnessReliability (19/20) (witnessPanel k) 0 =
      1/(1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) := by
  obtain ⟨h0,h1,h2⟩ := witness_high_likelihoods
  unfold posterior
  rw [Fin.sum_univ_three, add_assoc, witness_repeat (19/20) 0 k,
    witness_repeat (19/20) 1 k, witness_repeat (19/20) 2 k, h0, h1, h2]
  have hb : (2783/84375 : ℝ)^k = (89056/93217 : ℝ)^k*(93217/2700000 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  have hc : (22103/5400000 : ℝ)^k = (22103/186434 : ℝ)^k*(93217/2700000 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  rw [hb,hc]
  have he : (93217/2700000 : ℝ)^k+
      ((89056/93217 : ℝ)^k*(93217/2700000 : ℝ)^k+
       (22103/186434 : ℝ)^k*(93217/2700000 : ℝ)^k) =
      (93217/2700000 : ℝ)^k*
        (1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) := by ring
  rw [he]
  simpa using mul_div_mul_left (1 : ℝ)
    (1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k)
    (pow_ne_zero k (by norm_num : (93217/2700000 : ℝ) ≠ 0))

theorem reciprocal_error_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    1-1/(1+x+y) ≤ 2*x := by
  have hd : 0 < 1+x+y := by linarith
  calc
    1-1/(1+x+y) = (x+y)/(1+x+y) := by field_simp [ne_of_gt hd]; ring
    _ ≤ x+y := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg (x+y)])
    _ ≤ 2*x := by linarith

/-- A fixed weight vector can disagree with an arbitrarily decisive model posterior.
This is a positive-probability profile construction, not a typical-data claim. -/
theorem witness_posterior_bounds (k : ℕ) :
    1-posterior witnessReliability (1/2) (witnessPanel k) 1 ≤ 2*(32/35 : ℝ)^k ∧
    1-posterior witnessReliability (19/20) (witnessPanel k) 0 ≤ 2*(89056/93217 : ℝ)^k := by
  rw [witness_low_posterior,witness_high_posterior]
  constructor
  · exact reciprocal_error_bound _ _ (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  · exact reciprocal_error_bound _ _ (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)

/-- Both opposite model conclusions can exceed any prescribed confidence below one. -/
theorem arbitrarily_decisive (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      1-ε < posterior witnessReliability (1/2) (witnessPanel k) 1 ∧
      1-ε < posterior witnessReliability (19/20) (witnessPanel k) 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 89056/93217 by norm_num)
    (show (89056/93217 : ℝ) < 1 by norm_num)
  have he : ∀ᶠ k : ℕ in Filter.atTop, (89056/93217 : ℝ)^k < ε/2 :=
    ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε/2))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 he
  let k := max N 1
  have hk : 0 < k := lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) (le_max_right _ _)
  have hsmall := hN k (le_max_left _ _)
  have hlo : (32/35 : ℝ)^k ≤ (89056/93217 : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  obtain ⟨hb,hc⟩ := witness_posterior_bounds k
  exact ⟨k,hk,by linarith,by linarith⟩

end GeneWeights
