module

public import TopologyRecovery.Model
import all TopologyRecovery.Model

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TopologyRecovery

theorem compatible_block_union {L : Type*} [DecidableEq L] {k : ℕ}
    (children : Fin k → Clade L) (known : Clade L)
    (cover : known ⊆ vertexUnion children Finset.univ)
    (allOrNone : ∀ j, Disjoint known (children j) ∨ children j ⊆ known) :
    ∃ localClade : Finset (Fin k), known = vertexUnion children localClade := by
  classical
  refine ⟨Finset.univ.filter (fun j => children j ⊆ known), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (cover hx)
    have hsubset : children j ⊆ known := by
      rcases allOrNone j with disjoint | included
      · exact False.elim (Finset.disjoint_left.mp disjoint hx hxj)
      · exact included
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsubset⟩, hxj⟩
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hj).2 hxj

theorem unique_positive_tripod_score (length : Fin 3 → ℝ)
    (nonnegative : ∀ page, 0 ≤ length page) {j k : Fin 3}
    (positiveJ : 0 < tripodScore length j) (positiveK : 0 < tripodScore length k) : j = k := by
  by_contra different
  have hsum : length j + length k ≤ ∑ i, length i := by
    simpa [Finset.sum_insert, different] using
      (Finset.sum_le_sum_of_subset_of_nonneg (f := length)
        (Finset.subset_univ ({j, k} : Finset (Fin 3))) (fun i _ _ => nonnegative i))
  unfold tripodScore at positiveJ positiveK
  linarith

theorem collapsed_factor_excludes_positive_score (loss : ℝ → ℝ) (score : ℝ)
    (derivative : HasDerivWithinAt loss (-2 * score) (Set.Ici 0) 0)
    (minimum : ∀ t, 0 ≤ t → loss 0 ≤ loss t) : score ≤ 0 := by
  have hmin : IsMinOn loss (Set.Ici 0) 0 := fun t ht => minimum t ht
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Ici (0 : ℝ)).segment_subset (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr zero_le_one))
  have hn := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg derivative.hasFDerivWithinAt htangent
  simp at hn
  linarith

theorem refinement_implies_positive_score (loss : ℝ → ℝ) (score point : ℝ)
    (convexBound : ∀ t, 0 ≤ t → loss 0 - 2 * score * t + t ^ 2 ≤ loss t)
    (pointPositive : 0 < point) (minimum : loss point ≤ loss 0) : 0 < score := by
  by_contra notPositive
  have hmul := mul_nonneg (neg_nonneg.mpr (le_of_not_gt notPositive)) pointPositive.le
  have hsquare := sq_pos_of_pos pointPositive
  linarith [convexBound point pointPositive.le]

theorem topology_error_event_inclusion {Ω V : Type*}
    (wrong outside : Ω → ℕ → Prop) (foldWrong : V → Ω → ℕ → Prop) (n : ℕ)
    (localReduction : ∀ x m, wrong x m → ¬ outside x m → ∃ v, foldWrong v x m) :
    everAfter wrong n ⊆ everAfter outside n ∪ ⋃ v, everAfter (foldWrong v) n := by
  rintro x ⟨m, hnm, hm⟩
  by_cases h : outside x m
  · exact Or.inl ⟨m, hnm, h⟩
  · obtain ⟨v, hv⟩ := localReduction x m hm h
    exact Or.inr (Set.mem_iUnion.mpr ⟨v, m, hnm, hv⟩)

theorem topology_error_union_bound {Ω V : Type*}
    [MeasurableSpace Ω] [Fintype V] (μ : Measure Ω)
    (wrong outside : Ω → ℕ → Prop) (foldWrong : V → Ω → ℕ → Prop) (n : ℕ)
    (localReduction : ∀ x m, wrong x m → ¬ outside x m → ∃ v, foldWrong v x m)
    (riskBudget : ℝ≥0∞) (foldBudget : V → ℝ≥0∞)
    (chartBound : μ (everAfter outside n) ≤ riskBudget)
    (foldBound : ∀ v, μ (everAfter (foldWrong v) n) ≤ foldBudget v) :
    μ (everAfter wrong n) ≤ riskBudget + ∑ v, foldBudget v := by
  calc
    _ ≤ μ (everAfter outside n ∪ ⋃ v, everAfter (foldWrong v) n) :=
      measure_mono (topology_error_event_inclusion wrong outside foldWrong n localReduction)
    _ ≤ μ (everAfter outside n) + μ (⋃ v, everAfter (foldWrong v) n) := measure_union_le _ _
    _ ≤ riskBudget + ∑ v, foldBudget v := by
      apply add_le_add chartBound
      have hi := measure_iUnion_le (μ := μ) (fun v => everAfter (foldWrong v) n)
      rw [tsum_fintype] at hi
      exact hi.trans (Finset.sum_le_sum fun v _ => foldBound v)

theorem product_map_likelihood {V : Type*} [Fintype V]
    (weight : V → Bool → ℝ) (nonnegative : ∀ v bit, 0 ≤ weight v bit)
    (best : V → Bool) (pointwiseBest : ∀ v bit, weight v bit ≤ weight v (best v)) :
    ∀ candidate : V → Bool,
      (∏ v, weight v (candidate v)) ≤ ∏ v, weight v (best v) := by
  intro candidate
  exact Finset.prod_le_prod₀ (fun v _ => nonnegative v _) (fun v _ => pointwiseBest v _)

theorem affinity_lower_bound {ι : Type*} (states : Finset ι) (left right : ι → ℝ)
    (leftNonnegative : ∀ i ∈ states, 0 ≤ left i)
    (rightNonnegative : ∀ i ∈ states, 0 ≤ right i)
    (leftMass : ∑ i ∈ states, left i = 1)
    (rightMass : ∑ i ∈ states, right i = 1) :
    (∑ i ∈ states, Real.sqrt (left i * right i)) ^ 2 / 4 ≤
      (∑ i ∈ states, min (left i) (right i)) / 2 := by
  have hmin : ∀ i ∈ states, 0 ≤ min (left i) (right i) := fun i hi =>
    le_min (leftNonnegative i hi) (rightNonnegative i hi)
  have hmax : ∀ i ∈ states, 0 ≤ max (left i) (right i) := fun i hi =>
    (leftNonnegative i hi).trans (le_max_left _ _)
  have hprod (i : ι) : min (left i) (right i) * max (left i) (right i) = left i * right i := by
    rcases le_total (left i) (right i) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul states hmin hmax
      (r := fun i => Real.sqrt (left i * right i)) fun i hi => by
        rw [Real.sq_sqrt (mul_nonneg (leftNonnegative i hi) (rightNonnegative i hi)), hprod]
  have hbound : ∑ i ∈ states, max (left i) (right i) ≤ 2 := by
    calc
      _ ≤ ∑ i ∈ states, (left i + right i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact max_le (le_add_of_nonneg_right (rightNonnegative i hi))
          (le_add_of_nonneg_left (leftNonnegative i hi))
      _ = 2 := by rw [Finset.sum_add_distrib, leftMass, rightMass]; norm_num
  have hscaled := mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg hmin)
  linarith

private theorem binomialMass_flip (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    binomialMass n k (1 - p) = binomialMass n (n - k) p := by
  unfold binomialMass
  rw [Nat.choose_symm hk, show n - (n - k) = k by omega, sub_sub_cancel]
  ring

private theorem binomialMass_le_flip (n k : ℕ) (p : ℝ)
    (halfLe : 1 / 2 ≤ p) (leOne : p ≤ 1) (hk : k ≤ n - k) :
    binomialMass n k p ≤ binomialMass n k (1 - p) := by
  have pNonnegative : 0 ≤ p := by linarith
  have qNonnegative : 0 ≤ 1 - p := sub_nonneg.mpr leOne
  have baseLe : 1 - p ≤ p := by linarith
  set extra := n - k - k
  have hpow : (1 - p) ^ extra ≤ p ^ extra := pow_le_pow_left₀ qNonnegative baseLe _
  have decomp : n - k = k + extra := by omega
  unfold binomialMass
  rw [sub_sub_cancel, decomp, pow_add, pow_add]
  have commonNonnegative : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ k := by positivity
  convert mul_le_mul_of_nonneg_left hpow commonNonnegative using 1 <;> ring

private theorem binomial_mass_sums_to_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomialMass n k p = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  unfold binomialMass
  ring

private theorem binomial_affinity_square (n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ 1 - p) :
    (∑ k ∈ Finset.range (n + 1),
      Real.sqrt (binomialMass n k p * binomialMass n k (1 - p))) ^ 2 =
      (4 * p * (1 - p)) ^ n := by
  let scale := Real.sqrt (p * (1 - p))
  have scaleNonnegative : 0 ≤ scale := Real.sqrt_nonneg _
  have scaleSquare : scale ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp hq)
  have term (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      Real.sqrt (binomialMass n k p * binomialMass n k (1 - p)) =
        (n.choose k : ℝ) * scale ^ n := by
    have hk_le : k ≤ n := by simpa using hk
    have repr : binomialMass n k p * binomialMass n k (1 - p) =
        ((n.choose k : ℝ) * scale ^ n) ^ 2 := by
      unfold binomialMass
      rw [sub_sub_cancel, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, scaleSquare]
      have partition : (p * (1 - p)) ^ n =
          p ^ k * p ^ (n - k) * ((1 - p) ^ k * (1 - p) ^ (n - k)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hk_le, mul_pow]
      rw [partition]
      ring
    rw [repr, Real.sqrt_sq (by positivity)]
  have sumChoose : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ = (((2 : ℝ) ^ n) * scale ^ n) ^ 2 := by
      rw [Finset.sum_congr rfl term, ← Finset.sum_mul, sumChoose]
    _ = ((2 : ℝ) * scale) ^ (n * 2) := by rw [pow_mul, mul_pow (2 : ℝ) scale n]
    _ = _ := by
      rw [mul_comm n 2, pow_mul]
      congr 1
      rw [mul_pow, scaleSquare]
      ring

private theorem binomial_overlap (n : ℕ) (p : ℝ) (halfLe : 1 / 2 ≤ p) (leOne : p ≤ 1) :
    (∑ k ∈ Finset.range (n + 1), min (binomialMass n k p) (binomialMass n k (1 - p))) =
      2 * oneFactorError n p := by
  let indices := Finset.range (n + 1)
  let lower := indices.filter fun k => 2 * k < n
  let upper := indices.filter fun k => n < 2 * k
  let tie := indices.filter fun k => 2 * k = n
  have hsplit :
      (∑ k ∈ indices, min (binomialMass n k p) (binomialMass n k (1 - p))) =
        (∑ k ∈ lower, binomialMass n k p) +
          (∑ k ∈ upper, binomialMass n k (1 - p)) + ∑ k ∈ tie, binomialMass n k p := by
    simp only [lower, upper, tie, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := by simpa [indices] using hk
    rcases lt_trichotomy (2 * k) n with below | same | above
    · have order := binomialMass_le_flip n k p halfLe leOne (by omega)
      simp [below, not_lt.mpr below.le, below.ne, min_eq_left order]
    · have hkEq : n - k = k := by omega
      rw [binomialMass_flip n k p hk_le, hkEq]
      simp [same]
    · have hkComp : n - k ≤ n := by omega
      have hkLeComp : n - k ≤ n - (n - k) := by omega
      have order := binomialMass_le_flip n (n - k) p halfLe leOne hkLeComp
      rw [binomialMass_flip n (n - k) p hkComp, show n - (n - k) = k by omega] at order
      rw [← binomialMass_flip n k p hk_le] at order
      simp [above, not_lt.mpr above.le, above.ne', min_eq_right order]
  have hupper :
      (∑ k ∈ upper, binomialMass n k (1 - p)) = ∑ k ∈ lower, binomialMass n k p := by
    refine Finset.sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [upper, lower, indices, Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k hk
      simp only [upper, lower, indices, Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k hk
      simp only [upper, indices, Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [lower, indices, Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [upper, indices, Finset.mem_filter, Finset.mem_range] at hk
      exact binomialMass_flip n k p (by omega)
  have hlower : lower = Finset.range ((n + 1) / 2) := by
    ext k
    simp only [lower, indices, Finset.mem_filter, Finset.mem_range]
    omega
  have htie :
      (∑ k ∈ tie, binomialMass n k p) =
        if n % 2 = 0 then binomialMass n (n / 2) p else 0 := by
    by_cases even : n % 2 = 0
    · have heq : tie = {n / 2} := by
        ext k
        simp only [tie, indices, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      simp [even, heq]
    · have heq : tie = ∅ := by
        ext k
        simp only [tie, indices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]
        omega
      simp [even, heq]
  change (∑ k ∈ indices, min (binomialMass n k p) (binomialMass n k (1 - p))) = _
  rw [hsplit, hupper, hlower, htie, oneFactorError]
  split_ifs <;> ring

theorem affinity_moment_lower_bound (n : ℕ) (p : ℝ)
    (halfLe : 1 / 2 ≤ p) (leOne : p ≤ 1) :
    (4 * p * (1 - p)) ^ n / 4 ≤ oneFactorError n p := by
  have hp : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr leOne
  have hn (k : ℕ) : 0 ≤ binomialMass n k p := by unfold binomialMass; positivity
  have hn' (k : ℕ) : 0 ≤ binomialMass n k (1 - p) := by
    unfold binomialMass
    rw [sub_sub_cancel]
    positivity
  have h := affinity_lower_bound (Finset.range (n + 1)) (binomialMass n · p)
      (binomialMass n · (1 - p)) (fun k _ => hn k) (fun k _ => hn' k)
      (binomial_mass_sums_to_one n p) (binomial_mass_sums_to_one n (1 - p))
  rw [binomial_affinity_square n p hp hq, binomial_overlap n p halfLe leOne] at h
  linarith

theorem exact_crossing_reflection (n : ℕ) (p : ℝ)
    (positive : 0 < p) (_lessOne : p < 1) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => n < 2 * k),
      binomialMass n k p * ((1 - p) / p) ^ (2 * k - n)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k < n), binomialMass n k p := by
  refine Finset.sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk_le : k ≤ n := by omega
    have complement : n - (n - k) = k := by omega
    have factor : n - k + (2 * k - n) = k := by omega
    have hp_power : p ^ k = p ^ (n - k) * p ^ (2 * k - n) := by
      rw [← pow_add, factor]
    have hq_power : (1 - p) ^ k = (1 - p) ^ (n - k) * (1 - p) ^ (2 * k - n) := by
      rw [← pow_add, factor]
    unfold binomialMass
    rw [complement, Nat.choose_symm hk_le, hp_power, hq_power, div_pow]
    field_simp [positive.ne']

theorem mixed_direction_witness :
    (3 / 10 : ℝ) - 2 / 5 < 0 ∧ (2 / 5 : ℝ) - 2 * (3 / 10) < 0 ∧
      0 < 3 / (5 * Real.sqrt 2) - 2 / 5 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 2 < 3 / 2 := by nlinarith
  apply sub_pos.mpr
  apply (lt_div_iff₀ (mul_pos (by norm_num) hs)).2
  nlinarith

end TopologyRecovery
