import SequenceRebirth.Feasibility

noncomputable section
open scoped BigOperators

namespace SequenceRebirth

theorem binomialLength_nonneg (L n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialLength L p n := by
  unfold binomialLength
  positivity

theorem binomialLength_pos (L n : ℕ) (hn : n ≤ L) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 0 < binomialLength L p n := by
  have hc : (0 : ℝ) < L.choose n := by exact_mod_cast Nat.choose_pos hn
  unfold binomialLength
  positivity

theorem binomialLength_zero_above (L n : ℕ) (hn : L < n) (p : ℝ) :
    binomialLength L p n = 0 := by
  simp [binomialLength, Nat.choose_eq_zero_of_lt hn]

theorem binomialLength_sum (L : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n) = 1 := by
  have he := add_pow p (1 - p) L
  have hsum : (∑ n ∈ Finset.range (L + 1), binomialLength L p n) =
      (p + (1 - p)) ^ L := by
    rw [he]
    apply Finset.sum_congr rfl
    intro n hn
    unfold binomialLength
    ring
  simpa using hsum

theorem binomialLength_successor (L n : ℕ) (hn : n ≤ L) (p : ℝ) :
    ((n : ℝ) + 1) * (1 - p) * binomialLength L p (n + 1) =
      ((L : ℝ) - n) * p * binomialLength L p n := by
  by_cases he : n = L
  · subst n
    simp [binomialLength]
  · have hlt : n < L := lt_of_le_of_ne hn he
    have hexp : L - n = (L - (n + 1)) + 1 := by omega
    have hchoose : (L.choose (n + 1) : ℝ) * (n + 1) =
        (L.choose n : ℝ) * ((L : ℝ) - n) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq L n)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn] using h
    unfold binomialLength
    rw [hexp, pow_succ, pow_succ]
    nlinarith [congrArg (fun z : ℝ => z * p ^ n * (1 - p) ^ (L - (n + 1)) * p * (1 - p)) hchoose]

theorem binomialHazard_nonneg (L n : ℕ) (hn : n ≤ L)
    {death p : ℝ} (hd : 0 ≤ death) (hp1 : p < 1) :
    0 ≤ binomialHazard L death p n := by
  have hn' : (n : ℝ) ≤ L := by exact_mod_cast hn
  unfold binomialHazard
  positivity

theorem binomial_stationary_balance (L n : ℕ) (hn : n ≤ L)
    (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    deletionDrift death (binomialLength L p) n + death * L * binomialLength L p n -
      binomialLength L p n * binomialHazard L death p n = 0 := by
  have hden : 1 - p ≠ 0 := ne_of_gt (by linarith)
  have hr := binomialLength_successor L n hn p
  unfold deletionDrift binomialHazard
  apply (mul_right_cancel₀ hden)
  field_simp [hden]
  nlinarith [congrArg (fun z : ℝ => death * z) hr]

theorem binomial_mean_hazard (L : ℕ) (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * binomialHazard L death p n) = death * L := by
  apply mean_rebirth_rate death (death * L) (binomialLength L p) (binomialHazard L death p) L
  · exact binomialLength_zero_above L (L + 1) (by omega) p
  · exact binomialLength_sum L p
  · intro n hn
    exact binomial_stationary_balance L n hn death hp1

theorem exponent_hazard_identity (L n : ℕ) (death : ℝ) {p : ℝ} (hp : p ≠ 1) :
    death * n + binomialHazard L death p n =
      globalExponent L death p - growthExponent death p * n := by
  unfold binomialHazard globalExponent growthExponent
  field_simp [sub_ne_zero.mpr (Ne.symm hp)]
  <;> ring

theorem weights_initial (L : ℕ) (death p : ℝ) :
    surviveWeight death p 0 = 1 ∧ eraseWeight death p 0 = 0 ∧
      globalWeight L death p 0 = 1 := by
  simp [surviveWeight, eraseWeight, globalWeight]

theorem weights_nonneg (L : ℕ) {death p t : ℝ}
    (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    0 < globalWeight L death p t ∧ 0 < surviveWeight death p t ∧
      0 ≤ eraseWeight death p t := by
  have hu : 0 ≤ growthExponent death p := by unfold growthExponent; positivity
  have he : 1 ≤ surviveWeight death p t := by
    exact Real.one_le_exp (mul_nonneg hu ht)
  refine ⟨Real.exp_pos _, Real.exp_pos _, ?_⟩
  unfold eraseWeight
  positivity

theorem erase_survive_relation {death p t : ℝ} (hp : p ≠ 0) :
    p * eraseWeight death p t = (1 - p) * (surviveWeight death p t - 1) := by
  unfold eraseWeight
  field_simp

theorem newborn_transform {death p t z : ℝ} (hp : p ≠ 0) :
    (1 - p) + p * (eraseWeight death p t + surviveWeight death p t * z) =
      surviveWeight death p t * ((1 - p) + p * z) := by
  have h := erase_survive_relation (death := death) (t := t) hp
  nlinarith

theorem surviveWeight_add (death p s t : ℝ) :
    surviveWeight death p (s + t) = surviveWeight death p s * surviveWeight death p t := by
  simp [surviveWeight, mul_add, Real.exp_add]

theorem eraseWeight_add {death p s t : ℝ} (hp : p ≠ 0) :
    eraseWeight death p (s + t) = eraseWeight death p s +
      surviveWeight death p s * eraseWeight death p t := by
  unfold eraseWeight
  rw [surviveWeight_add]
  field_simp
  <;> ring

theorem globalWeight_add (L : ℕ) (death p s t : ℝ) :
    globalWeight L death p (s + t) = globalWeight L death p s * globalWeight L death p t := by
  simp [globalWeight, mul_add, Real.exp_add]

theorem equilibrium_decay (L : ℕ) (death t : ℝ) {p : ℝ} (hp1 : p < 1) :
    globalWeight L death p t * surviveWeight death p t ^ L =
      Real.exp (-death * L * t) := by
  unfold globalWeight surviveWeight globalExponent growthExponent
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  field_simp [ne_of_gt (show 0 < 1 - p by linarith)]
  <;> ring

theorem per_site_weight_bound {death p t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    surviveWeight death p t + eraseWeight death p t ≤
      Real.exp (death * t / (1 - p)) := by
  have hj := Real.convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (death * t / (1 - p)))
    (show 0 ≤ 1 - p by linarith) (le_of_lt hp) (by ring : 1 - p + p = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hj
  have harg : p * (death * t / (1 - p)) = growthExponent death p * t := by
    unfold growthExponent
    ring
  rw [harg] at hj
  have hr := erase_survive_relation (death := death) (t := t) (ne_of_gt hp)
  dsimp only [surviveWeight] at hr
  change Real.exp (growthExponent death p * t) + eraseWeight death p t ≤ _
  change _ ≤ (1 - p) + p * Real.exp (death * t / (1 - p)) at hj
  nlinarith

theorem noRebirthSurvival_le_one (L n : ℕ) (hn : n ≤ L)
    {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    noRebirthSurvival (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) n ≤ 1 := by
  have hw := weights_nonneg L hd hp hp1 ht
  have hbase : 0 ≤ surviveWeight death p t + eraseWeight death p t :=
    add_nonneg (le_of_lt hw.2.1) hw.2.2
  have hv : 0 ≤ death * t / (1 - p) := by positivity
  have hb := per_site_weight_bound (death := death) (t := t) hp hp1
  have hpw := pow_le_pow_left₀ hbase hb n
  have hn' : (n : ℝ) ≤ L := by exact_mod_cast hn
  unfold noRebirthSurvival
  calc
    _ ≤ globalWeight L death p t * Real.exp (death * t / (1 - p)) ^ n :=
      mul_le_mul_of_nonneg_left hpw (le_of_lt hw.1)
    _ = Real.exp (((n : ℝ) - L) * (death * t / (1 - p))) := by
      unfold globalWeight globalExponent
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv)

theorem binomialLength_pgf (L : ℕ) (p z : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n * z ^ n) =
      ((1 - p) + p * z) ^ L := by
  rw [add_comm (1 - p), add_pow]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [binomialLength, mul_pow]
  ring

theorem positive_length_flow_asymmetry (L : ℕ) (hL : 2 ≤ L)
    {death p : ℝ} (hd : 0 < death) (hp : 0 < p) (hp1 : p < 1) :
    binomialLength L p L * lengthEventRate L death p L 0 <
      binomialLength L p 0 * lengthEventRate L death p 0 L := by
  have hL0 : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hp0 := binomialLength_pos L 0 (by omega) hp hp1
  have hpL := binomialLength_pos L L le_rfl hp hp1
  have h01 : ¬0 = L + 1 := by omega
  have hL1 : ¬L = 0 + 1 := by omega
  simp only [lengthEventRate, if_neg h01, if_neg hL1, binomialHazard,
    Nat.cast_zero, sub_self, sub_zero, mul_zero, zero_div, zero_add, add_zero]
  positivity

end SequenceRebirth
