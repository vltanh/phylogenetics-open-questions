import EqualEdgeFitch.Defs

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitch

private theorem patterns_nodup (n : ℕ) : (patterns n).Nodup := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    rw [patterns, List.nodup_flatMap]
    constructor
    · intro w _
      exact List.nodup_range.map (fun a b h => by simpa using h)
    · refine ih.imp ?_
      intro w v hne l hw hv
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hw
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hv
      exact hne (List.append_inj_left' (ha.trans hb.symm) rfl)

/-- The generator enumerates Bell(7) canonical equality patterns, without duplicates. -/
theorem history_count : histories.card = 877 ∧ (patterns 6).Nodup := by
  refine ⟨?_, patterns_nodup 6⟩
  rw [histories, List.toFinset_card_of_nodup (patterns_nodup 6)]
  decide +kernel

theorem pattern_bounds : ∀ w ∈ histories,
    w.length = 7 ∧ maxLabel w < 7 ∧ changes w < 7 ∧
    0 < (rootSet w).card ∧ (rootSet w).card ≤ 4 := by
  simp only [histories, List.mem_toFinset]
  decide +kernel

/-- No integer truncation is hidden in the tie payoff. -/
theorem payoff_exact : ∀ w ∈ histories,
    (score w : ℚ) / 12 =
      if 0 ∈ rootSet w then 1 / ((rootSet w).card : ℚ) else 0 := by
  intro w hw
  obtain ⟨hp, hu⟩ := (pattern_bounds w hw).2.2.2
  unfold score
  split
  · interval_cases (rootSet w).card <;> norm_num
  · norm_num

theorem score_histogram_exact : ∀ a : Key, histogram a = scoreTable a := by
  simp only [histogram, histories, List.sum_toFinset _ (patterns_nodup 6)]
  decide +kernel

theorem mass_histogram_exact : ∀ a : Key, massHistogram a = massTable a := by
  simp only [massHistogram, histories, List.sum_toFinset _ (patterns_nodup 6)]
  decide +kernel

lemma weight_key (r : ℕ) (q p : ℝ) (w : List ℕ) (hw : w ∈ histories) :
    weight r q p w = (multiplicity r (key w).1.val : ℝ) *
      q ^ (6 - (key w).2.val) * p ^ (key w).2.val := by
  have hb := pattern_bounds w hw
  simp [weight, key, Nat.mod_eq_of_lt hb.2.1, Nat.mod_eq_of_lt hb.2.2.1]

/-- Regrouping is over actual Fitch payoffs of canonical vertex histories. -/
theorem accuracy_grouped (r : ℕ) (q p : ℝ) :
    accuracyRaw r q p =
      (∑ a : Key, (histogram a : ℝ) * (multiplicity r a.1.val : ℝ) *
        q ^ (6 - a.2.val) * p ^ a.2.val) / 12 := by
  let g : Key → ℝ := fun a => (multiplicity r a.1.val : ℝ) *
    q ^ (6 - a.2.val) * p ^ a.2.val
  have hsum : (∑ a : Key, (histogram a : ℝ) * g a) =
      ∑ w ∈ histories, (score w : ℝ) * g (key w) := by
    simp only [histogram, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  calc
    accuracyRaw r q p =
        (∑ w ∈ histories, (score w : ℝ) * g (key w)) / 12 := by
          unfold accuracyRaw
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro w hw
          dsimp [g]
          rw [← weight_key r q p w hw]
          ring
    _ = (∑ a : Key, (histogram a : ℝ) * g a) / 12 := by rw [hsum]
    _ = _ := by congr 1; apply Finset.sum_congr rfl; intro a ha; dsimp [g]; ring

theorem mass_grouped (r : ℕ) (q p : ℝ) :
    mass r q p = ∑ a : Key, (massHistogram a : ℝ) *
      (multiplicity r a.1.val : ℝ) * q ^ (6 - a.2.val) * p ^ a.2.val := by
  let g : Key → ℝ := fun a => (multiplicity r a.1.val : ℝ) *
    q ^ (6 - a.2.val) * p ^ a.2.val
  have hsum : (∑ a : Key, (massHistogram a : ℝ) * g a) =
      ∑ w ∈ histories, g (key w) := by
    simp only [massHistogram, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, Finset.sum_mul, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm]
    simp
  calc
    mass r q p = ∑ w ∈ histories, g (key w) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro w hw
      exact weight_key r q p w hw
    _ = ∑ a : Key, (massHistogram a : ℝ) * g a := hsum.symm
    _ = _ := by apply Finset.sum_congr rfl; intro a ha; dsimp [g]; ring

lemma multiplicity_polynomial (r : ℕ) (hr : 2 ≤ r) (k : Fin 7) :
    (multiplicity r k.val : ℝ) = falling r k := by
  by_cases hl : 7 ≤ r
  · have h1 : 1 ≤ r := by omega
    have h2 : 2 ≤ r := by omega
    have h3 : 3 ≤ r := by omega
    have h4 : 4 ≤ r := by omega
    have h5 : 5 ≤ r := by omega
    have h6 : 6 ≤ r := by omega
    fin_cases k <;>
      norm_num [multiplicity, falling, Finset.prod_range_succ,
        Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3,
        Nat.cast_sub h4, Nat.cast_sub h5, Nat.cast_sub h6] <;> ring
  · have hu : r ≤ 6 := by omega
    interval_cases r <;> fin_cases k <;> norm_num [multiplicity, falling]

lemma mass_polynomial (r q p : ℝ) :
    (∑ a : Key, (massTable a : ℝ) * falling r a.1 *
      q ^ (6 - a.2.val) * p ^ a.2.val) = (q + (r-1)*p)^6 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, massTable, massRows, falling]
  ring

theorem normalized_mass (r : ℕ) (hr : 2 ≤ r) (q p : ℝ)
    (hn : q + ((r : ℝ)-1)*p = 1) : mass r q p = 1 := by
  rw [mass_grouped]
  simp_rw [mass_histogram_exact, multiplicity_polynomial r hr]
  rw [mass_polynomial, hn]
  norm_num

theorem weights_nonnegative (r : ℕ) (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (w : List ℕ) : 0 ≤ weight r q p w := by
  unfold weight
  positivity

end EqualEdgeFitch
