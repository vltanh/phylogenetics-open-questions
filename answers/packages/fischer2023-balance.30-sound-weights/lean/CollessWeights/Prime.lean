module

public import CollessWeights.Defs

@[expose] public section
namespace CollessWeights
open scoped BigOperators

theorem primeAt_prime (d : ℕ) : Nat.Prime (primeAt d) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem nth_prime_step (j : ℕ) :
    Nat.nth Nat.Prime (j+1) ≤ 2 * Nat.nth Nat.Prime j := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  obtain ⟨p, hprime, hlt, hle⟩ := Nat.bertrand _ hp.ne_zero
  exact ((Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hprime).2 hlt).trans hle

theorem primeAt_le_power (d : ℕ) (hd : 1 ≤ d) : primeAt d ≤ 2^d := by
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1, by omega⟩
  change Nat.nth Nat.Prime (j+1-1) ≤ 2^(j+1)
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => norm_num [Nat.nth_prime_zero_eq_two]
  | succ j ih =>
      calc
        _ ≤ 2 * Nat.nth Nat.Prime j := nth_prime_step j
        _ ≤ 2 * 2^(j+1) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by simp [pow_succ, Nat.mul_comm]

theorem prime_weight_nonneg (d : ℕ) : 0 ≤ primeWeight d := by
  unfold primeWeight
  split
  · exact Real.log_nonneg (by exact_mod_cast (primeAt_prime d).one_le)
  · rfl

theorem prime_growth : CombGrowth primeWeight := by
  intro k hk
  have hstep : primeAt k ≤ 2 * primeAt (k-1) := by
    have he : k-1 = (k-1-1)+1 := by omega
    simpa only [primeAt, ← he] using nth_prime_step (k-1-1)
  have h2 : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
  have hprev : (0:ℝ) < primeAt (k-1) := by exact_mod_cast (primeAt_prime (k-1)).pos
  have hlt : (primeAt k : ℝ) < primeAt (k-1) * primeAt 2 := by
    have hn : primeAt k < primeAt (k-1) * primeAt 2 := by
      rw [h2]
      have hp := (primeAt_prime (k-1)).pos
      omega
    exact_mod_cast hn
  have hpos : (0:ℝ) < primeAt k := by exact_mod_cast (primeAt_prime k).pos
  have hpos2 : (0:ℝ) < primeAt 2 := by norm_num [h2]
  have hlog := Real.log_lt_log hpos hlt
  rw [Real.log_mul hprev.ne' hpos2.ne'] at hlog
  simp only [primeWeight, if_pos (show 2 ≤ k by omega), if_pos (show 2 ≤ k-1 by omega),
    if_pos (show 2 ≤ (2:ℕ) by decide)]
  exact ⟨Real.log_pos (by exact_mod_cast (primeAt_prime k).one_lt), hlog⟩

theorem code_is_size (T : Tree) (hT : Valid T) :
    Real.exp (fsize primeWeight T) = (code T : ℝ) := by
  induction T with
  | node d children ih =>
      have hchild := hT.2
      rw [fsize, Real.exp_add, Real.exp_sum, code, Nat.cast_mul, Nat.cast_prod]
      congr 1
      · unfold primeWeight
        split
        · exact Real.exp_log (by exact_mod_cast (primeAt_prime d).pos)
        · simp
      · exact Finset.prod_congr rfl (fun i _ => ih i (hchild i))

theorem leaves_positive (T : Tree) (hT : Valid T) : 1 ≤ leaves T := by
  induction T with
  | node d children ih =>
      rcases hT.1 with hd | hd
      · simp [leaves, hd]
      · have hi : 0 < d := by omega
        rw [leaves, if_neg (Nat.ne_of_gt hi)]
        exact (ih ⟨0,hi⟩ (hT.2 _)).trans
          (Finset.single_le_sum (f := fun i : Fin d => leaves (children i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0,hi⟩ : Fin d)))

theorem code_bound (T : Tree) (hT : Valid T) :
    1 ≤ code T ∧ code T ≤ 2^(2*(leaves T - 1)) := by
  induction T with
  | node d children ih =>
      rcases hT.1 with hd | hd
      · subst d
        simp [code, leaves]
      · have hn : d ≠ 0 := by omega
        have hl (i : Fin d) := leaves_positive (children i) (hT.2 i)
        have hcode (i : Fin d) := ih i (hT.2 i)
        rw [code, if_pos hd, leaves, if_neg hn]
        constructor
        · exact Nat.mul_pos (primeAt_prime d).pos
            (Finset.prod_pos (fun i _ => (hcode i).1))
        · have hsum : (∑ i : Fin d, 2*(leaves (children i)-1)) =
              2*((∑ i : Fin d, leaves (children i))-d) := by
            rw [← Finset.mul_sum, Finset.sum_tsub_distrib _ (fun i _ => hl i)]
            simp
          have hs : d ≤ ∑ i : Fin d, leaves (children i) := by
            simpa using (Finset.sum_le_sum (s := Finset.univ)
              (f := fun _ : Fin d => 1) (g := fun i => leaves (children i)) (fun i _ => hl i))
          calc
            _ ≤ 2^d * (∏ i : Fin d, 2^(2*(leaves (children i)-1))) :=
              Nat.mul_le_mul (primeAt_le_power d (by omega))
                (Finset.prod_le_prod' fun i _ => (hcode i).2)
            _ = 2^(d+2*((∑ i : Fin d, leaves (children i))-d)) := by
              rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_add]
            _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem log_gap_of_codes (a b U : ℕ) (ha : 1 ≤ a) (hab : a < b) (hU : b ≤ U) :
    (1:ℝ)/(U:ℝ) ≤ Real.log ↑b - Real.log ↑a := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have hU' : (b:ℝ) ≤ U := by exact_mod_cast hU
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at hlog
  calc
    _ ≤ (1:ℝ)/b := div_le_div_of_nonneg_left zero_le_one hb0 hU'
    _ ≤ 1 - (a:ℝ)/b := by
      have he : 1 - (a:ℝ)/b = ((b:ℝ)-a)/b := by rw [sub_div, div_self hb0.ne']
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) hb0.le
    _ ≤ _ := by linarith

theorem prime_gap (n : ℕ) (T U : Tree) (hT : Valid T) (hU : Valid U)
    (bt : leaves T ≤ n) (bu : leaves U ≤ n)
    (different : fsize primeWeight T ≠ fsize primeWeight U) :
    (1:ℝ)/2^(2*(n-1)) ≤ |fsize primeWeight T - fsize primeWeight U| := by
  have ht : Real.log (code T : ℝ) = fsize primeWeight T := by
    rw [← code_is_size T hT, Real.log_exp]
  have hu : Real.log (code U : ℝ) = fsize primeWeight U := by
    rw [← code_is_size U hU, Real.log_exp]
  have hd : code T ≠ code U := by
    intro he
    exact different (ht.symm.trans (by simpa only [he] using hu))
  have hbt : code T ≤ 2^(2*(n-1)) :=
    (code_bound T hT).2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hbu : code U ≤ 2^(2*(n-1)) :=
    (code_bound U hU).2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rcases lt_or_gt_of_ne hd with hl | hr
  · have h := log_gap_of_codes _ _ _ (code_bound T hT).1 hl hbu
    rw [ht,hu] at h
    push_cast at h
    rw [abs_sub_comm]
    exact h.trans (le_abs_self _)
  · have h := log_gap_of_codes _ _ _ (code_bound U hU).1 hr hbt
    rw [ht,hu] at h
    push_cast at h
    exact h.trans (le_abs_self _)

end CollessWeights
