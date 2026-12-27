module

public import HillRarefaction.Defs

@[expose] public section

namespace HillRarefaction

open scoped BigOperators

/-- The count of observations is the sum of the leaf multiplicities. -/
theorem card_obs {A : Type*} (t : Tree A) : Fintype.card (Obs t) = population t := by
  induction t with
  | leaf n a => exact Fintype.card_fin n
  | node a l r il ir =>
      change Fintype.card (Obs l ⊕ Obs r) = population l + population r
      rw [Fintype.card_sum, il, ir]

/-- Splitting a labelled subset at a fork loses no information. -/
def splitEquiv (α β : Type*) : Finset (α ⊕ β) ≃ Finset α × Finset β where
  toFun s := (s.toLeft, s.toRight)
  invFun p := p.1.disjSum p.2
  left_inv s := Finset.toLeft_disjSum_toRight
  right_inv p := by rcases p with ⟨s,t⟩; simp

/-- The leaf coefficient is obtained by counting actual labelled subsets. -/
theorem leaf_subset_sum {R : Type*} [CommSemiring R] (n m : ℕ) (g : ℕ → R) :
    (∑ s : Finset (Fin n), if s.card = m then g s.card else 0) =
      (n.choose m : R) * g m := by
  classical
  calc
    _ = ∑ s : Finset (Fin n), if s.card = m then g m else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      split_ifs with h
      · rw [h]
      · rfl
    _ = (n.choose m : R) * g m := by
      rw [← Finset.sum_filter]
      simp [Finset.univ_filter_card_eq, Finset.card_powersetCard,
        Finset.sum_const, nsmul_eq_mul]

/-- A count split has exactly one summand whenever a+b=m. -/
theorem delta_convolution {R : Type*} [CommSemiring R] (a b m : ℕ) (x y : R) :
    (if a + b = m then x * y else 0) =
      ∑ i ∈ Finset.range (m + 1),
        (if a = i then x else 0) * (if b = m - i then y else 0) := by
  classical
  by_cases h : a + b = m
  · rw [if_pos h]
    symm
    calc
      _ = (if a = a then x else 0) * (if b = m - a then y else 0) := by
        apply Finset.sum_eq_single a
        · intro i hi hia
          simp [Ne.symm hia]
        · intro ha
          exfalso
          apply ha
          simp only [Finset.mem_range]
          omega
      _ = x * y := by
        have hb : b = m - a := by omega
        simp [hb]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hai : a = i
    · have hi' : i ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      have hbi : b ≠ m - i := by omega
      simp [hbi]
    · simp [hai]

/-- Product samples grouped by their two sizes give the convolution. -/
theorem pair_convolution {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (c : α → ℕ) (d : β → ℕ) (u : α → R) (v : β → R) (m : ℕ) :
    (∑ p : α × β, if c p.1 + d p.2 = m then u p.1 * v p.2 else 0) =
      ∑ i ∈ Finset.range (m + 1),
        (∑ a, if c a = i then u a else 0) *
        (∑ b, if d b = m - i then v b else 0) := by
  classical
  simp only [Fintype.sum_prod_type]
  simp_rw [delta_convolution]
  calc
    _ = ∑ a, ∑ i ∈ Finset.range (m + 1), ∑ b,
        (if c a = i then u a else 0) * (if d b = m - i then v b else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (m + 1), ∑ a, ∑ b,
        (if c a = i then u a else 0) * (if d b = m - i then v b else 0) := by
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_mul_sum]

/-- The fork recurrence follows from the bijection, not from an independence assumption. -/
theorem node_subset_sum {A R : Type*} [CommSemiring R] (f : A → ℕ → R)
    (a : A) (l r : Tree A) (m : ℕ) :
    subsetSum f (.node a l r) m = f a m *
      ∑ i ∈ Finset.range (m + 1), subsetSum f l i * subsetSum f r (m - i) := by
  classical
  unfold subsetSum
  calc
    _ = ∑ p : Finset (Obs l) × Finset (Obs r),
        if p.1.card + p.2.card = m then
          f a m * weight f l p.1 * weight f r p.2 else 0 := by
      apply Fintype.sum_equiv (splitEquiv (Obs l) (Obs r))
      intro s
      have hc : s.toLeft.card + s.toRight.card = s.card :=
        Finset.card_toLeft_add_card_toRight
      simp only [splitEquiv, weight, Equiv.coe_fn_mk]
      change (if @Finset.card (Obs l ⊕ Obs r) s = m then
          f a s.card * weight f l s.toLeft * weight f r s.toRight else 0) =
        if s.toLeft.card + s.toRight.card = m then
          f a m * weight f l s.toLeft * weight f r s.toRight else 0
      by_cases hs : s.card = m
      · have ht : s.toLeft.card + s.toRight.card = m := hc.trans hs
        simp only [if_pos ht, hs, if_true]
      · have ht : s.toLeft.card + s.toRight.card ≠ m := fun h => hs (hc.symm.trans h)
        simp only [if_neg hs, if_neg ht]
    _ = f a m * (∑ p : Finset (Obs l) × Finset (Obs r),
        if p.1.card + p.2.card = m then
          weight f l p.1 * weight f r p.2 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp [mul_assoc]
    _ = _ := by rw [pair_convolution]

/-- The full pruning algorithm equals the weighted sum over all actual size-m subsets. -/
theorem table_correct {A R : Type*} [CommSemiring R] (f : A → ℕ → R)
    (t : Tree A) (m : ℕ) : table f t m = subsetSum f t m := by
  induction t generalizing m with
  | leaf n a => exact (leaf_subset_sum n m (f a)).symm
  | node a l r il ir =>
      rw [node_subset_sum, table]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [il, ir]

/-- The uniform rarefaction denominator counts the same actual subsets. -/
theorem subset_count {A : Type*} (t : Tree A) (m : ℕ) :
    (∑ s : Finset (Obs t), if s.card = m then (1 : ℝ) else 0) =
      ((population t).choose m : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp [Finset.univ_filter_card_eq, Finset.card_powersetCard, card_obs]

/-- A legitimate rarefaction depth has a strictly positive normalizer. -/
theorem normalizer_pos {A : Type*} (t : Tree A) (m : ℕ) (hm : m ≤ population t) :
    (0 : ℝ) < (population t).choose m := by
  exact_mod_cast Nat.choose_pos hm

/-- Exponentiating an additive statistic yields the local potential product. -/
theorem weight_exp_energy {A : Type*} (g : A → ℕ → ℝ) (r : ℝ)
    (t : Tree A) (s : Finset (Obs t)) :
    weight (fun a k => Real.exp (r * g a k)) t s = Real.exp (r * energy g t s) := by
  induction t with
  | leaf n a => rfl
  | node a l rr il ir =>
      simp only [weight, energy]
      rw [il, ir]
      simp [mul_add, Real.exp_add, mul_assoc]

/-- An exact moment transform for every real additive edge-count statistic. -/
theorem exponential_moment {A : Type*} (g : A → ℕ → ℝ) (r : ℝ)
    (t : Tree A) (m : ℕ) :
    table (fun a k => Real.exp (r * g a k)) t m / (population t).choose m =
      expectation t m (fun s => Real.exp (r * energy g t s)) := by
  rw [table_correct]
  unfold subsetSum expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [weight_exp_energy]

/-- Every real raw moment of Dbar1, including the mean and second moment. -/
theorem hill_one_moment_exact (t : Tree ℝ) (H r : ℝ) (m : ℕ) :
    hillOneMoment t H r m = expectation t m (fun s => (hillOne t H m s) ^ r) := by
  rw [hillOneMoment, exponential_moment]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs
  · simp only [hillOne, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rw [mul_comm]
  · rfl

/-- The variance formula uses the moment of Dbar1 itself. -/
theorem hill_one_variance_exact (t : Tree ℝ) (H : ℝ) (m : ℕ) :
    variance t m (hillOne t H m) =
      hillOneMoment t H 2 m - (hillOneMoment t H 1 m) ^ 2 := by
  rw [hill_one_moment_exact, hill_one_moment_exact]
  simp [variance, Real.rpow_two]

/-- The generic polynomial product encodes every additive integer statistic. -/
theorem weight_nat_monomial {A : Type*} (g : A → ℕ → ℕ)
    (t : Tree A) (s : Finset (Obs t)) :
    weight (fun a k => (Polynomial.monomial (g a k) 1 : Polynomial ℕ)) t s =
      Polynomial.monomial (natEnergy g t s) 1 := by
  induction t with
  | leaf n a => rfl
  | node a l r il ir =>
      simp only [weight, natEnergy]
      rw [il, ir]
      simp [Polynomial.monomial_mul_monomial]

/-- The generic histogram is derived from actual labelled subsets. -/
theorem nat_table_exact {A : Type*} (g : A → ℕ → ℕ) (t : Tree A) (m : ℕ) :
    natTable g t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (natEnergy g t s) 1 else 0 := by
  rw [natTable, table_correct]
  unfold subsetSum
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [weight_nat_monomial]

/-- Arbitrary responses can be evaluated from any additive-integer histogram. -/
theorem nat_response_exact {A : Type*} (g : A → ℕ → ℕ)
    (t : Tree A) (m : ℕ) (f : ℕ → ℝ) :
    histogramMap f (natTable g t m) / (population t).choose m =
      expectation t m (fun s => f (natEnergy g t s)) := by
  rw [nat_table_exact, map_sum]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [histogramMap]

/-- The polynomial product encodes the additive collision score. -/
theorem weight_score_monomial (t : Tree ℕ) (s : Finset (Obs t)) :
    weight (fun l k => (Polynomial.monomial (l * k ^ 2) 1 : Polynomial ℕ)) t s =
      Polynomial.monomial (score t s) 1 := by
  induction t with
  | leaf n l => rfl
  | node l a b ia ib =>
      simp only [weight, score]
      rw [ia, ib]
      simp [Polynomial.monomial_mul_monomial]

/-- The exact score polynomial is a sum over actual labelled subsets. -/
theorem score_table_exact (t : Tree ℕ) (m : ℕ) :
    scoreTable t m = ∑ s : Finset (Obs t),
      if s.card = m then Polynomial.monomial (score t s) 1 else 0 := by
  rw [scoreTable, table_correct]
  unfold subsetSum
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [weight_score_monomial]

/-- Each coefficient is the number of subsets having that exact score. -/
theorem score_coefficient_exact (t : Tree ℕ) (m z : ℕ) :
    (scoreTable t m).coeff z =
      ∑ s : Finset (Obs t), if s.card = m ∧ score t s = z then 1 else 0 := by
  classical
  rw [score_table_exact]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp_all [Polynomial.coeff_monomial, eq_comm]

/-- Every response of the score, nonlinear or otherwise, is evaluated from the same histogram. -/
theorem histogram_response_exact (t : Tree ℕ) (m : ℕ) (g : ℕ → ℝ) :
    histogramMap g (scoreTable t m) / (population t).choose m =
      expectation t m (fun s => g (score t s)) := by
  rw [score_table_exact, map_sum]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [histogramMap]

/-- All integer raw moments of Dbar2, in particular its mean and second moment. -/
theorem hill_two_moment_exact (t : Tree ℕ) (H m r : ℕ) :
    hillTwoMoment t H m r = expectation t m (fun s => hillTwo t H m s ^ r) := by
  exact histogram_response_exact t m (fun z => ((H : ℝ) * (m : ℝ) ^ 2 / z) ^ r)

/-- Exact variance of the reciprocal statistic. -/
theorem hill_two_variance_exact (t : Tree ℕ) (H m : ℕ) :
    variance t m (hillTwo t H m) =
      hillTwoMoment t H m 2 - (hillTwoMoment t H m 1) ^ 2 := by
  rw [hill_two_moment_exact, hill_two_moment_exact]
  simp [variance]

/-- Every sampled observation contributes exactly the common root-to-tip height. -/
theorem clock_mass (t : Tree ℕ) (H : ℕ) (hc : Clock t H) (s : Finset (Obs t)) :
    mass t s = H * s.card := by
  induction t generalizing H with
  | leaf n l => simpa [Clock, mass] using congrArg (fun x => x * s.card) hc
  | node l a b ia ib =>
      obtain ⟨h, rfl, ha, hb⟩ := hc
      have hcard := Finset.card_toLeft_add_card_toRight (u := s)
      simp only [mass]
      rw [ia h ha, ib h hb, Nat.add_mul, add_assoc, ← Nat.mul_add h, hcard]
      rfl

/-- Squaring a nonnegative integer count can only increase it. -/
theorem mass_le_score (t : Tree ℕ) (s : Finset (Obs t)) : mass t s ≤ score t s := by
  induction t with
  | leaf n l =>
      have hk : s.card ≤ s.card ^ 2 := by
        by_cases hz : s.card = 0
        · simp [hz]
        · have h1 : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hz
          simpa [pow_two] using Nat.mul_le_mul_left s.card h1
      exact Nat.mul_le_mul_left l hk
  | node l a b ia ib =>
      have hk : s.card ≤ s.card ^ 2 := by
        by_cases hz : s.card = 0
        · simp [hz]
        · have h1 : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hz
          simpa [pow_two] using Nat.mul_le_mul_left s.card h1
      have hl := Nat.mul_le_mul_left l hk
      simpa only [mass, score] using Nat.add_le_add (Nat.add_le_add hl (ia s.toLeft)) (ib s.toRight)

/-- Each descendant count is at most the whole sample count. -/
theorem score_le_card_mass (t : Tree ℕ) (s : Finset (Obs t)) :
    score t s ≤ s.card * mass t s := by
  induction t with
  | leaf n l => simp only [score, mass]; nlinarith
  | node l a b ia ib =>
      have ha := ia s.toLeft
      have hb := ib s.toRight
      have hca := Finset.card_toLeft_le (u := s)
      have hcb := Finset.card_toRight_le (u := s)
      have hma := Nat.mul_le_mul_right (mass a s.toLeft) hca
      have hmb := Nat.mul_le_mul_right (mass b s.toRight) hcb
      simp only [score, mass]
      calc
        _ ≤ l * s.card ^ 2 + s.card * mass a s.toLeft + s.card * mass b s.toRight :=
          Nat.add_le_add (Nat.add_le_add (le_refl _) (ha.trans hma)) (hb.trans hmb)
        _ = _ := by ring

/-- Sharp score bounds justify finite dense storage and exclude zero denominators. -/
theorem clock_score_bounds (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (s : Finset (Obs t)) :
    H * s.card ≤ score t s ∧ score t s ≤ H * s.card ^ 2 := by
  have hmass := clock_mass t H hc s
  have hlo := mass_le_score t s
  have hhi := score_le_card_mass t s
  constructor <;> nlinarith

theorem clock_score_pos (t : Tree ℕ) (H : ℕ) (hc : Clock t H)
    (hH : 0 < H) (s : Finset (Obs t)) (hs : 0 < s.card) : 0 < score t s := by
  exact lt_of_lt_of_le (Nat.mul_pos hH hs) (clock_score_bounds t H hc s).1

/-- The actual recursive operation budget is quadratic in sample size and linear in tree size. -/
theorem work_bound {A : Type*} (t : Tree A) (m : ℕ) :
    work t m ≤ 3 * nodes t * (m + 1) ^ 2 := by
  induction t with
  | leaf n a => simp only [work, nodes]; nlinarith
  | node a l r il ir => simp only [work, nodes]; nlinarith

/-- A two-tip actual input has the score distribution y^4 + 2y^2 at depth two. -/
theorem two_tip_distribution :
    scoreTable (.node 0 (.leaf 2 1) (.leaf 1 1)) 2 =
      Polynomial.monomial 4 1 + Polynomial.monomial 2 2 := by
  norm_num [scoreTable, table, Finset.sum_range_succ, Polynomial.monomial_mul_monomial]
  have hprod : Polynomial.monomial 1 (1 : ℕ) *
      (Polynomial.monomial 1 1 * (2 : Polynomial ℕ)) = Polynomial.monomial 2 2 := by
    have htwo : (2 : Polynomial ℕ) = Polynomial.monomial 0 2 := by simp
    rw [htwo, ← mul_assoc, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial] <;> norm_num
  rw [show (2 : Polynomial ℕ) * Polynomial.monomial 1 1 * Polynomial.monomial 1 1 =
    Polynomial.monomial 1 1 * (Polynomial.monomial 1 1 * 2) by ac_rfl, hprod, add_comm]

/-- The order-one values in the same two-tip sample are exactly one and two. -/
theorem two_tip_shannon_values :
    Real.exp (entropyTerm 2 2 + entropyTerm 2 0) = 1 ∧
      Real.exp (entropyTerm 2 1 + entropyTerm 2 1) = 2 := by
  constructor
  · norm_num [entropyTerm]
  · have h : entropyTerm 2 1 + entropyTerm 2 1 = Real.log 2 := by
      norm_num [entropyTerm]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    rw [h, Real.exp_log (by norm_num)]

/-- Exponentiating the expected entropy also differs from the true mean. -/
theorem two_tip_shannon_gap : (2 : ℝ) ^ ((2 : ℝ) / 3) < 5 / 3 := by
  have heq : (2 : ℝ) ^ ((2 : ℝ) / 3) = Real.exp ((2 / 3 : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  rw [heq]
  have hc : Real.exp ((2 / 3 : ℝ) * Real.log 2) ^ 3 = 4 := by
    rw [← Real.exp_mul_natCast]
    have hmul : ((2 / 3 : ℝ) * Real.log 2) * (3 : ℝ) = Real.log 2 * (2 : ℝ) := by ring
    change Real.exp (((2 / 3 : ℝ) * Real.log 2) * (3 : ℝ)) = 4
    rw [hmul]
    change Real.exp (Real.log (2 : ℝ) * ((2 : ℕ) : ℝ)) = 4
    rw [Real.exp_mul_natCast, Real.exp_log (by norm_num)]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [hc]
  norm_num

/-- The nonlinear reciprocal mean and variance from that distribution are 5/3 and 2/9,
whereas the reciprocal of the mean collision probability is 3/2. -/
theorem two_tip_gap :
    ((1 : ℝ) + 2 * 2) / 3 = 5 / 3 ∧
    ((1 : ℝ) + 2 * 2 ^ 2) / 3 - (5 / 3) ^ 2 = 2 / 9 ∧
    (1 : ℝ) / ((1 + 2 * (1 / 2)) / 3) = 3 / 2 ∧
    (3 / 2 : ℝ) < 5 / 3 := by norm_num

end HillRarefaction
