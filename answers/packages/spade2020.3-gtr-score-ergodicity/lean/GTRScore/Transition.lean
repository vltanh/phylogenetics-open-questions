import GTRScore.Defs

noncomputable section
open scoped BigOperators

namespace GTRScore

/-- The elementary exponential inequality used in the uniform score bound. -/
theorem damped_linear (x : ℝ) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
    (Real.exp_pos (-x)).le
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [he] at h
  nlinarith

/-- A row of a Markov generator acts on a [0,1]-valued vector with
absolute value at most its exit rate. The diagonal has already been
absorbed into the differences. -/
theorem generator_row_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |∑ k ∈ s, q k * (u k - u0)| ≤ kappa := by
  calc
    |∑ k ∈ s, q k * (u k - u0)|
        ≤ ∑ k ∈ s, |q k * (u k - u0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, q k := by
      apply Finset.sum_le_sum
      intro k hk
      have hd : |u k - u0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hu k hk).1, (hu k hk).2, hu0.1, hu0.2]
      rw [abs_mul, abs_of_nonneg (hq k hk)]
      simpa using mul_le_mul_of_nonneg_left hd (hq k hk)
    _ ≤ kappa := hkappa

/-- First half of Lemma 1: the reset representation has a uniform lower bound. -/
theorem reset_mass_lower (lambda pi t u0 : ℝ) (hu0 : 0 ≤ u0) :
    pi * (1 - Real.exp (-lambda * t)) ≤ resetMass lambda pi t u0 := by
  unfold resetMass
  have h := mul_nonneg (Real.exp_pos (-lambda * t)).le hu0
  linarith

/-- Second half of Lemma 1, with the generator diagonal represented by
differences as in Q exp(tR). No derivative term has been discarded. -/
theorem reset_slope_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda t u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |resetSlope s lambda t u0 q u| ≤ kappa * Real.exp (-lambda * t) := by
  unfold resetSlope
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lambda * t) * |∑ k ∈ s, q k * (u k - u0)|
        ≤ Real.exp (-lambda * t) * kappa :=
      mul_le_mul_of_nonneg_left
        (generator_row_bound s q u u0 kappa hq hu hu0 hkappa)
        (Real.exp_pos _).le
    _ = kappa * Real.exp (-lambda * t) := by ring

/-- The full quantitative certificate of Lemma 1. The statement remains
valid at t=0, so zero-rate mixture components need no division by zero. -/
theorem reset_log_time_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda pi t u0 kappa : ℝ)
    (hlambda : 0 < lambda) (hpi : 0 < pi) (ht : 0 ≤ t)
    (hk0 : 0 ≤ kappa)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |t * resetSlope s lambda t u0 q u| ≤
      (kappa / (lambda * pi)) * resetMass lambda pi t u0 := by
  have hs := reset_slope_bound s q u lambda t u0 kappa hq hu hu0 hkappa
  have he : (lambda * t) * Real.exp (-lambda * t) ≤
      1 - Real.exp (-lambda * t) := by
    simpa [neg_mul] using damped_linear (lambda * t)
  have hkl : 0 ≤ kappa / lambda := div_nonneg hk0 hlambda.le
  have hB : 0 ≤ kappa / (lambda * pi) := by positivity
  have hstep := mul_le_mul_of_nonneg_left he hkl
  have hlower := mul_le_mul_of_nonneg_left
    (reset_mass_lower lambda pi t u0 hu0.1) hB
  calc
    |t * resetSlope s lambda t u0 q u|
        = t * |resetSlope s lambda t u0 q u| := by
      rw [abs_mul, abs_of_nonneg ht]
    _ ≤ t * (kappa * Real.exp (-lambda * t)) :=
      mul_le_mul_of_nonneg_left hs ht
    _ = (kappa / lambda) *
        ((lambda * t) * Real.exp (-lambda * t)) := by
      field_simp [ne_of_gt hlambda]
    _ ≤ (kappa / lambda) * (1 - Real.exp (-lambda * t)) := hstep
    _ = (kappa / (lambda * pi)) *
        (pi * (1 - Real.exp (-lambda * t))) := by
      field_simp [ne_of_gt hlambda, ne_of_gt hpi]
    _ ≤ (kappa / (lambda * pi)) * resetMass lambda pi t u0 := hlower

/-- Multiplying time by any fixed nonnegative rate preserves a log-time
score certificate; the rate need not be bounded above. -/
theorem rate_scaled_bound (p dp B r t : ℝ)
    (h : |(r * t) * dp| ≤ B * p) :
    |t * (r * dp)| ≤ B * p := by
  convert h using 1
  congr 1
  ring

private lemma barrier_nonneg {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hinit : ∀ i, 0 ≤ f i 0)
    (hd : ∀ i t, t ∈ Set.Icc 0 T → ∃ v : ℝ, HasDerivAt (f i) v t ∧
      (f i t < 0 → (∀ j, f i t ≤ f j t) → 0 ≤ v)) (j : ι) : 0 ≤ f j T := by
  let g (i : ι) (t : ℝ) := Real.exp (-t) * f i t
  have hg : ∀ i t, t ∈ Set.Icc 0 T → ∃ v : ℝ, HasDerivAt (g i) (Real.exp (-t) * v - g i t) t ∧
      (f i t < 0 → (∀ k, f i t ≤ f k t) → 0 ≤ v) := by
    intro i t ht
    obtain ⟨v, hv, hm⟩ := hd i t ht
    refine ⟨v, ?_, hm⟩
    convert ((hasDerivAt_id' t).neg.exp.mul hv) using 1
    simp only [g, Pi.neg_apply]
    ring
  have hmin : ∀ i, ∃ t ∈ Set.Icc 0 T, IsMinOn (g i) (Set.Icc 0 T) t := by
    intro i
    apply isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
    intro t ht
    obtain ⟨_, h, _⟩ := hg i t ht
    exact h.continuousAt.continuousWithinAt
  choose τ hτ hleast using hmin
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => g i (τ i))
    ⟨j, Finset.mem_univ _⟩
  have low (k : ι) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : g i (τ i) ≤ g k t :=
    (hi k (Finset.mem_univ _)).trans (hleast k ht)
  by_contra! hj
  have hneg := (low j T (Set.right_mem_Icc.mpr hT)).trans_lt
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hj)
  have hp : 0 < τ i := by
    rcases (hτ i).1.eq_or_lt with h | h
    · rw [← h] at hneg
      exact False.elim (hneg.not_ge (mul_nonneg (Real.exp_pos _).le (hinit i)))
    · exact h
  obtain ⟨v, hv, hm⟩ := hg i (τ i) (hτ i)
  have hn := hm (neg_of_mul_neg_right hneg (Real.exp_pos _).le) (fun k => (mul_le_mul_iff_right₀ (Real.exp_pos (-(τ i)))).mp
    (low k (τ i) (hτ i)))
  have hder : Real.exp (-(τ i)) * v - g i (τ i) ≤ 0 := by
    apply le_of_tendsto hv.tendsto_slope_zero_left
    filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hp)] with x hx
    have hs : τ i + x ∈ Set.Icc 0 T :=
      ⟨by linarith [hx.1], by linarith [hx.2, (hτ i).2]⟩
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hx.2.le) (sub_nonneg.mpr (low i _ hs))
  exact (sub_pos.mpr (hneg.trans_le (mul_nonneg (Real.exp_pos _).le hn))).not_ge hder

/-- Minorization and the backward equation suffice for a column bound.
The off-diagonal coefficients may depend on time. -/
theorem column_log_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ → ℝ) (π : ι → ℝ) (p : ι → ℝ → ℝ)
    (lambda c κ T : ℝ) (i : ι)
    (hlambda : 0 < lambda) (hc : 0 < c) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hsum : ∑ k, π k = 1)
    (hq : ∀ j k, k ≠ j → ∀ t ∈ Set.Icc 0 T, lambda * π k ≤ q j k t)
    (hpos : ∀ k, k ≠ i → 0 ≤ q i k T)
    (hexit : ∑ k ∈ Finset.univ.erase i, q i k T ≤ κ)
    (hstart : ∀ j, p j 0 ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ t ∈ Set.Icc 0 T, ∑ k, π k * p k t = c)
    (hder : ∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (p j)
      (∑ k ∈ Finset.univ.erase j, q j k t * (p k t - p j t)) t) :
    |T * deriv (p i) T| ≤ (κ / (lambda * c)) * p i T := by
  let u (j : ι) (t : ℝ) := c + Real.exp (lambda * t) * (p j t - c)
  let v (j : ι) (t : ℝ) := ∑ k ∈ Finset.univ.erase j,
    (q j k t - lambda * π k) * (u k t - u j t)
  have du (j : ι) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt (u j) (v j t) t := by
    have he : (∑ k ∈ Finset.univ.erase j, π k * (p k t - p j t)) = c - p j t := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      simp only [sub_self, mul_zero, sub_zero, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum, hmean t ht, one_mul]
    have hx : v j t = Real.exp (lambda * t) * lambda * (p j t - c) +
        Real.exp (lambda * t) * (∑ k ∈ Finset.univ.erase j, q j k t * (p k t - p j t)) := by
      rw [show p j t - c = -(c - p j t) by ring, ← he, mul_neg, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      unfold u
      ring
    rw [hx]
    convert ((((hasDerivAt_id' t).const_mul lambda).exp.mul
      ((hder j t ht).sub_const c)).const_add c) using 1
    simp
  have hzero (j : ι) : u j 0 = p j 0 := by simp [u]
  have hu (j : ι) : 0 ≤ u j T ∧ u j T ≤ 1 := by
    constructor
    · apply barrier_nonneg u T hT (fun k => (hzero k).symm ▸ (hstart k).1)
      intro k t ht
      refine ⟨v k t, du k t ht, fun _ hm => Finset.sum_nonneg fun l hl => ?_⟩
      exact mul_nonneg (sub_nonneg.mpr (hq k l (Finset.mem_erase.mp hl).1 t ht))
        (sub_nonneg.mpr (hm l))
    · apply sub_nonneg.mp
      refine barrier_nonneg (fun k t => 1 - u k t) T hT (fun k => ?_) ?_ j
      · rw [hzero]
        exact sub_nonneg.mpr (hstart k).2
      intro k t ht
      refine ⟨-v k t, (du k t ht).const_sub 1, fun _ hm => neg_nonneg.mpr ?_⟩
      apply Finset.sum_nonpos
      intro l hl
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hq k l (Finset.mem_erase.mp hl).1 t ht))
        (sub_nonpos.mpr (by linarith [hm l]))
  have hin : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT
  have hr (k : ι) : resetMass lambda c T (u k T) = p k T := by
    unfold resetMass u
    rw [neg_mul, mul_add, ← mul_assoc _ (Real.exp _) _, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
    ring
  have hs : resetSlope (Finset.univ.erase i) lambda T (u i T) (fun k => q i k T) (fun k => u k T) =
      deriv (p i) T := by
    rw [(hder i T hin).deriv, resetSlope, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hh := hr k
    have hh' := hr i
    unfold resetMass at hh hh'
    linear_combination q i k T * hh - q i k T * hh'
  have bound := reset_log_time_bound (Finset.univ.erase i) (fun k => q i k T)
    (fun k => u k T) lambda c T (u i T) κ hlambda hc hT hκ
    (fun k hk => hpos k (Finset.mem_erase.mp hk).1) (fun k _ => hu k) (hu i) hexit
  rw [hs, hr] at bound
  exact bound

/-- A GTR column starts at a basis vector. Detailed balance makes its
weighted mean constant even for time-dependent exchangeabilities. -/
theorem gtr_log_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ → ℝ) (π : ι → ℝ) (p : ι → ℝ → ℝ)
    (lambda κ T : ℝ) (i a : ι)
    (hlambda : 0 < lambda) (hκ : 0 ≤ κ) (hT : 0 ≤ T)
    (hπ : ∀ j, 0 < π j) (hsum : ∑ k, π k = 1)
    (hq : ∀ j k, k ≠ j → ∀ t ∈ Set.Icc 0 T, lambda * π k ≤ q j k t)
    (hbal : ∀ j k, ∀ t ∈ Set.Icc 0 T, π j * q j k t = π k * q k j t)
    (hexit : ∑ k ∈ Finset.univ.erase i, q i k T ≤ κ)
    (hstart : ∀ j, p j 0 = if j = a then 1 else 0)
    (hder : ∀ j t, t ∈ Set.Icc 0 T → HasDerivAt (p j)
      (∑ k ∈ Finset.univ.erase j, q j k t * (p k t - p j t)) t) :
    |T * deriv (p i) T| ≤ (κ / (lambda * π a)) * p i T := by
  refine column_log_time_bound q π p lambda (π a) κ T i hlambda (hπ a) hκ hT hsum hq
    (fun k hk => (mul_pos hlambda (hπ k)).le.trans (hq i k hk T (Set.right_mem_Icc.mpr hT)))
    hexit (fun j => ?_) ?_ hder
  · rw [hstart]
    split <;> simp
  let f (t : ℝ) := ∑ j, π j * p j t
  have df (t : ℝ) (ht : t ∈ Set.Icc 0 T) : HasDerivAt f 0 t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hder j t ht).const_mul (π j))
    let z (j k : ι) := π j * (q j k t * (p k t - p j t))
    have hz : ∑ j, ∑ k, z j k = -(∑ j, ∑ k, z j k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold z
      rw [← mul_assoc, hbal k j t ht]
      ring
    have he : ∑ j, ∑ k, z j k = 0 := by linarith
    convert hh using 1
    rw [← he]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    simp [z, Finset.mul_sum]
  have hf : f 0 = π a := by simp [f, hstart]
  intro t ht
  change f t = π a
  rcases ht.1.eq_or_lt with h|h
  · exact h ▸ hf
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
    (fun y hy => (df y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => df y (sub (Set.Ioo_subset_Icc_self hy)))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right (sub_pos.mpr h).ne')).trans hf

private lemma barrier_compare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ) (P R : ι → ℝ → ℝ) (m : ι) (T : ℝ)
    (hT : 0 ≤ T) (hq : ∀ j k, k ≠ j → 0 ≤ q j k)
    (hi : ∀ i, P i 0 ≤ 7 * R i 0)
    (hP : ∀ i t, t ∈ Set.Icc 0 T → HasDerivAt (P i)
      (∑ k ∈ Finset.univ.erase i, q i k * (P k t - P i t)) t)
    (hR : ∀ i, ∃ r : ι → ℝ, (i ≠ m → r = q i) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (R i)
        (∑ k ∈ Finset.univ.erase i, r k * (R k t - R i t)) t)
    (hb : ∀ t ∈ Set.Icc 0 T, P m t ≤ 7 * R m t)
    (i : ι) : P i T ≤ 7 * R i T := by
  apply sub_nonneg.mp
  refine barrier_nonneg (fun j t => 7 * R j t - P j t) T hT
    (fun j => sub_nonneg.mpr (hi j)) ?_ i
  intro j t ht
  obtain ⟨r, hr, dr⟩ := hR j
  refine ⟨_, ((dr t ht).const_mul 7).sub (hP j t ht), ?_⟩
  intro hneg hmin
  have hj : j ≠ m := by
    rintro rfl
    linarith [hb t ht]
  rw [hr hj, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro k hk
  have h := mul_nonneg (hq j k (Finset.mem_erase.mp hk).1) (sub_nonneg.mpr (hmin k))
  linarith

/-- Comparison of reversible kernels under a speed change at a single state.
The changed weights are unnormalized. -/
theorem one_row_compare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ι → ℝ) (P R : ι → ι → ℝ → ℝ) (π : ι → ℝ) (m : ι) (T : ℝ)
    (hT : 0 ≤ T) (hq : ∀ j k, k ≠ j → 0 ≤ q j k) (hm : 1/4 ≤ π m)
    (hi : ∀ i j, P i j 0 ≤ 7 * R i j 0)
    (hP : ∀ i j t, t ∈ Set.Icc 0 T → HasDerivAt (P i j)
      (∑ k ∈ Finset.univ.erase i, q i k * (P k j t - P i j t)) t)
    (hR : ∀ i j, ∃ r : ι → ℝ, (i ≠ m → r = q i) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (R i j)
        (∑ k ∈ Finset.univ.erase i, r k * (R k j t - R i j t)) t)
    (hdiag : ∀ t ∈ Set.Icc 0 T, P m m t ≤ 1 ∧ 1/7 ≤ R m m t)
    (hbal : ∀ j, j ≠ m → ∀ t ∈ Set.Icc 0 T,
      π j * P j m t = π m * P m j t ∧
      π j * R j m t = (π m - 1/8) * R m j t ∧ 0 ≤ π j ∧ 0 ≤ R m j t)
    (i j : ι) : P i j T ≤ 7 * R i j T := by
  have hdiag' (t : ℝ) (ht : t ∈ Set.Icc 0 T) : P m m t ≤ 7 * R m m t := by
    linarith [(hdiag t ht).1, (hdiag t ht).2]
  refine barrier_compare q (fun k => P k j) (fun k => R k j) m T hT hq
    (fun k => hi k j) (fun k => hP k j) (fun k => hR k j) ?_ i
  intro t ht
  by_cases hj : j = m
  · exact hj.symm ▸ hdiag' t ht
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hh := barrier_compare q (fun k => P k m) (fun k => R k m) m t ht.1 hq
    (fun k => hi k m) (fun k s hs => hP k m s (sub hs))
    (fun k => by
      obtain ⟨r,hr,hd⟩ := hR k m
      exact ⟨r,hr,fun s hs => hd s (sub hs)⟩)
    (fun s hs => hdiag' s (sub hs)) j
  obtain ⟨ha,hb,hc,hd⟩ := hbal j hj t ht
  apply le_of_mul_le_mul_left _ (show 0 < π m by linarith)
  linarith [mul_le_mul_of_nonneg_left hh hc]

/-- Shortening a four-state transition. A four-step path contains
a return whose duration can absorb the entire reduction. -/
theorem shorten_four (P : Fin 4 → Fin 4 → ℝ → ℝ)
    (hp : ∀ i j t, 0 ≤ t → 0 ≤ P i j t)
    (hs : ∀ i j t u, 0 ≤ t → 0 ≤ u →
      P i j (t + u) = ∑ k, P i k t * P k j u)
    (hd : ∀ i s t, 0 ≤ s → s ≤ t → P i i t ≤ P i i s)
    (i j : Fin 4) (d s : ℝ) (hd0 : 0 ≤ d) (hl : 3 * d ≤ s) (hh : s ≤ 4 * d) :
    P i j (4 * d) ≤ 64 * P i j s := by
  let B (a b : Fin 4) (t x : ℝ) := 0 ≤ t ∧ 0 ≤ x ∧ x ≤ P a b t
  have join {a b c : Fin 4} {t u x y : ℝ} (h : B a b t x) (g : B b c u y) :
      B a c (t + u) (x * y) := by
    refine ⟨add_nonneg h.1 g.1, mul_nonneg h.2.1 g.2.1, ?_⟩
    rw [hs a c t u h.1 g.1]
    exact (mul_le_mul h.2.2 g.2.2 g.2.1 (hp a b t h.1)).trans
      (Finset.single_le_sum (f := fun k => P a k t * P k c u)
        (fun k _ => mul_nonneg (hp a k t h.1) (hp k c u g.1)) (Finset.mem_univ b))
  have cut {a b : Fin 4} {t x : ℝ} (h : B a b t x) (e : a = b) (hdt : d ≤ t) :
      B a b (t - (4 * d - s)) x := by
    subst b
    exact ⟨by linarith, h.2.1, h.2.2.trans (hd a _ t (by linarith) (by linarith))⟩
  have raw (a b : Fin 4) : B a b d (P a b d) := ⟨hd0, hp a b d hd0, le_rfl⟩
  have edge (a b c : Fin 4) :
      P i a d * P a b d * P b c d * P c j d ≤ P i j s := by
    have rep : ∀ i a b c j : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = j ∨ a = b ∨
        a = c ∨ a = j ∨ b = c ∨ b = j ∨ c = j := by decide
    have h₁ := raw i a
    have h₂ := raw a b
    have h₃ := raw b c
    have h₄ := raw c j
    rcases rep i a b c j with e|e|e|e|e|e|e|e|e|e
    · have hx := (join (join (join (cut h₁ e (by linarith)) h₂) h₃) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join (cut (join h₁ h₂) e (by linarith)) h₃) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (cut (join (join h₁ h₂) h₃) e (by linarith)) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (cut (join (join (join h₁ h₂) h₃) h₄) e (by linarith)).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join (join h₁ (cut h₂ e (by linarith))) h₃) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join h₁ (cut (join h₂ h₃) e (by linarith))) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join h₁ (cut (join (join h₂ h₃) h₄) e (by linarith))).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join (join h₁ h₂) (cut h₃ e (by linarith))) h₄).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join h₁ h₂) (cut (join h₃ h₄) e (by linarith))).2.2
      ring_nf at hx ⊢
      exact hx
    · have hx := (join (join (join h₁ h₂) h₃) (cut h₄ e (by linarith))).2.2
      ring_nf at hx ⊢
      exact hx
  calc
    P i j (4 * d) = ∑ c, ∑ b, ∑ a, P i a d * P a b d * P b c d * P c j d := by
      rw [show 4*d = d+d+d+d by ring, hs i j _ _ (by linarith) hd0]
      apply Finset.sum_congr rfl
      intro c _
      rw [hs i c _ _ (by linarith) hd0, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [hs i b _ _ hd0 hd0, Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ _c : Fin 4, ∑ _b : Fin 4, ∑ _a : Fin 4, P i j s :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun a _ => edge a b c
    _ = 64 * P i j s := by simp; ring

/-- A common parameter choice works for every assignment and factor.
Neither supremum has to be attained. -/
theorem profile_comparison {Θ X F : Type*} [Nonempty Θ] (A : Finset X) (S : Finset F)
    (p q : Θ → X → F → ℝ) (shift : Θ → Θ)
    (hp : ∀ b x f, x ∈ A → f ∈ S → 0 ≤ p b x f)
    (hfactor : ∀ b x f, x ∈ A → f ∈ S → p b x f ≤ 448 * q (shift b) x f)
    (hbound : BddAbove (Set.range (fun b => ∑ x ∈ A, ∏ f ∈ S, q b x f))) :
    (⨆ b, ∑ x ∈ A, ∏ f ∈ S, p b x f) ≤
      448 ^ S.card * (⨆ b, ∑ x ∈ A, ∏ f ∈ S, q b x f) := by
  apply ciSup_le
  intro b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup hbound (shift b)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have h := Finset.prod_le_prod₀ (s := S) (fun f hf => hp b x f hx hf)
    (fun f hf => hfactor b x f hx hf)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using h

open MeasureTheory Filter Topology



private lemma move_range (u : ℝ) : 0 ≤ moveFactor u ∧ moveFactor u ≤ 2 := by
  have hp := Real.exp_pos (-|u| / 2)
  have he := Real.exp_le_one_iff.mpr (show -|u| / 2 ≤ 0 by linarith [abs_nonneg u])
  unfold moveFactor
  constructor
  · linarith [min_le_left (1 : ℝ) (Real.exp u)]
  · linarith [le_min zero_le_one (Real.exp_pos u).le]

private lemma move_up {u : ℕ → ℝ} (h : Tendsto u atTop atTop) :
    Tendsto (fun n => moveFactor (u n)) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.atTop_mul_const (show (0 : ℝ) < 1/2 by norm_num)))
  apply ht.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with n hn
  simp [moveFactor, abs_of_nonneg hn, min_eq_left (Real.one_le_exp_iff.mpr hn), div_eq_mul_inv]

private lemma move_down {u : ℕ → ℝ} (h : Tendsto (fun n => -u n) atTop atTop) :
    Tendsto (fun n => moveFactor (u n)) atTop (𝓝 1) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.atTop_mul_const (show (0 : ℝ) < 1/2 by norm_num)))
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  have H := (ht.add_const (1 : ℝ)).sub hh
  rw [zero_add, sub_zero] at H
  apply H.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with n hn
  have hn' : u n ≤ 0 := by linarith
  simp [moveFactor, abs_of_nonpos hn', min_eq_right (Real.exp_le_one_iff.mpr hn'), div_eq_mul_inv]

private lemma drift_pair {u v r : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hr : Tendsto r atTop atTop) (hu : Tendsto (fun n => u n / r n) atTop (𝓝 a))
    (hv : Tendsto (fun n => v n / r n) atTop (𝓝 (-a))) :
    Tendsto (fun n => (moveFactor (u n) + moveFactor (v n)) / 2) atTop (𝓝 (1/2)) := by
  have ht : Tendsto u atTop atTop := by
    apply (hr.atTop_mul_pos ha hu).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hb : Tendsto (fun n => -v n) atTop atTop := by
    have hh := hv.neg
    rw [neg_neg] at hh
    apply (hr.atTop_mul_pos ha hh).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    simp only [mul_neg, mul_div_cancel₀ _ hn.ne']
  simpa using ((move_up ht).add (move_down hb)).div_const 2

/-- Paired Metropolis drift for log ratios along an escaping sequence. -/
theorem profile_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → ℝ) (u v : ℕ → Ω → ℝ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hdir : ∀ᵐ z ∂μ, ∃ a : ℝ, a ≠ 0 ∧
      Filter.Tendsto (fun n => u n z / r n) Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun n => v n z / r n) Filter.atTop (nhds (-a))) :
    Filter.Tendsto (fun n =>
      ∫ z, (moveFactor (u n z) + moveFactor (v n z)) / 2 ∂μ)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  let F (n : ℕ) (z : Ω) := (moveFactor (u n z) + moveFactor (v n z)) / 2
  have ht : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ _ : Ω, (1/2 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2)
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold F moveFactor
      have h1 := hu n
      have h2 := hv n
      fun_prop
    · exact integrable_const _
    · intro n
      filter_upwards with z
      unfold F
      obtain ⟨a,b⟩ := move_range (u n z)
      obtain ⟨c,d⟩ := move_range (v n z)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · filter_upwards [hdir] with z hz
      obtain ⟨a,ha,h1,h2⟩ := hz
      rcases lt_or_gt_of_ne ha with hn|hp
      · rw [show a = -(-a) by ring] at h1
        simpa [F, add_comm] using drift_pair (neg_pos.mpr hn) hr h2 h1
      · exact drift_pair hp hr h1 h2
  simpa [F] using ht

end GTRScore
