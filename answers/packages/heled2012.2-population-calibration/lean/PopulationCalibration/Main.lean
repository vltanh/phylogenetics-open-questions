import PopulationCalibration.Defs

namespace PopulationCalibration

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem avg_add (p f g : ι → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (p f g : ι → ℝ) :
    avg p (fun i => f i - g i) = avg p f - avg p g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_smul (p f : ι → ℝ) (c : ℝ) :
    avg p (fun i => c * f i) = c * avg p f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem avg_rmul (p f : ι → ℝ) (c : ℝ) :
    avg p (fun i => f i * c) = avg p f * c := by
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem pairAvg_add (p : ι → ℝ) (f g : ι → ι → ℝ) :
    pairAvg p (fun i j => f i j + g i j) = pairAvg p f + pairAvg p g := by
  simp [pairAvg, mul_add, Finset.sum_add_distrib]

theorem pairAvg_sub (p : ι → ℝ) (f g : ι → ι → ℝ) :
    pairAvg p (fun i j => f i j - g i j) = pairAvg p f - pairAvg p g := by
  simp [pairAvg, mul_sub, Finset.sum_sub_distrib]

theorem pairAvg_smul (p : ι → ℝ) (f : ι → ι → ℝ) (c : ℝ) :
    pairAvg p (fun i j => c * f i j) = c * pairAvg p f := by
  unfold pairAvg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem pairAvg_swap (p : ι → ℝ) (f : ι → ι → ℝ) :
    pairAvg p (fun i j => f j i) = pairAvg p f := by
  unfold pairAvg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem pairAvg_nonneg (p : ι → ℝ) (f : ι → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ pairAvg p f := by
  unfold pairAvg
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (hp i) (hp j)) (hf i j)

theorem pairAvg_pos (p : ι → ℝ) (f : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hf : ∀ i j, 0 ≤ f i j)
    (hw : ∃ i j, 0 < f i j) : 0 < pairAvg p f := by
  obtain ⟨i, j, hij⟩ := hw
  have hnn : ∀ a b, 0 ≤ p a * p b * f a b := by
    intro a b
    exact mul_nonneg (mul_nonneg (le_of_lt (hp a)) (le_of_lt (hp b))) (hf a b)
  have hterm : 0 < p i * p j * f i j := mul_pos (mul_pos (hp i) (hp j)) hij
  have hrow : 0 < ∑ b, p i * p b * f i b := by
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun b hb => hnn i b) (Finset.mem_univ j))
  unfold pairAvg
  exact lt_of_lt_of_le hrow
    (Finset.single_le_sum (fun a ha => Finset.sum_nonneg (fun b hb => hnn a b))
      (Finset.mem_univ i))

theorem pairAvg_separable (p f g : ι → ℝ) :
    pairAvg p (fun i j => f i * g j) = avg p f * avg p g := by
  unfold pairAvg avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weighted_covariance (p a b : ι → ℝ) (hp : ∑ i, p i = 1) :
    pairAvg p (fun i j => (a i - a j) * (b j - b i)) =
      2 * (avg p a * avg p b - avg p (fun i => a i * b i)) := by
  have hone : avg p (fun _ => 1) = 1 := by simpa [avg] using hp
  calc
    pairAvg p (fun i j => (a i - a j) * (b j - b i)) =
        pairAvg p (fun i j => a i * b j - (a i * b i) * 1 -
          1 * (a j * b j) + b i * a j) := by
      unfold pairAvg
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = pairAvg p (fun i j => a i * b j) -
          pairAvg p (fun i j => (a i * b i) * 1) -
          pairAvg p (fun i j => 1 * (a j * b j)) +
          pairAvg p (fun i j => b i * a j) := by
      simp [pairAvg, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = 2 * (avg p a * avg p b - avg p (fun i => a i * b i)) := by
      rw [pairAvg_separable, pairAvg_separable, pairAvg_separable,
        pairAvg_separable]
      simp only [hone]
      ring

theorem pair_gap_identity (s r a b : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : 0 < a) (hb : 0 < b) :
    (escapeKernel s r a - escapeKernel s r b) *
      (rootKernel s b - rootKernel s a) = pairGap s r a b := by
  have ha0 : 1 + s * a ≠ 0 := ne_of_gt (by positivity)
  have hb0 : 1 + s * b ≠ 0 := ne_of_gt (by positivity)
  have hra0 : 1 + (s + r) * a ≠ 0 := ne_of_gt (by positivity)
  have hrb0 : 1 + (s + r) * b ≠ 0 := ne_of_gt (by positivity)
  unfold escapeKernel rootKernel pairGap
  field_simp [ha0, hb0, hra0, hrb0]
  <;> ring

theorem response_identity (p n : ι → ℝ) (s : ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) :
    response p n s + s * firstResponse p n s = 1 := by
  calc
    response p n s + s * firstResponse p n s =
        avg p (fun i => rootKernel s (n i) + s * (n i * rootKernel s (n i))) := by
      rw [avg_add, avg_smul]
      rfl
    _ = ∑ i, p i := by
      unfold avg
      apply Finset.sum_congr rfl
      intro i hi
      have hni : 0 < n i := hn i
      have hd : 1 + s * n i ≠ 0 := ne_of_gt (by positivity)
      unfold rootKernel
      field_simp [hd]
      <;> ring
    _ = 1 := hp

theorem response_pos [Nonempty ι] (p n : ι → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) :
    0 < response p n s := by
  unfold response avg
  apply Finset.sum_pos
  · intro i hi
    have hni : 0 < n i := hn i
    unfold rootKernel
    exact mul_pos (hp i) (div_pos (by norm_num) (by positivity))
  · exact Finset.univ_nonempty

theorem effective_calibrates [Nonempty ι] (p n : ι → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i)
    (ht : ∑ i, p i = 1) (hs : 0 ≤ s) :
    rootKernel s (effective p n s) = response p n s := by
  have hR : response p n s ≠ 0 := ne_of_gt (response_pos p n s hp hn hs)
  have hsum := response_identity p n s ht hn hs
  have hd : 1 + s * effective p n s = 1 / response p n s := by
    unfold effective
    field_simp [hR]
    nlinarith
  unfold rootKernel
  rw [hd]
  simp

theorem within_gap (p n : ι → ℝ) (s r : ℝ) (ht : ∑ i, p i = 1)
    (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    within p n s r - response p n s =
      (1 / 2 : ℝ) * pairAvg p (fun i j => pairGap s r (n i) (n j)) := by
  have hc := weighted_covariance p
    (fun i => escapeKernel s r (n i)) (fun i => rootKernel s (n i)) ht
  have hpair : pairAvg p (fun i j =>
        (escapeKernel s r (n i) - escapeKernel s r (n j)) *
          (rootKernel s (n j) - rootKernel s (n i))) =
      pairAvg p (fun i j => pairGap s r (n i) (n j)) := by
    unfold pairAvg
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (fun x => p i * p j * x)
      (pair_gap_identity s r (n i) (n j) hs hr (hn i) (hn j))
  have hw : within p n s r = response p n s -
      avg p (fun i => escapeKernel s r (n i) * rootKernel s (n i)) +
      avg p (fun i => escapeKernel s r (n i)) * response p n s := by
    calc
      within p n s r = avg p (fun i =>
          (rootKernel s (n i) - escapeKernel s r (n i) * rootKernel s (n i)) +
            escapeKernel s r (n i) * response p n s) := by
        unfold within
        apply congrArg (avg p)
        funext i
        ring
      _ = _ := by rw [avg_add, avg_sub, avg_rmul]; rfl
  rw [hpair] at hc
  change pairAvg p (fun i j => pairGap s r (n i) (n j)) =
    2 * (avg p (fun i => escapeKernel s r (n i)) * response p n s -
      avg p (fun i => escapeKernel s r (n i) * rootKernel s (n i))) at hc
  rw [hw]
  linarith

theorem pair_gap_nonneg (s r a b : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : 0 < a) (hb : 0 < b) : 0 ≤ pairGap s r a b := by
  unfold pairGap
  positivity

theorem pair_gap_pos (s r a b : ℝ) (hs : 0 < s) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 0 < pairGap s r a b := by
  have hsquare : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  unfold pairGap
  positivity

theorem within_ge_response (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hr : 0 ≤ r) : response p n s ≤ within p n s r := by
  have hg := within_gap p n s r ht hn hs hr
  have hnng : 0 ≤ pairAvg p (fun i j => pairGap s r (n i) (n j)) := by
    unfold pairAvg
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hp i) (hp j))
      (pair_gap_nonneg s r (n i) (n j) hs hr (hn i) (hn j))
  linarith

theorem within_gt_response (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) (hvar : ∃ i j, n i ≠ n j) :
    response p n s < within p n s r := by
  obtain ⟨i, j, hij⟩ := hvar
  have hnng : ∀ a b, 0 ≤ p a * p b * pairGap s r (n a) (n b) := by
    intro a b
    exact mul_nonneg (mul_nonneg (le_of_lt (hp a)) (le_of_lt (hp b)))
      (pair_gap_nonneg s r (n a) (n b) (le_of_lt hs) (le_of_lt hr) (hn a) (hn b))
  have hterm : 0 < p i * p j * pairGap s r (n i) (n j) :=
    mul_pos (mul_pos (hp i) (hp j)) (pair_gap_pos s r (n i) (n j) hs hr (hn i) (hn j) hij)
  have hrow : 0 < ∑ b, p i * p b * pairGap s r (n i) (n b) := by
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun b hb => hnng i b) (Finset.mem_univ j))
  have hsum : 0 < pairAvg p (fun a b => pairGap s r (n a) (n b)) := by
    unfold pairAvg
    exact lt_of_lt_of_le hrow
      (Finset.single_le_sum (fun a ha => Finset.sum_nonneg (fun b hb => hnng a b))
        (Finset.mem_univ i))
  have hg := within_gap p n s r ht hn (le_of_lt hs) (le_of_lt hr)
  linarith

theorem within_eq_iff_constant (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) :
    within p n s r = response p n s ↔ ∀ i j, n i = n j := by
  constructor
  · intro heq i j
    by_contra hij
    have hstrict := within_gt_response p n s r hp hn ht hs hr ⟨i, j, hij⟩
    linarith
  · intro hconst
    have hz : pairAvg p (fun i j => pairGap s r (n i) (n j)) = 0 := by
      unfold pairAvg
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      simp [pairGap, hconst i j]
    have hg := within_gap p n s r ht hn (le_of_lt hs) (le_of_lt hr)
    rw [hz] at hg
    linarith

theorem no_common_calibration (p n : ι → ℝ) (s r z : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) (hvar : ∃ i j, n i ≠ n j) :
    ¬ (within p n s r = rootKernel s z ∧
       between p n s r = r / (r + s) * rootKernel s z) := by
  rintro ⟨hw, hb⟩
  have hf : r / (r + s) ≠ 0 := ne_of_gt (div_pos hr (by linarith))
  have heq : response p n s = rootKernel s z := by
    change r / (r + s) * response p n s = r / (r + s) * rootKernel s z at hb
    exact mul_left_cancel₀ hf hb
  have hstrict := within_gt_response p n s r hp hn ht hs hr hvar
  linarith

theorem within_fast (p n : ι → ℝ) (s r : ℝ)
    (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hr : 0 < r) :
    within p n s r = response p n (s + r) +
      r / (s + r) * (1 - response p n (s + r)) * response p n s := by
  have hpoint : ∀ i,
      (1 - escapeKernel s r (n i)) * rootKernel s (n i) +
        escapeKernel s r (n i) * response p n s =
      rootKernel (s + r) (n i) +
        r / (s + r) * (1 - rootKernel (s + r) (n i)) * response p n s := by
    intro i
    have hni : 0 < n i := hn i
    have hd0 : 1 + s * n i ≠ 0 := ne_of_gt (by positivity)
    have hd1 : 1 + (s + r) * n i ≠ 0 := ne_of_gt (by positivity)
    have hsr : s + r ≠ 0 := ne_of_gt (by linarith)
    unfold escapeKernel rootKernel
    field_simp [hd0, hd1, hsr]
    <;> ring
  have hone : avg p (fun _ => 1) = 1 := by simpa [avg] using ht
  unfold within
  simp_rw [hpoint]
  rw [avg_add, avg_rmul, avg_smul, avg_sub, hone]
  rfl

theorem cross_delta_identity (s t a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 < a) (hb : 0 < b) :
    crossDelta s t a b + crossDelta s t b a = (t - s) * crossGap s t a b := by
  have ha0 : 1 + s * a ≠ 0 := ne_of_gt (by positivity)
  have hb0 : 1 + s * b ≠ 0 := ne_of_gt (by positivity)
  have hta0 : 1 + t * a ≠ 0 := ne_of_gt (by positivity)
  have htb0 : 1 + t * b ≠ 0 := ne_of_gt (by positivity)
  unfold crossDelta crossGap rootKernel
  field_simp [ha0, hb0, hta0, htb0]
  <;> ring

theorem effective_difference [Nonempty ι] (p n : ι → ℝ) (s t : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    effective p n s - effective p n t =
      (t - s) * pairAvg p (fun i j => crossGap s t (n i) (n j)) /
        (2 * response p n s * response p n t) := by
  have hRs := response_pos p n s hp hn hs
  have hRt := response_pos p n t hp hn ht
  have hd : pairAvg p (fun i j => crossDelta s t (n i) (n j)) =
      firstResponse p n s * response p n t - firstResponse p n t * response p n s := by
    unfold crossDelta
    rw [pairAvg_sub, pairAvg_separable, pairAvg_separable]
    rfl
  have hsum : 2 * (firstResponse p n s * response p n t -
      firstResponse p n t * response p n s) =
      (t - s) * pairAvg p (fun i j => crossGap s t (n i) (n j)) := by
    have hswap : pairAvg p (fun i j => crossDelta s t (n j) (n i)) =
        pairAvg p (fun i j => crossDelta s t (n i) (n j)) := pairAvg_swap p _
    calc
      2 * (firstResponse p n s * response p n t -
          firstResponse p n t * response p n s) =
          pairAvg p (fun i j => crossDelta s t (n i) (n j)) +
            pairAvg p (fun i j => crossDelta s t (n j) (n i)) := by
        rw [hswap, hd]
        ring
      _ = pairAvg p (fun i j => crossDelta s t (n i) (n j) +
          crossDelta s t (n j) (n i)) := (pairAvg_add p _ _).symm
      _ = pairAvg p (fun i j => (t - s) * crossGap s t (n i) (n j)) := by
        apply congrArg (pairAvg p)
        funext i j
        exact cross_delta_identity s t (n i) (n j) hs ht (hn i) (hn j)
      _ = _ := pairAvg_smul p _ (t - s)
  unfold effective
  field_simp [ne_of_gt hRs, ne_of_gt hRt]
  nlinarith [hsum]

theorem effective_strict_decrease [Nonempty ι] (p n : ι → ℝ) (s t : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i)
    (hs : 0 ≤ s) (hst : s < t) (hvar : ∃ i j, n i ≠ n j) :
    effective p n t < effective p n s := by
  have ht : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hgapnn : ∀ i j, 0 ≤ crossGap s t (n i) (n j) := by
    intro i j
    have hni : 0 < n i := hn i
    have hnj : 0 < n j := hn j
    unfold crossGap
    positivity
  have hgapw : ∃ i j, 0 < crossGap s t (n i) (n j) := by
    obtain ⟨i, j, hij⟩ := hvar
    refine ⟨i, j, ?_⟩
    have hni : 0 < n i := hn i
    have hnj : 0 < n j := hn j
    have hsq : 0 < (n i - n j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hij)
    unfold crossGap
    positivity
  have hgpos := pairAvg_pos p _ hp hgapnn hgapw
  have hRpos := response_pos p n s hp hn hs
  have hTpos := response_pos p n t hp hn ht
  have hid := effective_difference p n s t hp hn hs ht
  have hts : 0 < t - s := sub_pos.mpr hst
  have hpos : 0 < (t - s) * pairAvg p (fun i j => crossGap s t (n i) (n j)) /
      (2 * response p n s * response p n t) := by positivity
  linarith

theorem effective_zero (p n : ι → ℝ) (ht : ∑ i, p i = 1) :
    effective p n 0 = avg p n := by
  simp [effective, firstResponse, response, rootKernel, avg, ht]

theorem two_point_calibration (s a b : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) :
    rootKernel s (twoPointMean s a b) =
      (rootKernel s a + rootKernel s b) / 2 := by
  have ha0 : 1 + s * a ≠ 0 := ne_of_gt (by positivity)
  have hb0 : 1 + s * b ≠ 0 := ne_of_gt (by positivity)
  have hd : 2 + s * (a + b) ≠ 0 := ne_of_gt (by positivity)
  have hz : 1 + s * twoPointMean s a b ≠ 0 := by
    apply ne_of_gt
    unfold twoPointMean
    positivity
  unfold rootKernel twoPointMean at *
  field_simp [ha0, hb0, hd, hz]
  <;> ring

theorem two_point_effective (s a b : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) :
    ((a * rootKernel s a + b * rootKernel s b) / 2) /
      ((rootKernel s a + rootKernel s b) / 2) = twoPointMean s a b := by
  have ha0 : 1 + s * a ≠ 0 := ne_of_gt (by positivity)
  have hb0 : 1 + s * b ≠ 0 := ne_of_gt (by positivity)
  have hd : 2 + s * (a + b) ≠ 0 := ne_of_gt (by positivity)
  have hr : 1 / (1 + s * a) + 1 / (1 + s * b) ≠ 0 :=
    ne_of_gt (by positivity)
  unfold rootKernel twoPointMean
  field_simp [ha0, hb0, hd, hr]
  <;> ring

theorem two_point_geometric_identity (s a b g : ℝ)
    (hden : 2 + s * (a + b) ≠ 0) (hg : g ^ 2 = a * b) :
    twoPointMean s a b - g =
      (a + b - 2 * g) * (1 - s * g) / (2 + s * (a + b)) := by
  unfold twoPointMean
  apply sub_eq_iff_eq_add.mpr
  apply (div_eq_iff hden).mpr
  rw [add_mul, div_mul_cancel₀ _ hden]
  nlinarith [congrArg (fun z : ℝ => s * z) hg]

theorem two_point_geometric_iff (s a b g : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) (hgpos : 0 < g) (hg : g ^ 2 = a * b)
    (hab : a ≠ b) : twoPointMean s a b = g ↔ s * g = 1 := by
  have hdpos : 0 < 2 + s * (a + b) := by positivity
  have ham : 0 < a + b - 2 * g := by
    have hdiff : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    by_contra hbad
    have hle : a + b - 2 * g ≤ 0 := le_of_not_gt hbad
    have hfactor : 0 ≤ a + b + 2 * g := by positivity
    have hprod := mul_nonpos_of_nonpos_of_nonneg hle hfactor
    nlinarith [hg]
  have hid := two_point_geometric_identity s a b g (ne_of_gt hdpos) hg
  constructor
  · intro heq
    rw [heq, sub_self] at hid
    have hmul : (a + b - 2 * g) * (1 - s * g) = 0 := by
      exact ((div_eq_zero_iff).mp hid.symm).resolve_right (ne_of_gt hdpos)
    have hz : 1 - s * g = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ham)
    linarith
  · intro hsg
    rw [hsg] at hid
    simp only [sub_self, mul_zero, zero_div] at hid
    linarith

theorem fixed_rate_families (x : ℝ) (hx : 1 ≤ x) :
    twoPointMean 1 (1 / x ^ 2) 1 = lowFamily x ∧
    twoPointMean 1 1 (x ^ 2) = highFamily x ∧
    (1 / 3 : ℝ) ≤ lowFamily x ∧ highFamily x ≤ 3 := by
  have hxpos : 0 < x := by linarith
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have hds : 0 < 3 * x ^ 2 + 1 := by positivity
  have hdt : 0 < 3 + x ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold twoPointMean lowFamily
    field_simp [hx0, ne_of_gt hds]
    <;> ring
  · unfold twoPointMean highFamily
    congr 1 <;> ring
  · unfold lowFamily
    apply (le_div_iff₀ hds).2
    nlinarith
  · unfold highFamily
    apply (div_le_iff₀ hdt).2
    nlinarith

theorem geometric_ratios_unbounded (x : ℝ) (hx : 1 ≤ x) :
    x / 3 ≤ lowFamily x / (1 / x) ∧
    x / 3 ≤ x / highFamily x := by
  have hxpos : 0 < x := by linarith
  have hb := fixed_rate_families x hx
  have hl : (1 / 3 : ℝ) ≤ lowFamily x := hb.2.2.1
  have hh : highFamily x ≤ 3 := hb.2.2.2
  have hhpos : 0 < highFamily x := by unfold highFamily; positivity
  constructor
  · rw [div_div_eq_mul_div, div_one]
    nlinarith
  · apply (le_div_iff₀ hhpos).2
    nlinarith

theorem geometric_family_means (x : ℝ) (hx : 1 ≤ x) :
    0 < 1 / x ∧ (1 / x) ^ 2 = (1 / x ^ 2) * 1 ∧
    0 < x ∧ x ^ 2 = 1 * x ^ 2 := by
  have hxpos : 0 < x := by linarith
  refine ⟨div_pos (by norm_num) hxpos, ?_, hxpos, ?_⟩
  · simp [div_pow]
  · ring

theorem no_uniform_geometric_factor (B : ℝ) :
    ∃ x : ℝ, 1 ≤ x ∧ B < lowFamily x / (1 / x) ∧ B < x / highFamily x := by
  let x : ℝ := 3 * (|B| + 1)
  have hx : 1 ≤ x := by
    dsimp [x]
    have h := abs_nonneg B
    linarith
  have hb := geometric_ratios_unbounded x hx
  have hbig : B < x / 3 := by
    dsimp [x]
    have h := le_abs_self B
    linarith
  exact ⟨x, hx, lt_of_lt_of_le hbig hb.1, lt_of_lt_of_le hbig hb.2⟩

end PopulationCalibration
