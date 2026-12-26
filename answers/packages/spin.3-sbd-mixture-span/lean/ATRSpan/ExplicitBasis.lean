import Mathlib

/-!
An explicit weighted Householder basis.  Choosing a most probable state as the
anchor makes every third centered moment nonzero when there are at least three
positive states.  No generic-position or harmonic-analysis assumption is used.
-/

noncomputable section
open scoped BigOperators

namespace ATRSpan

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def weightedSum (w : κ → ℝ) (f : κ → ℝ) : ℝ := ∑ r, w r ^ 2 * f r

def pole (w : κ → ℝ) (a r : κ) : ℝ :=
  if r = a then 1 / w a else 1 / (1 + w a)

def spike (w : κ → ℝ) (j r : κ) : ℝ := if r = j then 1 / w j else 0

def rawVector (w : κ → ℝ) (a j r : κ) : ℝ :=
  spike w j r - w j * pole w a r

def explicitBasis (π : κ → ℝ) (a : κ) (j : {j : κ // j ≠ a}) (r : κ) : ℝ :=
  rawVector (fun b => Real.sqrt (π b)) a j r

theorem weightedSum_add (w f g : κ → ℝ) :
    weightedSum w (fun r => f r + g r) = weightedSum w f + weightedSum w g := by
  simp [weightedSum, mul_add, Finset.sum_add_distrib]

theorem weightedSum_sub (w f g : κ → ℝ) :
    weightedSum w (fun r => f r - g r) = weightedSum w f - weightedSum w g := by
  simp [weightedSum, mul_sub, Finset.sum_sub_distrib]

theorem weightedSum_const_mul (w f : κ → ℝ) (c : ℝ) :
    weightedSum w (fun r => c * f r) = c * weightedSum w f := by
  simp only [weightedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem weightedSum_spike_mul (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (j : κ) (f : κ → ℝ) :
    weightedSum w (fun r => spike w j r * f r) = w j * f j := by
  have hj : w j ≠ 0 := ne_of_gt (hw j)
  simp [weightedSum, spike, mul_ite, ite_mul]
  field_simp [hj]
  <;> ring

theorem weightedSum_spike (w : κ → ℝ) (hw : ∀ r, 0 < w r) (j : κ) :
    weightedSum w (spike w j) = w j := by
  simpa using weightedSum_spike_mul w hw j (fun _ => 1)

theorem weights_off_anchor (w : κ → ℝ) (hs : ∑ r, w r ^ 2 = 1) (a : κ) :
    (∑ r ∈ (Finset.univ : Finset κ).erase a, w r ^ 2) = 1 - w a ^ 2 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset κ)
    (fun r => w r ^ 2) (Finset.mem_univ a)
  rw [hs] at h
  linarith

theorem pole_moment (w : κ → ℝ) (hs : ∑ r, w r ^ 2 = 1) (a : κ) (m : ℕ) :
    weightedSum w (fun r => pole w a r ^ m) =
      w a ^ 2 * (1 / w a) ^ m + (1 - w a ^ 2) * (1 / (1 + w a)) ^ m := by
  rw [weightedSum, ← Finset.add_sum_erase (Finset.univ : Finset κ)
    (fun r => w r ^ 2 * pole w a r ^ m) (Finset.mem_univ a)]
  simp only [pole, ↓reduceIte]
  congr 1
  calc
    _ = ∑ r ∈ (Finset.univ : Finset κ).erase a,
        w r ^ 2 * (1 / (1 + w a)) ^ m := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [Finset.ne_of_mem_erase hr]
    _ = _ := by rw [← Finset.sum_mul, weights_off_anchor w hs a]

theorem pole_first (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a : κ) : weightedSum w (pole w a) = 1 := by
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  have h := pole_moment w hs a 1
  simp only [pow_one] at h
  rw [h]
  field_simp [ha, hb]
  <;> ring

theorem pole_second (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a : κ) :
    weightedSum w (fun r => pole w a r ^ 2) = 2 / (1 + w a) := by
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  rw [pole_moment w hs]
  field_simp [ha, hb]
  <;> ring

theorem pole_third (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a : κ) :
    weightedSum w (fun r => pole w a r ^ 3) =
      1 / w a + (1 - w a) / (1 + w a) ^ 2 := by
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  rw [pole_moment w hs]
  field_simp [ha, hb]
  <;> ring

theorem rawVector_mean (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a j : κ) : weightedSum w (rawVector w a j) = 0 := by
  unfold rawVector
  rw [weightedSum_sub, weightedSum_const_mul, weightedSum_spike w hw,
    pole_first w hw hs]
  ring

theorem weightedSum_spike_pole (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (a j : κ) (hj : j ≠ a) (m : ℕ) :
    weightedSum w (fun r => spike w j r * pole w a r ^ m) =
      w j / (1 + w a) ^ m := by
  rw [weightedSum_spike_mul w hw]
  simp [pole, hj, div_pow, div_eq_mul_inv]

theorem weightedSum_two_spikes (w : κ → ℝ) (hw : ∀ r, 0 < w r) (i j : κ) :
    weightedSum w (fun r => spike w i r * spike w j r) = if i = j then 1 else 0 := by
  rw [weightedSum_spike_mul w hw]
  by_cases hij : i = j
  · subst j
    simp [spike, ne_of_gt (hw i)]
  · simp [spike, hij]

theorem rawVector_orthogonal (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a i j : κ) (hi : i ≠ a) (hj : j ≠ a) :
    weightedSum w (fun r => rawVector w a i r * rawVector w a j r) =
      if i = j then 1 else 0 := by
  have hexp : (fun r => rawVector w a i r * rawVector w a j r) =
      (fun r => spike w i r * spike w j r - w j * (spike w i r * pole w a r)
        - w i * (spike w j r * pole w a r)
        + (w i * w j) * pole w a r ^ 2) := by
    funext r
    simp only [rawVector]
    ring
  rw [hexp]
  simp only [weightedSum_add, weightedSum_sub, weightedSum_const_mul]
  rw [weightedSum_two_spikes w hw,
    show weightedSum w (fun r => spike w i r * pole w a r) = w i / (1 + w a) by
      simpa using weightedSum_spike_pole w hw a i hi 1,
    show weightedSum w (fun r => spike w j r * pole w a r) = w j / (1 + w a) by
      simpa using weightedSum_spike_pole w hw a j hj 1,
    pole_second w hw hs]
  ring

theorem weightedSum_three_spikes (w : κ → ℝ) (hw : ∀ r, 0 < w r) (i j k : κ) :
    weightedSum w (fun r => spike w i r * spike w j r * spike w k r) =
      if i = j ∧ i = k then 1 / w i else 0 := by
  have h := weightedSum_spike_mul w hw i (fun r => spike w j r * spike w k r)
  simp only [mul_assoc] at h ⊢
  rw [h]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst j
    subst k
    simp [spike, ne_of_gt (hw i)]
  · subst j; simp [spike, hik]
  · subst k; simp [spike, hij]
  · simp [spike, hij, hik]

theorem weightedSum_two_spikes_pole (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (a i j : κ) (hi : i ≠ a) :
    weightedSum w (fun r => spike w i r * spike w j r * pole w a r) =
      if i = j then 1 / (1 + w a) else 0 := by
  have h := weightedSum_spike_mul w hw i (fun r => spike w j r * pole w a r)
  simp only [mul_assoc] at h ⊢
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [spike, pole, hi, ne_of_gt (hw i)]
  · simp [spike, hij]

theorem rawVector_third (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a i j k : κ)
    (hi : i ≠ a) (hj : j ≠ a) (hk : k ≠ a) :
    weightedSum w (fun r => rawVector w a i r * rawVector w a j r * rawVector w a k r) =
      (if i = j ∧ i = k then 1 / w i else 0)
      - ((if i = j then w k else 0) + (if i = k then w j else 0)
          + (if j = k then w i else 0)) / (1 + w a)
      - w i * w j * w k / (w a * (1 + w a) ^ 2) := by
  have hexp :
      (fun r => rawVector w a i r * rawVector w a j r * rawVector w a k r) =
      (fun r => spike w i r * spike w j r * spike w k r
        - w k * (spike w i r * spike w j r * pole w a r)
        - w j * (spike w i r * spike w k r * pole w a r)
        - w i * (spike w j r * spike w k r * pole w a r)
        + (w j * w k) * (spike w i r * pole w a r ^ 2)
        + (w i * w k) * (spike w j r * pole w a r ^ 2)
        + (w i * w j) * (spike w k r * pole w a r ^ 2)
        - (w i * w j * w k) * pole w a r ^ 3) := by
    funext r
    simp only [rawVector]
    ring
  rw [hexp]
  simp only [weightedSum_add, weightedSum_sub, weightedSum_const_mul]
  rw [weightedSum_three_spikes w hw, weightedSum_two_spikes_pole w hw a i j hi,
    weightedSum_two_spikes_pole w hw a i k hi, weightedSum_two_spikes_pole w hw a j k hj,
    weightedSum_spike_pole w hw a i hi 2, weightedSum_spike_pole w hw a j hj 2,
    weightedSum_spike_pole w hw a k hk 2, pole_third w hw hs]
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  split_ifs <;> field_simp [ha, hb, ne_of_gt (hw i), ne_of_gt (hw j), ne_of_gt (hw k)] <;> ring

theorem two_weights_lt_one (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (hc : 3 ≤ Fintype.card κ) (a j : κ) (hj : j ≠ a) :
    w a ^ 2 + w j ^ 2 < 1 := by
  have hex : ∃ b : κ, b ≠ a ∧ b ≠ j := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset κ) ⊆ {a, j} := by
      intro b _
      by_cases hb : b = a
      · simp [hb]
      · simp [h b hb]
    have hcard := Finset.card_le_card hsub
    simp [Ne.symm hj] at hcard
    omega
  obtain ⟨b, hba, hbj⟩ := hex
  have hp : 0 < w b ^ 2 := sq_pos_of_pos (hw b)
  have hbound : w a ^ 2 + w j ^ 2 + w b ^ 2 ≤ 1 := by
    calc
      _ = ∑ r, ((if r = a then w a ^ 2 else 0) +
        (if r = j then w j ^ 2 else 0) + (if r = b then w b ^ 2 else 0)) := by
          simp [Finset.sum_add_distrib]
      _ ≤ ∑ r, w r ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hra : r = a
        · subst r
          simp [Ne.symm hj, Ne.symm hba]
        by_cases hrj : r = j
        · subst r
          simp [hj, Ne.symm hbj]
        by_cases hrb : r = b
        · subst r
          simp [hba, hbj]
        · simp [hra, hrj, hrb, sq_nonneg]
      _ = _ := hs
  linarith

theorem diagonal_numerator_positive (s x : ℝ) (hs : 0 < s) (hx : 0 < x)
    (hmax : x ≤ s ^ 2) (hroom : s ^ 2 + x < 1) :
    0 < s * (1 + s) ^ 2 - 3 * s * (1 + s) * x - x ^ 2 := by
  have hfirst : 0 ≤ (1 + s) ^ 2 * (s ^ 2 - x) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hmax)
  have hsecond : 0 < (s * (1 + s) + x) * (1 - s ^ 2 - x) := by
    apply mul_pos
    · positivity
    · linarith
  have hfactor : s * (1 + s) ^ 2 - 3 * s * (1 + s) * x - x ^ 2 =
      (1 + s) ^ 2 * (s ^ 2 - x) + (s * (1 + s) + x) * (1 - s ^ 2 - x) := by ring
  rw [hfactor]
  exact add_pos_of_nonneg_of_pos hfirst hsecond

theorem rawVector_diagonal_third_positive (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (hc : 3 ≤ Fintype.card κ) (a j : κ)
    (hmax : ∀ r, w r ^ 2 ≤ w a ^ 2) (hj : j ≠ a) :
    0 < weightedSum w (fun r => rawVector w a j r * rawVector w a j r * rawVector w a j r) := by
  rw [rawVector_third w hw hs a j j j hj hj hj]
  simp only [and_self, ↓reduceIte]
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hj0 : w j ≠ 0 := ne_of_gt (hw j)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  have hn := diagonal_numerator_positive (w a) (w j ^ 2) (hw a)
    (sq_pos_of_pos (hw j)) (hmax j) (two_weights_lt_one w hw hs hc a j hj)
  have he : 1 / w j - (w j + w j + w j) / (1 + w a)
      - w j * w j * w j / (w a * (1 + w a) ^ 2) =
      (w a * (1 + w a) ^ 2 - 3 * w a * (1 + w a) * (w j ^ 2) - (w j ^ 2) ^ 2) /
        (w j * w a * (1 + w a) ^ 2) := by
    field_simp [ha, hj0, hb]
    <;> ring
  rw [he]
  have hja := hw j
  have haa := hw a
  exact div_pos hn (by positivity)

theorem rawVector_third_ne_zero (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (hc : 3 ≤ Fintype.card κ) (a : κ)
    (hmax : ∀ r, w r ^ 2 ≤ w a ^ 2) (i j k : κ)
    (hi : i ≠ a) (hj : j ≠ a) (hk : k ≠ a) :
    weightedSum w (fun r => rawVector w a i r * rawVector w a j r * rawVector w a k r) ≠ 0 := by
  have hia := hw i
  have hja := hw j
  have hka := hw k
  have haa := hw a
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      exact ne_of_gt (rawVector_diagonal_third_positive w hw hs hc a i hmax hi)
    · rw [rawVector_third w hw hs a i i k hi hi hk]
      simp only [↓reduceIte, hik, and_false, if_false, add_zero, zero_sub]
      have hp : 0 < w k / (1 + w a) := by positivity
      have hq : 0 < w i * w i * w k / (w a * (1 + w a) ^ 2) := by positivity
      exact ne_of_lt (by linarith)
  · rw [rawVector_third w hw hs a i j k hi hj hk]
    simp only [if_neg hij, if_neg (show ¬(i = j ∧ i = k) from fun h => hij h.1)]
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp only [hik, hjk, ↓reduceIte, zero_add, add_zero, zero_div, zero_sub]
    · exact (hij (hik.trans hjk.symm)).elim
    · have hp : 0 < w j / (1 + w a) := by positivity
      have hq : 0 < w i * w j * w k / (w a * (1 + w a) ^ 2) := by positivity
      simp only [hik] at hq
      exact ne_of_lt (by linarith)
    · have hp : 0 < w i / (1 + w a) := by positivity
      have hq : 0 < w i * w j * w k / (w a * (1 + w a) ^ 2) := by positivity
      simp only [hjk] at hq
      exact ne_of_lt (by linarith)
    · have hq : 0 < w i * w j * w k / (w a * (1 + w a) ^ 2) := by positivity
      exact ne_of_lt (by linarith only [hq])

theorem sum_weight_spike (w : κ → ℝ) (hw : ∀ r, 0 < w r) (r : κ) :
    (∑ j, w j * spike w j r) = 1 := by
  simp [spike, eq_comm, mul_ite, ne_of_gt (hw r)]

theorem sum_two_spikes (w : κ → ℝ) (r s : κ) :
    (∑ j, spike w j r * spike w j s) = if r = s then 1 / w r ^ 2 else 0 := by
  rw [Finset.sum_eq_single r]
  · by_cases hrs : r = s
    · subst s
      simp only [spike, ↓reduceIte]
      ring
    · simp [spike, Ne.symm hrs, hrs]
  · intro j _ hj
    simp [spike, Ne.symm hj]
  · simp

theorem sum_rawVectors (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a r s : κ) :
    (∑ j, rawVector w a j r * rawVector w a j s) =
      (if r = s then 1 / w r ^ 2 else 0) - pole w a r - pole w a s
        + pole w a r * pole w a s := by
  calc
    _ = ∑ j, (spike w j r * spike w j s
        - pole w a s * (w j * spike w j r)
        - pole w a r * (w j * spike w j s)
        + (pole w a r * pole w a s) * w j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [rawVector]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_two_spikes, sum_weight_spike w hw, sum_weight_spike w hw, hs]
      ring

theorem rawVector_complete (w : κ → ℝ) (hw : ∀ r, 0 < w r)
    (hs : ∑ r, w r ^ 2 = 1) (a r s : κ) :
    w s ^ 2 * (1 + ∑ j : {j : κ // j ≠ a}, rawVector w a j r * rawVector w a j s) =
      if r = s then 1 else 0 := by
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne
    (fun j => rawVector w a j r * rawVector w a j s) a
  rw [sum_rawVectors w hw hs] at hsplit
  have hsum : (∑ j : {j : κ // j ≠ a}, rawVector w a j r * rawVector w a j s) =
      (if r = s then 1 / w r ^ 2 else 0) - pole w a r - pole w a s
        + pole w a r * pole w a s - rawVector w a a r * rawVector w a a s := by
    linarith
  rw [hsum]
  have ha : w a ≠ 0 := ne_of_gt (hw a)
  have hr : w r ≠ 0 := ne_of_gt (hw r)
  have hs0 : w s ≠ 0 := ne_of_gt (hw s)
  have hb : 1 + w a ≠ 0 := ne_of_gt (by linarith [hw a])
  by_cases hra : r = a <;> by_cases hsa : s = a
  · subst r
    subst s
    simp only [rawVector, spike, pole, ↓reduceIte]
    field_simp [ha, hb]
    <;> ring
  · subst r
    have has : a ≠ s := Ne.symm hsa
    simp only [rawVector, spike, pole, ↓reduceIte, if_neg hsa, if_neg has]
    field_simp [ha, hs0, hb]
    <;> ring
  · subst s
    simp only [rawVector, spike, pole, ↓reduceIte, if_neg hra]
    field_simp [ha, hr, hb]
    <;> ring
  · by_cases hrs : r = s
    · subst s
      simp only [rawVector, spike, pole, if_neg hra, ↓reduceIte]
      field_simp [ha, hr, hb]
      <;> ring
    · simp only [rawVector, spike, pole, if_neg hra, if_neg hsa, if_neg hrs]
      field_simp [ha, hr, hs0, hb]
      <;> ring

theorem explicitBasis_mean (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (j : {j : κ // j ≠ a}) :
    (∑ r, π r * explicitBasis π a j r) = 0 := by
  have hw : ∀ r, 0 < Real.sqrt (π r) := fun r => Real.sqrt_pos.mpr (hπ r)
  have hw2 : ∀ r, Real.sqrt (π r) ^ 2 = π r := fun r => Real.sq_sqrt (hπ r).le
  have hsum : (∑ r, Real.sqrt (π r) ^ 2) = 1 := by simpa only [hw2] using hs
  have h := rawVector_mean (fun r => Real.sqrt (π r)) hw hsum a j
  simpa only [weightedSum, explicitBasis, hw2] using h

theorem explicitBasis_orthogonal (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (i j : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
      if i = j then 1 else 0 := by
  have hw : ∀ r, 0 < Real.sqrt (π r) := fun r => Real.sqrt_pos.mpr (hπ r)
  have hw2 : ∀ r, Real.sqrt (π r) ^ 2 = π r := fun r => Real.sq_sqrt (hπ r).le
  have hsum : (∑ r, Real.sqrt (π r) ^ 2) = 1 := by simpa only [hw2] using hs
  have h := rawVector_orthogonal (fun r => Real.sqrt (π r)) hw hsum a i j i.property j.property
  simpa only [weightedSum, explicitBasis, hw2, Subtype.val_inj] using h

theorem explicitBasis_third_ne_zero (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) (a : κ)
    (hmax : ∀ r, π r ≤ π a) (i j k : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0 := by
  have hw : ∀ r, 0 < Real.sqrt (π r) := fun r => Real.sqrt_pos.mpr (hπ r)
  have hw2 : ∀ r, Real.sqrt (π r) ^ 2 = π r := fun r => Real.sq_sqrt (hπ r).le
  have hsum : (∑ r, Real.sqrt (π r) ^ 2) = 1 := by simpa only [hw2] using hs
  have hmax' : ∀ r, Real.sqrt (π r) ^ 2 ≤ Real.sqrt (π a) ^ 2 := by simpa only [hw2] using hmax
  have h := rawVector_third_ne_zero (fun r => Real.sqrt (π r)) hw hsum hc a hmax'
    i j k i.property j.property k.property
  simpa only [weightedSum, explicitBasis, hw2] using h

theorem explicitBasis_complete (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a r s : κ) :
    π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
      if r = s then 1 else 0 := by
  have hw : ∀ r, 0 < Real.sqrt (π r) := fun r => Real.sqrt_pos.mpr (hπ r)
  have hw2 : ∀ r, Real.sqrt (π r) ^ 2 = π r := fun r => Real.sq_sqrt (hπ r).le
  have hsum : (∑ r, Real.sqrt (π r) ^ 2) = 1 := by simpa only [hw2] using hs
  have h := rawVector_complete (fun r => Real.sqrt (π r)) hw hsum a r s
  simpa only [explicitBasis, hw2] using h

/-- A full explicit centered basis with no vanishing third structure constant. -/
theorem exists_explicit_good_basis (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) :
    ∃ a : κ,
      (∀ j : {j : κ // j ≠ a}, ∑ r, π r * explicitBasis π a j r = 0) ∧
      (∀ i j : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
          if i = j then 1 else 0) ∧
      (∀ r s : κ,
        π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
          if r = s then 1 else 0) ∧
      (∀ i j k : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0) := by
  have hpos : 0 < Fintype.card κ := by omega
  haveI : Nonempty κ := Fintype.card_pos_iff.mp hpos
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset κ) π Finset.univ_nonempty
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · exact fun j => explicitBasis_mean π hπ hs a j
  · exact fun i j => explicitBasis_orthogonal π hπ hs a i j
  · exact fun r s => explicitBasis_complete π hπ hs a r s
  · exact fun i j k => explicitBasis_third_ne_zero π hπ hs hc a
      (fun r => hmax r (Finset.mem_univ r)) i j k

end ATRSpan
