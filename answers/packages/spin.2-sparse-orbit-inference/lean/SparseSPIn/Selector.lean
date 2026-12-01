import SparseSPIn.Main
import SparseSPIn.Amplification

noncomputable section
open scoped BigOperators Classical

namespace SparseSPIn
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem median_accuracy (r : ℕ) (v : Fin (2 * r + 1) → ℝ)
    (θ ε m : ℝ) (Good : Fin (2 * r + 1) → Prop)
    (hmedian : IsMedian r v m)
    (hbad : (Finset.univ.filter fun i => ¬ Good i).card ≤ r)
    (hgood : ∀ i, Good i → |v i - θ| ≤ ε) : |m - θ| ≤ ε := by
  classical
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r + 1)))) Good
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hmany : r < (Finset.univ.filter Good).card := by omega
  apply abs_le.mpr
  constructor
  · by_contra h
    have hm : m < θ - ε := by linarith [lt_of_not_ge h]
    have hs : Finset.univ.filter Good ⊆ Finset.univ.filter (fun i => m < v i) := by
      intro i hi
      have hg := (abs_le.mp (hgood i (Finset.mem_filter.mp hi).2)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hle := le_trans (Finset.card_le_card hs) hmedian.2
    omega
  · by_contra h
    have hm : θ + ε < m := by linarith [lt_of_not_ge h]
    have hs : Finset.univ.filter Good ⊆ Finset.univ.filter (fun i => v i < m) := by
      intro i hi
      have hg := (abs_le.mp (hgood i (Finset.mem_filter.mp hi).2)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hle := le_trans (Finset.card_le_card hs) hmedian.1
    omega

theorem pair_median_accuracy (p : α → ℝ) (N r : ℕ) (ε : ℝ)
    (x : Sample (Sample α N) (2 * r + 1)) (med : α → α → ℝ)
    (hm : MedianPairs r (fun i => frequency (x i)) med)
    (hbad : eventCount (PairBad p ε) x ≤ r) : PairClose p med ε := by
  classical
  intro a b
  apply median_accuracy r (fun i => frequency (x i) a - frequency (x i) b)
    (p a - p b) ε (med a b) (fun i => ¬ PairBad p ε (x i)) (hm a b)
  · simpa only [not_not, eventCount] using hbad
  · intro i hi
    exact le_of_not_gt (fun h => hi ⟨a, b, h⟩)

theorem true_class_accepted (p : α → ℝ) (R : α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ)
    (hclose : PairClose p med ε) (htrue : SymmetricFor R p) : Accepted R med ε := by
  intro a b hab
  have h := hclose a b
  simpa only [htrue a b hab, sub_self, sub_zero] using h

theorem separated_class_rejected (p : α → ℝ) (R : α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (hgap : ∃ a b, R a b ∧ 2 * ε < |p a - p b|) : ¬ Accepted R med ε := by
  obtain ⟨a, b, hab, hgap⟩ := hgap
  intro haccept
  have hc := hclose a b
  have ha := haccept a b hab
  have ht : |p a - p b| ≤ |med a b - (p a - p b)| + |med a b| := by
    calc
      |p a - p b| = |med a b - (med a b - (p a - p b))| := by congr 1; ring
      _ ≤ |med a b| + |med a b - (p a - p b)| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

theorem first_accepted_mem (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (h : ∃ j, Accepted (R j) med ε) :
    Accepted (R (firstAccepted J R med ε h)) med ε := by
  classical
  unfold firstAccepted
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun j : Fin (J + 1) => Accepted (R j) med ε))
    (by obtain ⟨j, hj⟩ := h
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩))).2

theorem first_accepted_le (J : ℕ) (R : Fin (J + 1) → α → α → Prop)
    (med : α → α → ℝ) (ε : ℝ) (h : ∃ j, Accepted (R j) med ε)
    (j : Fin (J + 1)) (hj : Accepted (R j) med ε) :
    firstAccepted J R med ε h ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem selector_no_overfit (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    selectClass J R hfree med ε ≤ j := by
  exact first_accepted_le J R med ε _ j (true_class_accepted p (R j) med ε hclose htrue)

theorem selector_exact (p : α → ℝ) (J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : α → α → ℝ) (ε : ℝ) (hclose : PairClose p med ε)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectClass J R hfree med ε = j := by
  have hle := selector_no_overfit p J R hfree med ε hclose j htrue
  apply le_antisymm hle
  by_contra h
  have hlt : selectClass J R hfree med ε < j := lt_of_not_ge h
  have hr := separated_class_rejected p (R (selectClass J R hfree med ε)) med ε
    hclose (hgap _ hlt)
  exact hr (first_accepted_mem J R med ε _)

theorem calibrated_selector_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 2 * ε < |p a - p b|) :
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  classical
  have hpoint (x : Sample (Sample α N) (2 * r + 1)) :
      (if selectClass J R hfree (med x) ε ≠ j then (1 : ℝ) else 0) ≤
        if r + 1 ≤ eventCount (PairBad p ε) x then 1 else 0 := by
    by_cases hbad : r + 1 ≤ eventCount (PairBad p ε) x
    · simp only [if_pos hbad]
      split_ifs <;> norm_num
    · have hsmall : eventCount (PairBad p ε) x ≤ r := by omega
      have hc := pair_median_accuracy p N r ε x (med x) (hm x) hsmall
      have hs := selector_exact p J R hfree (med x) ε hc j htrue hgap
      simp [hs, hbad]
  calc
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
        manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) := by
      unfold selectionRisk manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x)
        (iid_weight_nonnegative (iidWeight p N) (iid_weight_nonnegative p hp0 N) _ x)
    _ ≤ _ := calibrated_majority_failure p hp hp0 N hN ε hε hcal r

theorem calibrated_overfit_error (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p) :
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  classical
  have hpoint (x : Sample (Sample α N) (2 * r + 1)) :
      (if j < selectClass J R hfree (med x) ε then (1 : ℝ) else 0) ≤
        if r + 1 ≤ eventCount (PairBad p ε) x then 1 else 0 := by
    by_cases hbad : r + 1 ≤ eventCount (PairBad p ε) x
    · simp only [if_pos hbad]
      split_ifs <;> norm_num
    · have hsmall : eventCount (PairBad p ε) x ≤ r := by omega
      have hc := pair_median_accuracy p N r ε x (med x) (hm x) hsmall
      have hs := selector_no_overfit p J R hfree (med x) ε hc j htrue
      simp [not_lt.mpr hs, hbad]
  calc
    overfitRisk p N (2 * r + 1) J R hfree med ε j ≤
        manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) := by
      unfold overfitRisk manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x)
        (iid_weight_nonnegative (iidWeight p N) (iid_weight_nonnegative p hp0 N) _ x)
    _ ≤ _ := calibrated_majority_failure p hp hp0 N hN ε hε hcal r

theorem integer_rejection_equivalence (D : ℝ) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32) :
    ε < |D / N| ↔ 32 * (N : ℝ) < D ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := ne_of_gt hn
  have hscale : (N : ℝ) ^ 2 * ε ^ 2 = 32 * (N : ℝ) := by
    calc
      (N : ℝ) ^ 2 * ε ^ 2 = (N : ℝ) * ((N : ℝ) * ε ^ 2) := by ring
      _ = (N : ℝ) * 32 := by rw [hcal]
      _ = 32 * (N : ℝ) := by ring
  have hs : ε < |D / N| ↔ ε ^ 2 < (D / N) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hε (abs_nonneg (D / N))).symm
  rw [hs]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_left h (sq_pos_of_pos hn)
    have he : (N : ℝ) ^ 2 * (D / N) ^ 2 = D ^ 2 := by field_simp [hn0]
    simpa only [he, hscale] using hm
  · intro h
    by_contra hnot
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (sq_nonneg (N : ℝ))
    have he : (N : ℝ) ^ 2 * (D / N) ^ 2 = D ^ 2 := by field_simp [hn0]
    rw [he, hscale] at hm
    exact (not_le_of_gt h) hm

theorem squared_gap_sufficient (d ε : ℝ) (N : ℕ) (hN : 0 < N)
    (hε : 0 ≤ ε) (hcal : (N : ℝ) * ε ^ 2 = 32)
    (hgap : 128 < (N : ℝ) * d ^ 2) : 2 * ε < |d| := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra h
  have hh : |d| ≤ 2 * ε := le_of_not_gt h
  have hs : d ^ 2 ≤ 4 * ε ^ 2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg d) (by linarith : 0 ≤ 2 * ε)).mpr hh
    nlinarith [sq_abs d]
  have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hn)
  nlinarith

theorem calibrated_selector_squared_power (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N) (r J : ℕ)
    (R : Fin (J + 1) → α → α → Prop) (hfree : ∀ a b, ¬ R (Fin.last J) a b)
    (med : Sample (Sample α N) (2 * r + 1) → α → α → ℝ)
    (hm : ∀ x, MedianPairs r (fun i => frequency (x i)) (med x))
    (ε : ℝ) (hε : 0 < ε) (hcal : (N : ℝ) * ε ^ 2 = 32)
    (j : Fin (J + 1)) (htrue : SymmetricFor (R j) p)
    (hgap : ∀ i < j, ∃ a b, R i a b ∧ 128 < (N : ℝ) * (p a - p b) ^ 2) :
    selectionRisk p N (2 * r + 1) J R hfree med ε j ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  apply calibrated_selector_error p hp hp0 N hN r J R hfree med hm ε hε
    (le_of_eq hcal.symm) j htrue
  intro i hi
  obtain ⟨a, b, hab, hgapab⟩ := hgap i hi
  exact ⟨a, b, hab, squared_gap_sufficient (p a - p b) ε N hN (le_of_lt hε) hcal hgapab⟩

end SparseSPIn
