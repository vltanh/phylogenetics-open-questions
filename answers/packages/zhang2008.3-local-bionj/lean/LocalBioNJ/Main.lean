import LocalBioNJ.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJ

private theorem cut_row {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a : Fin n) :
    (∑ c : Fin n, cutDistance S w a c) =
      if a ∈ S then ((Finset.univ \ S).card : ℝ) * w else (S.card : ℝ) * w := by
  classical
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha]
    calc
      _ = ∑ c : Fin n, (if c ∈ Finset.univ \ S then w else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c ∈ S <;> simp [cutDistance, ha, hc]
      _ = _ := by
        rw [← Finset.sum_filter]
        have filtered : Finset.univ.filter (fun c => c ∈ Finset.univ \ S) = Finset.univ \ S := by
          ext c; simp
        rw [filtered, Finset.sum_const, nsmul_eq_mul]
  · rw [ite_eq_right ha]
    calc
      _ = ∑ c : Fin n, (if c ∈ S then w else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : c ∈ S <;> simp [cutDistance, ha, hc]
      _ = _ := by rw [← Finset.sum_filter]; simp

/-- Each split contributes its opposite-side reward to the transformed score. -/
theorem split_score {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b : Fin n) (_hab : a ≠ b) :
    -(q (cutDistance S w) Finset.univ a b) / 2 = w * oppositeReward S a b := by
  have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have countR : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (n : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add] using
      congrArg (fun k : ℕ => (k : ℝ)) count
  have weighted := congrArg (fun k : ℝ => k * w) countR
  rw [q, cut_row, cut_row]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [cutDistance, oppositeReward, ha, hb] <;> nlinarith [weighted]

/-- Finite descent in the common ordering reaches a reciprocal row minimum. -/
theorem reciprocal_basin {n : ℕ} (Q : Matrix n) (rank : Fin n → Fin n → ℕ)
    (edges : Fin n → Fin n → Prop) (next : Fin n → Fin n)
    (symmetric : ∀ a b, Q a b = Q b a ∧ (edges a b ↔ edges b a))
    (order : CommonOrder rank) (rule : RowNext Q rank edges next)
    (a : Fin n) (eligible : ∃ b, b ≠ a ∧ edges a b) :
    ∃ i j, i ≠ j ∧ ReachesPair next a i j := by
  let reached : Set (Fin n) := {v | ∃ k : ℕ, (next^[k]) a = v}
  have ha : a ∈ reached := ⟨0, rfl⟩
  have nextReached (v : Fin n) (hv : v ∈ reached) : next v ∈ reached := by
    obtain ⟨k, hk⟩ := hv
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have allEligible (v : Fin n) (hv : v ∈ reached) : ∃ b, b ≠ v ∧ edges v b := by
    obtain ⟨k, rfl⟩ := hv
    induction k with
    | zero => exact eligible
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let v := (next^[k]) a
      have edge := rule v ih
      exact ⟨v, Ne.symm edge.1, (symmetric v (next v)).2.mp edge.2.1⟩
  obtain ⟨i, hi, smallestQ⟩ := reached.exists_min_image (fun v => Q v (next v))
    (Set.toFinite _) ⟨a, ha⟩
  let tied := {v ∈ reached | Q v (next v) = Q i (next i)}
  have hiTie : i ∈ tied := ⟨hi, rfl⟩
  obtain ⟨u, hu, smallestRank⟩ := tied.exists_min_image (fun v => rank v (next v))
    (Set.toFinite _) ⟨i, hiTie⟩
  have jReached := nextReached u hu.1
  have step := rule u (allEligible u hu.1)
  have back : next (next u) = u := by
    by_contra h
    have lower := (rule (next u) (allEligible (next u) jReached)).2.2 u
      (Ne.symm step.1) (Ne.symm h) ((symmetric u (next u)).2.mp step.2.1)
    rw [Lower, ← (symmetric u (next u)).1, ← order.1 u (next u)] at lower
    rcases lower with hq | ⟨hq, hr⟩
    · exact (not_lt_of_ge (hu.2 ▸ smallestQ (next u) jReached)) hq
    · exact (not_lt_of_ge (smallestRank (next u) ⟨jReached, hq.trans hu.2⟩)) hr
  obtain ⟨k, hk⟩ := hu.1
  exact ⟨u, next u, Ne.symm step.1, rfl, back, k, Or.inl hk⟩

private theorem erased_count {n : ℕ} (R : Finset (Fin n)) (i j : Fin n)
    (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j) :
    (((R.erase i).erase j).card : ℝ) = (R.card : ℝ) - 2 := by
  have hi := Finset.card_erase_add_one iR
  have hj := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm ij, jR⟩)
  have h : ((R.erase i).erase j).card + 2 = R.card := by omega
  exact_mod_cast (show (((R.erase i).erase j).card : ℝ) = (R.card : ℝ) - 2 from by
    have h' : (((R.erase i).erase j).card : ℝ) + 2 = (R.card : ℝ) := by exact_mod_cast h
    linarith)

private theorem variance_objective {n : ℕ} (V : Matrix n) (R : Finset (Fin n))
    (i j : Fin n) (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j) (x : ℝ) :
    (∑ k ∈ (R.erase i).erase j, varianceReduction V i j k x) =
      (∑ k ∈ (R.erase i).erase j, V j k) -
        x * (∑ k ∈ (R.erase i).erase j, (V j k - V i k)) -
        x * (1 - x) * (((R.card : ℝ) - 2) * V i j) := by
  simp only [varianceReduction, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, erased_count R i j iR jR ij]
  ring

private theorem minimize_variance_parabola (c u x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    let t := if 0 < 2 * c then min 1 (max 0 (1 / 2 + u / (2 * c)))
      else if 2 * c = 0 ∧ u = 0 then 1 / 2 else if 0 < u then 1 else 0;
    - t * u - t * (1 - t) * c ≤ -x * u - x * (1 - x) * c := by
  dsimp only
  split_ifs with hc hz hu
  · let z : ℝ := 1 / 2 + u / (2 * c)
    change - min 1 (max 0 z) * u - min 1 (max 0 z) * (1 - min 1 (max 0 z)) * c ≤ _
    have hc' : 0 < c := by linarith
    have z_eq : z * (2 * c) = c + u := by dsimp [z]; field_simp
    have sqdiff (y : ℝ) : -y * u - y * (1 - y) * c = c * ((y - z)^2 - z^2) := by
      have hm := congrArg (fun a : ℝ => y * a) z_eq
      nlinarith
    rw [sqdiff, sqdiff]
    apply mul_le_mul_of_nonneg_left _ hc'.le
    by_cases hl : z < 0
    · rw [max_eq_left hl.le, min_eq_right zero_le_one]
      nlinarith [mul_nonneg hx.1 (show 0 ≤ x - 2 * z by linarith)]
    · rw [max_eq_right (le_of_not_gt hl)]
      by_cases hr : 1 < z
      · rw [min_eq_left hr.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 2 * z - (1 + x) by linarith)]
      · rw [min_eq_right (le_of_not_gt hr)]
        nlinarith [sq_nonneg (x-z)]
  · obtain ⟨he, rfl⟩ := hz
    have : c = 0 := by linarith
    simp [this]
  · have concave := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (show c ≤ 0 by linarith)
    have endpoint := mul_nonneg (sub_nonneg.mpr hx.2) hu.le
    nlinarith
  · have concave := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (show c ≤ 0 by linarith)
    have endpoint := mul_nonpos_of_nonneg_of_nonpos hx.1 (le_of_not_gt hu)
    nlinarith

/-- The clipped quadratic minimizer and its endpoint cases minimize total variance. -/
theorem bioWeight_minimizes {n : ℕ} (V : Matrix n) (R : Finset (Fin n))
    (_many : 3 ≤ R.card) (i j : Fin n) (iR : i ∈ R) (jR : j ∈ R) (ij : i ≠ j)
    (lambda : ℝ) (valid : 0 ≤ lambda ∧ lambda ≤ 1) :
    (∑ k ∈ (R.erase i).erase j, varianceReduction V i j k (bioWeight V R i j)) ≤
      ∑ k ∈ (R.erase i).erase j, varianceReduction V i j k lambda := by
  rw [variance_objective V R i j iR jR ij, variance_objective V R i j iR jR ij]
  have h := minimize_variance_parabola (((R.card : ℝ) - 2) * V i j)
    (∑ k ∈ (R.erase i).erase j, (V j k - V i k)) lambda valid
  have denom : 2 * ((R.card : ℝ) - 2) * V i j = 2 * (((R.card : ℝ) - 2) * V i j) := by ring
  unfold bioWeight
  rw [denom]
  linarith

end LocalBioNJ
