import ScalarSupport.Products

namespace ScalarSupport

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem totalProduct_pos (s : Finset ι) (a : ι → ℝ) (ha : Ratios s a) :
    0 < totalProduct s a :=
  Finset.prod_pos (fun i hi => lt_of_lt_of_le zero_lt_one (ha i hi))

theorem evidence_pos (s : Finset ι) (a x : ι → ℝ)
    (ha : Ratios s a) (hx : Cube s x) : 0 < otherEvidence s a x := by
  have hb := product_bounds s a x ha hx
  unfold otherEvidence
  linarith [hb.1, hb.2.2.1]

/-- Theorem 2.3(a): an exact, attained conservative local posterior bound. -/
theorem sharp_lower_bound (C : ℝ) (s : Finset ι) (a x : ι → ℝ)
    (hC : 0 < C) (ha : Ratios s a) (hx : Cube s x) :
    C / (C + totalProduct s a + 1) ≤ support C s a x ∧
      support C s a (fun _ => 0) = C / (C + totalProduct s a + 1) := by
  have hP := totalProduct_pos s a ha
  have hH := evidence_pos s a x ha hx
  constructor
  · unfold support
    apply (div_le_div_iff_of_pos_left hC (by linarith) (by linarith)).2
    linarith [alternative_sum_upper s a x ha hx]
  · unfold support
    rw [aligned_evidence]
    congr 1
    ring

/-- Theorem 2.3(b): every completion has a vertex with at least as much posterior support. -/
theorem posterior_corner (C : ℝ) (s : Finset ι) (a x : ι → ℝ)
    (hC : 0 < C) (ha : Ratios s a) (hx : Cube s x) :
    ∃ b : ι → Bool, support C s a x ≤ support C s a (corner b) := by
  obtain ⟨b, hb⟩ := corner_min s a x hx
  refine ⟨b, ?_⟩
  have hH := evidence_pos s a x ha hx
  have hB := evidence_pos s a (corner b) ha (cube_corner s b)
  unfold support
  apply (div_le_div_iff_of_pos_left hC (by linarith) (by linarith)).2
  linarith

/-- Explicit finite-certificate equivalence for an arbitrary rational threshold. -/
theorem threshold_corner_iff (C τ : ℝ) (s : Finset ι) (a : ι → ℝ)
    (hC : 0 < C) (ha : Ratios s a) :
    (∃ x : ι → ℝ, Cube s x ∧ τ ≤ support C s a x) ↔
    (∃ b : ι → Bool, τ ≤ support C s a (corner b)) := by
  constructor
  · rintro ⟨x, hx, ht⟩
    obtain ⟨b, hb⟩ := posterior_corner C s a x hC ha hx
    exact ⟨b, le_trans ht hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨corner b, cube_corner s b, hb⟩

theorem two_sided_sum {L R B : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : 0 < B) (hp : B^2 ≤ L * R) : 2 * B ≤ L + R := by
  by_contra h
  have hs : L + R < 2 * B := lt_of_not_ge h
  have hsum : 0 ≤ L + R := add_nonneg hL hR
  have hsq : (L + R)^2 < (2 * B)^2 :=
    (sq_lt_sq₀ hsum (by linarith)).2 hs
  nlinarith [sq_nonneg (L - R)]

/-- Theorem 2.3(c): the universal optimistic bound, with B the positive square root of P. -/
theorem upper_bound (C B : ℝ) (s : Finset ι) (a x : ι → ℝ)
    (hC : 0 < C) (hB : 0 < B) (ha : Ratios s a) (hx : Cube s x)
    (hP : totalProduct s a = B^2) :
    support C s a x ≤ C / (C + 2 * B) := by
  have hb := product_bounds s a x ha hx
  have hp := alternative_product_lower s a x ha hx
  have hs : 2 * B ≤ otherEvidence s a x := by
    apply two_sided_sum (le_trans zero_le_one hb.1)
      (le_trans zero_le_one hb.2.2.1) hB
    simpa [hP] using hp
  have hH := evidence_pos s a x ha hx
  unfold support
  exact (div_le_div_iff_of_pos_left hC (by linarith) (by linarith)).2 (by linarith)

theorem equal_of_product_and_sum {L R B : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : 0 < B) (hp : L * R = B^2) (hs : L + R ≤ 2 * B) : L = R := by
  have hsq : (L + R)^2 ≤ (2 * B)^2 :=
    (sq_le_sq₀ (add_nonneg hL hR) (by linarith)).2 hs
  have hd : (L - R)^2 ≤ 0 := by nlinarith
  have he : (L - R) * (L - R) = 0 := by
    simpa [pow_two] using le_antisymm hd (sq_nonneg (L - R))
  exact sub_eq_zero.mp (mul_self_eq_zero.mp he)

/-- Theorem 3.1: exact reduction from balanced products, with a rational threshold
whenever the input products have a rational square root. -/
theorem optimistic_threshold_iff (C B : ℝ) (s : Finset ι) (a : ι → ℝ)
    (hC : 0 < C) (hB : 0 < B) (ha : Ratios s a)
    (hP : totalProduct s a = B^2) :
    (∃ x : ι → ℝ, Cube s x ∧ C / (C + 2 * B) ≤ support C s a x) ↔
      Balanced s a := by
  rw [threshold_corner_iff C (C / (C + 2 * B)) s a hC ha]
  constructor
  · rintro ⟨b, hb⟩
    have bounds := product_bounds s a (corner b) ha (cube_corner s b)
    have hH := evidence_pos s a (corner b) ha (cube_corner s b)
    have hs : otherEvidence s a (corner b) ≤ 2 * B := by
      have hh := (div_le_div_iff_of_pos_left hC (by linarith)
        (by linarith)).1 hb
      linarith
    have heq := equal_of_product_and_sum (le_trans zero_le_one bounds.1)
      (le_trans zero_le_one bounds.2.2.1) hB
      ((corner_product_identity s a b).trans hP) hs
    refine ⟨b, ?_⟩
    rw [← (corner_products s a b).1, ← (corner_products s a b).2]
    exact heq
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hLR : leftProduct s a (corner b) = rightProduct s a (corner b) := by
      rw [(corner_products s a b).1, (corner_products s a b).2]
      exact hb
    have hp := (corner_product_identity s a b).trans hP
    have bounds := product_bounds s a (corner b) ha (cube_corner s b)
    have hsquare : (leftProduct s a (corner b))^2 = B^2 := by nlinarith
    have hLB : leftProduct s a (corner b) = B := by
      apply le_antisymm
      · exact (sq_le_sq₀ (le_trans zero_le_one bounds.1) hB.le).1 hsquare.le
      · exact (sq_le_sq₀ hB.le (le_trans zero_le_one bounds.1)).1 hsquare.ge
    have hH : otherEvidence s a (corner b) = 2 * B := by
      unfold otherEvidence
      linarith
    simp [support, hH]

/-- All exactly optimal completion questions can be decided by a finite binary search space. -/
theorem exists_best_corner (C : ℝ) (s : Finset ι) (a : ι → ℝ)
    (hC : 0 < C) (ha : Ratios s a) :
    ∃ b : ι → Bool, ∀ x, Cube s x → support C s a x ≤ support C s a (corner b) := by
  classical
  let values : Finset ℝ := s.powerset.image (fun T =>
    support C s a (corner (fun i => decide (i ∈ T))))
  have hne : values.Nonempty := by
    refine ⟨support C s a (corner (fun _ => false)), ?_⟩
    have hempty : (fun i : ι => decide (i ∈ (∅ : Finset ι))) = (fun _ => false) := by
      funext i
      simp
    exact Finset.mem_image.mpr ⟨∅, by simp, by rw [hempty]⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image values id hne
  obtain ⟨T, hT, hTv⟩ := Finset.mem_image.mp hv
  refine ⟨fun i => decide (i ∈ T), ?_⟩
  intro x hx
  obtain ⟨b, hb⟩ := posterior_corner C s a x hC ha hx
  let U := s.filter (fun i => b i = true)
  have hU : U ∈ s.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcorner : support C s a (corner (fun i => decide (i ∈ U))) =
      support C s a (corner b) := by
    have hxU : ∀ i ∈ s, corner (fun i => decide (i ∈ U)) i = corner b i := by
      intro i hi
      cases hbi : b i <;> simp [corner, U, hi, hbi]
    have hleft : leftProduct s a (corner (fun i => decide (i ∈ U))) =
        leftProduct s a (corner b) := Finset.prod_congr rfl (fun i hi => by rw [hxU i hi])
    have hright : rightProduct s a (corner (fun i => decide (i ∈ U))) =
        rightProduct s a (corner b) := Finset.prod_congr rfl (fun i hi => by rw [hxU i hi])
    simp [support, otherEvidence, hleft, hright]
  have hm := hmax _ (Finset.mem_image.mpr ⟨U, hU, rfl⟩)
  dsimp at hm
  rw [hcorner, ← hTv] at hm
  exact le_trans hb hm

/-- Every posterior between the attained minimum and maximum is feasible. -/
theorem posterior_range (C : ℝ) (s : Finset ι) (a : ι → ℝ)
    (hC : 0 < C) (ha : Ratios s a) :
    ∃ b : ι → Bool, ∀ p : ℝ,
      (∃ x : ι → ℝ, Cube s x ∧ support C s a x = p) ↔
        C / (C + totalProduct s a + 1) ≤ p ∧ p ≤ support C s a (corner b) := by
  obtain ⟨b, hb⟩ := exists_best_corner C s a hC ha
  let path (t : ℝ) (i : ι) := t * corner b i
  have hpath (t : ℝ) (ht : t ∈ Set.Icc 0 1) : Cube s (path t) := by
    intro i _
    cases h : b i <;> simp [path, corner, h, ht.1, ht.2]
  have hstart : path 0 = fun _ => 0 := by
    funext i
    simp [path]
  have hend : path 1 = corner b := by
    funext i
    simp [path]
  have hleft : Continuous (fun t => leftProduct s a (path t)) := by
    unfold leftProduct
    apply continuous_finsetProd s
    intro i _
    simp only [factor, path]
    fun_prop
  have hright : Continuous (fun t => rightProduct s a (path t)) := by
    unfold rightProduct
    apply continuous_finsetProd s
    intro i _
    simp only [factor, path]
    fun_prop
  have hcontinuous : ContinuousOn (fun t => support C s a (path t)) (Set.Icc 0 1) := by
    unfold support otherEvidence
    exact continuousOn_const.div
      (continuous_const.add (hleft.add hright)).continuousOn
      (fun t ht => ne_of_gt (add_pos hC (evidence_pos s a (path t) ha (hpath t ht))))
  refine ⟨b, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(sharp_lower_bound C s a x hC ha hx).1, hb x hx⟩
  · intro hp
    have hzero : support C s a (path 0) = C / (C + totalProduct s a + 1) := by
      rw [hstart]
      exact (sharp_lower_bound C s a (corner b) hC ha (cube_corner s b)).2
    have hinter : p ∈ Set.Icc (support C s a (path 0)) (support C s a (path 1)) := by
      simpa only [Set.mem_Icc, hzero, hend] using hp
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hcontinuous hinter
    exact ⟨path t, hpath t ht, heq⟩

end ScalarSupport
