import LocalBioNJ.Defs

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJ

private theorem incompatible_pair_splits {n : ℕ} {S U : Finset (Fin n)} {a b c d : Fin n}
    (compatible : Compatible S U) (matchS : PairSplit S a b c d) : ¬ PairSplit U a c b d := by
  intro matchU
  unfold Compatible PairSplit at *
  rcases matchS with hS | hS <;> rcases matchU with hU | hU <;>
    rcases compatible with h | h | h | h
  all_goals first
    | rw [Finset.disjoint_left] at h; tauto
    | exact (by have := h hS.1; tauto : False)
    | exact (by have := h hS.2.2.1; tauto : False)
    | exact (by have := h hU.1; tauto : False)
    | exact (by have := h hU.2.2.1; tauto : False)
    | have hm (v : Fin n) : v ∈ S ∨ v ∈ U := Finset.mem_union.mp (h.symm ▸ Finset.mem_univ v)
      have := hm a; have := hm b; have := hm c; have := hm d; tauto

private def gap {n : ℕ} (D : Matrix n) (a b c d : Fin n) : ℝ :=
  D a c + D b d - (D a b + D c d)

private theorem cut_gap {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a b c d : Fin n) :
    gap (cutDistance S w) a b c d =
      if PairSplit S a b c d then 2*w else if PairSplit S a c b d then -2*w else 0 := by
  classical
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
    simp [gap, cutDistance, PairSplit, ha, hb, hc, hd] <;> ring

private theorem distance_gap {n : ℕ} (T : WeightedSplits n) (a b c d : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    gap T.distance a b c d = ∑ S ∈ T.splits, gap (cutDistance S (T.length S)) a b c d := by
  simp [gap, WeightedSplits.distance, ab, ac, bd, cd, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private theorem split_gap_bound {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    {S : Finset (Fin n)} (hS : S ∈ T.splits) {a b c d : Fin n} (matchS : PairSplit S a b c d)
    (ab : a ≠ b) (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    2 * T.length S ≤ gap T.distance a b c d := by
  classical
  rw [distance_gap T a b c d ab ac bd cd]
  have other (U : Finset (Fin n)) (hU : U ∈ T.splits) :
      0 ≤ gap (cutDistance U (T.length U)) a b c d := by
    rw [cut_gap]
    by_cases m : PairSplit U a b c d
    · rw [ite_eq_left m]
      exact mul_nonneg (by norm_num) (tree.2.2.1 U hU).2.2.le
    · rw [ite_eq_right m, ite_eq_right (incompatible_pair_splits (tree.2.2.2 S hS U hU).1 matchS)]
  have selected : gap (cutDistance S (T.length S)) a b c d = 2 * T.length S := by
    rw [cut_gap, ite_eq_left matchS]
  rw [← selected]
  exact Finset.single_le_sum (fun U hU => other U hU) hS

private theorem noisy_gap {n : ℕ} {D E : Matrix n} {delta : ℝ}
    (noisy : DistanceError D E delta) (a b c d : Fin n) :
    gap E a b c d - 4 * delta ≤ gap D a b c d ∧
    gap D a b c d ≤ gap E a b c d + 4 * delta := by
  have ab := abs_le.mp (noisy a b)
  have ac := abs_le.mp (noisy a c)
  have bd := abs_le.mp (noisy b d)
  have cd := abs_le.mp (noisy c d)
  unfold gap
  constructor <;> linarith [ab.1, ab.2, ac.1, ac.2, bd.1, bd.2, cd.1, cd.2]

private theorem noncherry_witness {n : ℕ} (T : WeightedSplits n) (R : Finset (Fin n))
    (a b : Fin n) (notCherry : ¬ CherryIn T R a b) :
    ∃ S ∈ T.splits, ∃ c ∈ R, ∃ d ∈ R,
      c ≠ a ∧ d ≠ b ∧ PairSplit S a c b d := by
  classical
  unfold CherryIn at notCherry
  push Not at notCherry
  obtain ⟨S, hs, hLeft, hRight, diff⟩ := notCherry
  rcases diff with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne hLeft a
    obtain ⟨d, hd, hdb⟩ := Finset.exists_mem_ne hRight b
    exact ⟨S, hs, c, (Finset.mem_inter.mp hc).1, d, (Finset.mem_sdiff.mp hd).1, hca, hdb,
      Or.inl ⟨ha, (Finset.mem_inter.mp hc).2, hb, (Finset.mem_sdiff.mp hd).2⟩⟩
  · obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne hRight a
    obtain ⟨d, hd, hdb⟩ := Finset.exists_mem_ne hLeft b
    exact ⟨S, hs, c, (Finset.mem_sdiff.mp hc).1, d, (Finset.mem_inter.mp hd).1, hca, hdb,
      Or.inr ⟨ha, (Finset.mem_sdiff.mp hc).2, hb, (Finset.mem_inter.mp hd).2⟩⟩

private theorem quartet_guard_sound {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta h : ℝ) (noisy : DistanceError D T.distance delta)
    (R : Finset (Fin n)) (a b : Fin n) (ab : a ≠ b)
    (dominates : ∀ S ∈ T.splits, 4 * delta - 2 * T.length S ≤ h)
    (cert : Guarded D R h a b) : CherryIn T R a b := by
  by_contra notCherry
  obtain ⟨S, hS, c, hc, d, hd, hca, hdb, separated⟩ := noncherry_witness T R a b notCherry
  have details : c ≠ d ∧ c ≠ b ∧ d ≠ a := by
    unfold PairSplit at separated
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      tauto
    · rintro rfl
      tauto
    · rintro rfl
      tauto
  obtain ⟨hcd, hcb, hda⟩ := details
  have gapTrue := split_gap_bound T tree hS separated hca.symm ab hcd hdb.symm
  have gapObserved := (noisy_gap noisy a c b d).1
  have margin := cert c hc d hd hcd hca hcb hda hdb
  unfold QuartetMargin at margin
  have hmin := min_le_left (D a c + D b d) (D a d + D b c)
  unfold gap at *
  linarith [dominates S hS]

/-- A positive observed margin of four error units certifies a true restricted cherry. -/
theorem quartet_guard_certificate {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (R : Finset (Fin n)) (_many : 4 ≤ R.card) (a b : Fin n)
    (_aR : a ∈ R) (_bR : b ∈ R) (ab : a ≠ b)
    (cert : Guarded D R (4 * delta) a b) : CherryIn T R a b := by
  apply quartet_guard_sound T tree D delta (4 * delta) noisy R a b ab _ cert
  intro S hS
  linarith [(tree.2.2.1 S hS).2.2]

/-- Under the half-internal-edge bound, the zero-margin guard cannot accept a false cherry. -/
theorem quartet_guard_exact_sound {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (a b : Fin n) (ab : a ≠ b) : Guarded D R 0 a b → CherryIn T R a b := by
  apply quartet_guard_sound T tree D delta 0 noisy R a b ab
  intro S hS
  linarith [large S hS]


private theorem split_for_cherry {n : ℕ} (T : WeightedSplits n) (R : Finset (Fin n))
    {a b c d : Fin n} (aR : a ∈ R) (bR : b ∈ R) (cR : c ∈ R) (dR : d ∈ R)
    (ac : a ≠ c) (bd : b ≠ d) (cherry : CherryIn T R a b) {S : Finset (Fin n)}
    (hS : S ∈ T.splits) : ¬ PairSplit S a c b d := by
  intro h
  rcases h with h | h
  · have leftSide := Finset.one_lt_card.mpr
      ⟨a, Finset.mem_inter.mpr ⟨aR, h.1⟩, c, Finset.mem_inter.mpr ⟨cR, h.2.1⟩, ac⟩
    have rightSide := Finset.one_lt_card.mpr
      ⟨b, Finset.mem_sdiff.mpr ⟨bR, h.2.2.1⟩, d, Finset.mem_sdiff.mpr ⟨dR, h.2.2.2⟩, bd⟩
    exact h.2.2.1 ((cherry S hS leftSide rightSide).mp h.1)
  · have leftSide := Finset.one_lt_card.mpr
      ⟨b, Finset.mem_inter.mpr ⟨bR, h.2.2.1⟩, d, Finset.mem_inter.mpr ⟨dR, h.2.2.2⟩, bd⟩
    have rightSide := Finset.one_lt_card.mpr
      ⟨a, Finset.mem_sdiff.mpr ⟨aR, h.1⟩, c, Finset.mem_sdiff.mpr ⟨cR, h.2.1⟩, ac⟩
    exact h.1 ((cherry S hS leftSide rightSide).mpr h.2.2.1)

theorem distance_symm {n : ℕ} (T : WeightedSplits n) (a b : Fin n) :
    T.distance a b = T.distance b a := by
  by_cases eq : a = b
  · subst b; rfl
  · simp [WeightedSplits.distance, eq, Ne.symm eq]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro S _
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [cutDistance, ha, hb]

/-- For resolved quartets the half-internal-edge bound makes the guard exact. -/
theorem quartet_guard_of_resolved {n : ℕ} (T : WeightedSplits n) (tree : PositiveBinary T)
    (resolved : ResolvedQuartets T) (D : Matrix n) (delta : ℝ) (noisy : DistanceError D T.distance delta)
    (large : ∀ S ∈ T.splits, 2 * delta < T.length S)
    (R : Finset (Fin n)) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b) :
    Guarded D R 0 a b ↔ CherryIn T R a b := by
  refine ⟨quartet_guard_exact_sound T tree D delta noisy large R a b ab, ?_⟩
  intro cherry c cR d dR cd ca cb da db
  obtain ⟨S, hS, separated⟩ := resolved a b c d ab ca.symm da.symm cb.symm db.symm cd
  have pair : PairSplit S a b c d := by
    rcases separated with h | h | h
    · exact h
    · exact False.elim ((split_for_cherry T R aR bR cR dR ca.symm db.symm cherry hS) h)
    · exact False.elim ((split_for_cherry T R aR bR dR cR da.symm cb.symm cherry hS) h)
  have pairRev : PairSplit S a b d c := by unfold PairSplit at *; tauto
  have lower := split_gap_bound T tree hS pair ab ca.symm db.symm cd
  have lowerRev := split_gap_bound T tree hS pairRev ab da.symm cb.symm cd.symm
  have bd := (abs_le.mp (noisy b d)).1
  have bc := (abs_le.mp (noisy b c)).1
  have abError := (abs_le.mp (noisy a b)).2
  have cdError := (abs_le.mp (noisy c d)).2
  have ac := (abs_le.mp (noisy a c)).1
  have ad := (abs_le.mp (noisy a d)).1
  unfold gap at lower lowerRev
  rw [distance_symm T d c] at lowerRev
  unfold QuartetMargin
  rw [lt_sub_iff_add_lt, zero_add, lt_min_iff]
  constructor <;> linarith [large S hS]

end LocalBioNJ
