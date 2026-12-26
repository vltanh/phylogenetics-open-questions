import UncertaintyPooling.Atomic

namespace UncertaintyPooling

noncomputable section

theorem two_other_rays {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (j : R) :
    ∃ a b : R, a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  have hcard : 1 < (Finset.univ.erase j : Finset R).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp hcard with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, b, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hab⟩

theorem third_ray {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (a b : R) : ∃ c : R, c ≠ a ∧ c ≠ b := by
  rcases two_other_rays many a with ⟨c, d, hca, hda, hcd⟩
  by_cases hcb : c = b
  · refine ⟨d, hda, ?_⟩
    intro hdb
    exact hcd (hcb.trans hdb.symm)
  · exact ⟨c, hca, hcb⟩

theorem two_total {R : Type*} [Fintype R] [DecidableEq R]
    (a b : R) (x y : ℝ) : total (twoFirst a b x y) = x + y := by
  simp [total, twoFirst, Finset.sum_add_distrib]

theorem two_fold_a {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) a = x - y := by
  simp [folded, two_total, twoFirst, hab]
  ring

theorem two_fold_b {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) b = y - x := by
  simp [folded, two_total, twoFirst, Ne.symm hab]
  ring

theorem two_fold_other {R : Type*} [Fintype R] [DecidableEq R]
    {a b j : R} (hja : j ≠ a) (hjb : j ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) j = -(x + y) := by
  simp [folded, two_total, twoFirst, hja, hjb]

theorem two_moments {R : Type*} [Fintype R] [DecidableEq R]
    (a b : R) (x y Q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : (x + y) ^ 2 ≤ Q) (hz : x + y = 0 → Q = 0) :
    ∃ m : Moments R, m.first = twoFirst a b x y ∧ m.second = Q := by
  refine ⟨{
    first := twoFirst a b x y
    second := Q
    nonneg := ?_
    sq_le := by simpa only [two_total] using hsq
    zero_second := by simpa only [two_total] using hz }, rfl, rfl⟩
  intro j
  unfold twoFirst
  split_ifs <;> linarith

theorem two_mean {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) : MeanScore (folded (twoFirst a b x y)) a (x - y) := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro hz j
    by_cases hja : j = a
    · subst j
      rw [two_fold_a hab]
      linarith
    · by_cases hjb : j = b
      · subst j
        rw [two_fold_b hab]
        linarith
      · rw [two_fold_other hja hjb]
        linarith
  · intro hp
    exact two_fold_a hab x y

theorem equal_two_center {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) {x : ℝ} (hx : 0 ≤ x) (j : R) :
    MeanScore (folded (twoFirst a b x x)) j 0 := by
  have hm := two_mean hab hx hx (le_refl x)
  refine ⟨le_refl 0, ?_, ?_⟩
  · intro hz k
    exact hm.2.1 (sub_self x) k
  · intro h
    linarith

theorem study_sqrt_bounds {R : Type*} (s : Study R) :
    0 ≤ s.radius ^ 2 + s.variance ∧
      s.radius ≤ Real.sqrt (s.radius ^ 2 + s.variance) := by
  have hq : 0 ≤ s.radius ^ 2 + s.variance := add_nonneg (sq_nonneg _) s.variance_nonneg
  refine ⟨hq, ?_⟩
  have hs := Real.sqrt_nonneg (s.radius ^ 2 + s.variance)
  have heq := Real.sq_sqrt hq
  nlinarith [s.radius_nonneg, s.variance_nonneg]

theorem lower_le_upper {R : Type*} [DecidableEq R] (s : Study R) (j : R) :
    lowerScore s j ≤ upperScore s j := by
  unfold lowerScore upperScore
  split_ifs
  · exact le_refl _
  · have h := (study_sqrt_bounds s).2
    linarith

/-- Every value in the one-study folded-score interval is attained, with
the exact reported intrinsic mean and variance. The third ray is essential. -/
theorem attain_one_study_score_sparse {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (s : Study R) (j : R) (f : ℝ)
    (hl : lowerScore s j ≤ f) (hu : f ≤ upperScore s j) :
    ∃ m : Moments R, Compatible s m ∧ folded m.first j = f ∧ TwoSupported m := by
  let Q := s.radius ^ 2 + s.variance
  have hQ : 0 ≤ Q := (study_sqrt_bounds s).1
  have hsQ : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have hspos := Real.sqrt_nonneg Q
  by_cases active : 0 < s.radius ∧ s.ray = j
  · have hf : f = s.radius := by
      have h1 : f ≤ s.radius := by simpa [upperScore, active] using hu
      have h2 : s.radius ≤ f := by simpa [lowerScore, active] using hl
      exact le_antisymm h1 h2
    rcases third_ray many j j with ⟨b, hbj, _⟩
    rcases two_moments j b s.radius 0 Q s.radius_nonneg (le_refl 0)
      (by dsimp [Q]; nlinarith [s.variance_nonneg])
      (by intro h; linarith [active.1]) with ⟨m, hm, hq⟩
    refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
    · change MeanScore (folded m.first) s.ray s.radius
      rw [hm, active.2]
      simpa using two_mean (Ne.symm hbj) s.radius_nonneg (le_refl 0) s.radius_nonneg
    · rw [hm, two_fold_a (Ne.symm hbj)]
      simpa [hf]
    · exact ⟨j, b, s.radius, 0, hm⟩
  · have hlf : -Real.sqrt Q ≤ f := by simpa [lowerScore, active, Q] using hl
    have huf : f ≤ -s.radius := by simpa [upperScore, active] using hu
    by_cases hr : s.radius = 0
    · have hnon : f ≤ 0 := by simpa [hr] using huf
      by_cases hf : f = 0
      · rcases third_ray many j j with ⟨b, hbj, _⟩
        let x := Real.sqrt Q / 2
        have hx : 0 ≤ x := by dsimp [x]; positivity
        rcases two_moments j b x x Q hx hx
          (by dsimp [x]; nlinarith [hsQ])
          (by intro hz; dsimp [x] at hz; nlinarith [hsQ]) with ⟨m, hm, hq⟩
        refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
        · change MeanScore (folded m.first) s.ray s.radius
          rw [hm, hr]
          exact equal_two_center (Ne.symm hbj) hx s.ray
        · rw [hm, two_fold_a (Ne.symm hbj)]
          simp [hf]
        · exact ⟨j, b, x, x, hm⟩
      · have hfp : f < 0 := lt_of_le_of_ne hnon hf
        rcases two_other_rays many j with ⟨a, b, haj, hbj, hab⟩
        let x := -f / 2
        have hx : 0 ≤ x := by dsimp [x]; linarith
        have hsq : (x + x) ^ 2 ≤ Q := by
          dsimp [x]
          nlinarith [hsQ, hlf]
        rcases two_moments a b x x Q hx hx hsq
          (by intro hz; dsimp [x] at hz; linarith) with ⟨m, hm, hq⟩
        refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
        · change MeanScore (folded m.first) s.ray s.radius
          rw [hm, hr]
          exact equal_two_center hab hx s.ray
        · rw [hm, two_fold_other (Ne.symm haj) (Ne.symm hbj)]
          dsimp [x]
          ring
        · exact ⟨a, b, x, x, hm⟩
    · have hrp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
      have hkj : s.ray ≠ j := by intro h; exact active ⟨hrp, h⟩
      rcases third_ray many s.ray j with ⟨b, hbk, hbj⟩
      let x := (-f + s.radius) / 2
      let y := (-f - s.radius) / 2
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have hyx : y ≤ x := by dsimp [x, y]; linarith
      have hxy : x + y = -f := by dsimp [x, y]; ring
      have hdiff : x - y = s.radius := by dsimp [x, y]; ring
      have hsq : (x + y) ^ 2 ≤ Q := by
        rw [hxy]
        nlinarith [hsQ, hlf]
      rcases two_moments s.ray b x y Q hx hy hsq
        (by intro hz; rw [hxy] at hz; linarith) with ⟨m, hm, hq⟩
      refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
      · change MeanScore (folded m.first) s.ray s.radius
        rw [hm, ← hdiff]
        exact two_mean (Ne.symm hbk) hx hy hyx
      · rw [hm, two_fold_other (Ne.symm hkj) (Ne.symm hbj), hxy]
        ring
      · exact ⟨s.ray, b, x, y, hm⟩

theorem attain_one_study_score {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (s : Study R) (j : R) (f : ℝ)
    (hl : lowerScore s j ≤ f) (hu : f ≤ upperScore s j) :
    ∃ m : Moments R, Compatible s m ∧ folded m.first j = f := by
  rcases attain_one_study_score_sparse many s j f hl hu with ⟨m, hm, hf, _⟩
  exact ⟨m, hm, hf⟩

theorem upper_pool_valid {I R : Type*} [Fintype I] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : I → Study R) :
    ScoreValid (upperPool w s) := by
  intro j k hjk
  have each : ∀ i, upperScore (s i) j + upperScore (s i) k ≤ 0 := by
    intro i
    by_cases hj : 0 < (s i).radius ∧ (s i).ray = j
    · by_cases hk : 0 < (s i).radius ∧ (s i).ray = k
      · exact False.elim (hjk (hj.2.symm.trans hk.2))
      · simp [upperScore, hj, hk, hjk, Ne.symm hjk]
    · by_cases hk : 0 < (s i).radius ∧ (s i).ray = k
      · simp [upperScore, hj, hk, hjk, Ne.symm hjk]
      · simp only [upperScore, ite_eq_right hj, ite_eq_right hk]
        linarith [(s i).radius_nonneg]
  unfold upperPool
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i hi
  have h := mul_nonpos_of_nonneg_of_nonpos (hw i) (each i)
  nlinarith

theorem pooled_lower_le_upper {I R : Type*} [Fintype I] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : I → Study R) (j : R) :
    lowerPool w s j ≤ upperPool w s j := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (lower_le_upper (s i) j) (hw i)

theorem interval_mix {L U t : ℝ} (hL : L ≤ t) (hU : t ≤ U) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * L + θ * U = t := by
  by_cases heq : U = L
  · refine ⟨0, le_refl 0, by norm_num, ?_⟩
    linarith
  · have hd : 0 < U - L := sub_pos.mpr (lt_of_le_of_ne (hL.trans hU) (Ne.symm heq))
    refine ⟨(t - L) / (U - L), div_nonneg (by linarith) (le_of_lt hd), ?_, ?_⟩
    · apply (div_le_iff₀ hd).mpr
      linarith
    · field_simp [ne_of_gt hd]
      ring

theorem attain_pooled_score_sparse {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (t : ℝ)
    (hL : lowerPool w s j ≤ t) (hU : t ≤ upperPool w s j) :
    ∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧
      poolScore w m j = t ∧ ∀ i, TwoSupported (m i) := by
  classical
  rcases interval_mix hL hU with ⟨θ, hθ0, hθ1, hθ⟩
  let f : I → ℝ := fun i => (1 - θ) * lowerScore (s i) j + θ * upperScore (s i) j
  have hlo : ∀ i, lowerScore (s i) j ≤ f i := by
    intro i
    have hp := mul_nonneg hθ0 (sub_nonneg.mpr (lower_le_upper (s i) j))
    dsimp [f]
    nlinarith
  have hhi : ∀ i, f i ≤ upperScore (s i) j := by
    intro i
    have hp := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr (lower_le_upper (s i) j))
    dsimp [f]
    nlinarith
  choose m hm hf hs using fun i => attain_one_study_score_sparse many (s i) j (f i) (hlo i) (hhi i)
  refine ⟨m, hm, ?_, hs⟩
  unfold poolScore
  simp_rw [hf]
  calc
    (∑ i, w i * f i) =
        (1 - θ) * lowerPool w s j + θ * upperPool w s j := by
      unfold f lowerPool upperPool
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = t := hθ

theorem attain_pooled_score {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (t : ℝ)
    (hL : lowerPool w s j ≤ t) (hU : t ≤ upperPool w s j) :
    ∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧ poolScore w m j = t := by
  rcases attain_pooled_score_sparse many hw s j t hL hU with ⟨m, hm, hf, _⟩
  exact ⟨m, hm, hf⟩

/-- The complete sharp identification interval on the unique possible ray. -/
theorem sharp_identification_interval {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧ MeanScore (poolScore w m) j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  constructor
  · rintro ⟨m, hm, ht⟩
    have bounds := pooled_score_bounds hw hm j
    by_cases hz : t = 0
    · have hf := ht.2.1 hz j
      refine ⟨max_le (by linarith) (by linarith), ?_⟩
      linarith
    · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have heq := ht.2.2 hp
      exact ⟨max_le ht.1 (by linarith), by linarith⟩
  · rintro ⟨hl, hu⟩
    have ht : 0 ≤ t := le_trans (le_max_left _ _) hl
    have hL : lowerPool w s j ≤ t := le_trans (le_max_right _ _) hl
    rcases attain_pooled_score many hw s j t hL hu with ⟨m, hm, hf⟩
    refine ⟨m, hm, ht, ?_, ?_⟩
    · intro hz k
      by_cases hkj : k = j
      · subst k; linarith
      · have hk := (pooled_score_bounds hw hm k).2
        have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
        linarith
    · intro hp
      exact hf

theorem no_ray_flip {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hm : ∀ i, Compatible (s i) (m i))
    {j k : R} (win : 0 < upperPool w s j) {t : ℝ}
    (ht : MeanScore (poolScore w m) k t) : t = 0 ∨ k = j := by
  by_cases hz : t = 0
  · exact Or.inl hz
  · right
    by_contra hkj
    have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hf := ht.2.2 hp
    have hk := (pooled_score_bounds hw hm k).2
    have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
    linarith

theorem origin_is_identified {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hm : ∀ i, Compatible (s i) (m i))
    (flat : ∀ j, upperPool w s j ≤ 0) (j : R) :
    MeanScore (poolScore w m) j 0 := by
  refine ⟨le_refl 0, ?_, ?_⟩
  · intro hz k
    exact le_trans (pooled_score_bounds hw hm k).2 (flat k)
  · intro h
    linarith

end

end UncertaintyPooling
