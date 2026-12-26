import PairedStemOdds.Defs

set_option autoImplicit false

namespace PairedStemOdds

open scoped BigOperators Classical

theorem paired_marginals (P : PairRow) (a : Letter) :
    (∑ b, paired P a b) = 1/4 ∧ (∑ b, paired P b a) = 1/4 := by
  have h : (∑ b, P.π (a + b)) = 1 := by
    rw [← P.normalized]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl
  constructor
  · simp [paired, ← Finset.sum_div, h]
  · simpa [paired, add_comm a, ← Finset.sum_div, h] using (show
      (∑ b, P.π (a+b) / 4) = 1/4 by simp [← Finset.sum_div, h])

theorem tilted_pair_odds (P : PairRow) (g : Letter) :
    Real.exp (y P g) = 4 * P.π g := by
  exact Real.exp_log (by have := P.positive g; positivity)

theorem mean_pair_odds (P : PairRow) :
    (∑ g, Real.exp (y P g)) / 4 = 1 := by
  simp_rw [tilted_pair_odds]
  rw [← Finset.mul_sum, P.normalized]
  norm_num

theorem uniform_word_total (n : ℕ) : uniformWord (fun _ : Word n => True) = 1 := by
  have count : Fintype.card (Word n) = 4^n := by simp [Word, Letter]
  simp [uniformWord, count]

theorem tilted_word_total (P : PairRow) (n : ℕ) : ∑ w : Word n, tiltedMass P w = 1 := by
  classical
  rw [show (∑ w : Word n, tiltedMass P w) = ∏ _i : Fin n, ∑ a, P.π a from
    (Fintype.prod_sum (fun (_ : Fin n) (a : Letter) => P.π a)).symm]
  simp [P.normalized]

theorem whole_walk_tilt (P : PairRow) {n : ℕ} (w : Word n) :
    Real.exp (partialScore P w n) = 4^n * tiltedMass P w := by
  unfold partialScore
  rw [Real.exp_sum, ← Fin.prod_univ_eq_prod_range]
  simp only [wordAt, Fin.isLt, dite_true, tilted_pair_odds, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, tiltedMass]

private theorem p_pos {L : ℕ} (hL : 0 < L) : 0 < p L := by
  unfold p
  positivity

private theorem r_pos {L : ℕ} (hL : 0 < L) : 0 < r L := by
  unfold r
  positivity

private theorem p_lt_one (L : ℕ) : p L < 1 := by
  unfold p
  rw [div_lt_one (by positivity)]
  linarith

private theorem r_lt_one (L : ℕ) : r L < 1 := by
  unfold r
  rw [div_lt_one (by positivity)]
  linarith

private theorem gamma_pos {L : ℕ} (hL : 0 < L) : 0 < gamma L := by
  unfold gamma
  have := sub_pos.mpr (p_lt_one L)
  have := sub_pos.mpr (r_lt_one L)
  have := p_pos hL
  have := r_pos hL
  positivity

private theorem fragment_pos {m : ℕ} (hm : 1 ≤ m) : 0 < fragment m := by
  unfold fragment
  have : 0 < m := hm
  positivity

theorem normalizer_positive {m L : ℕ} (hm : 1 ≤ m) (hL : 5 ≤ L) :
    0 < normalizer m L := by
  have ppositive : 0 < p L := p_pos (by omega)
  have fpositive := fragment_pos hm
  unfold normalizer
  apply Finset.sum_pos'
  · intro j _
    unfold depthWeight
    positivity
  · refine ⟨1, by simpa [depths] using hm, ?_⟩
    have k : (0 : ℝ) < (L - 2 * 1 - 2 : ℕ) := by
      exact_mod_cast (show 0 < L - 2 * 1 - 2 by omega)
    unfold depthWeight
    positivity

theorem collapse_inside (P : PairRow) {m L : ℕ} (x : Word L) (hL : 5 ≤ L) (hm : 1 ≤ m) :
    insideOdds P m x = fragmentSum P m x / (gamma L * normalizer m L) := by
  have nz := (gamma_pos (L := L) (by omega)).ne'
  have norm := (normalizer_positive (m := m) (L := L) hm hL).ne'
  unfold insideOdds fragmentSum
  have rewriteSum :
      (∑ bj ∈ candidates m L, ∑ _ ∈ Finset.range (m - bj.2 + 1), uncollapsedOdds P m x bj) =
        gamma L * ∑ bj ∈ candidates m L, depthWeight m bj.2 * Real.exp (centerScore P x bj.1 bj.2) /
          p L ^ span bj.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro bj _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, uncollapsedOdds, depthWeight]
    ring
  rw [rewriteSum]
  field_simp

theorem reflection_translation (a b z : ℤ) :
    (fun x => 2*b - (2*a - x)) z = z + 2 * (b-a) := by ring

theorem two_reflection_no_return (a b z : ℤ) (distinct : a ≠ b) (n : ℕ) (positive : 0 < n) :
    (fun x => 2*b - (2*a - x))^[n] z ≠ z := by
  have formula (k : ℕ) :
      (fun x => 2*b - (2*a - x))^[k] z = z + k * (2 * (b-a)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one]
      ring
  rw [formula]
  intro same
  have hmul : (n : ℤ) * (2 * (b-a)) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hn | hab
  · exact Nat.ne_of_gt positive (by exact_mod_cast hn)
  · exact distinct (by linarith)

private def forestDecode {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (lower : ∀ i, root i = false → parent i < i) (g : Word n) (i : Fin n) : Letter :=
  if _stop : root i = true then g i else
    g i - forestDecode root parent lower g (parent i)
termination_by i.val
decreasing_by exact lower i (Bool.eq_false_of_not_eq_true _stop)

private theorem forest_decode_left {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (lower : ∀ i, root i = false → parent i < i) (x : Word n) (i : Fin n) :
    forestDecode root parent lower (forestEncode root parent x) i = x i := by
  induction i using (measure (fun i : Fin n => i.val)).wf.induction with
  | h i ih =>
    rw [forestDecode]
    split
    · simp [forestEncode, *]
    · rename_i h
      rw [ih (parent i) (lower i (Bool.eq_false_of_not_eq_true h))]
      simp [forestEncode, h]

private theorem forest_decode_right {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (lower : ∀ i, root i = false → parent i < i) (g : Word n) (i : Fin n) :
    forestEncode root parent (forestDecode root parent lower g) i = g i := by
  unfold forestEncode
  by_cases h : root i = true
  · rw [ite_eq_left h, forestDecode, dite_eq_left h]
  · rw [ite_eq_right h,
      show forestDecode root parent lower g i =
          g i - forestDecode root parent lower g (parent i) from by
        rw [forestDecode, dite_eq_right h]]
    abel

theorem forest_label_distribution {n : ℕ} (root : Fin n → Bool) (parent : Fin n → Fin n)
    (lower : ∀ i, root i = false → parent i < i) (event : Word n → Prop) :
    uniformWord (fun x => event (forestEncode root parent x)) = uniformWord event := by
  classical
  let rearrange : Word n ≃ Word n := {
    toFun := forestEncode root parent
    invFun := forestDecode root parent lower
    left_inv := fun x => funext (forest_decode_left root parent lower x)
    right_inv := fun x => funext (forest_decode_right root parent lower x)
  }
  unfold uniformWord
  congr 1
  exact Fintype.sum_equiv rearrange
    (fun x => if event (forestEncode root parent x) then (1 : ℝ) else 0)
    (fun x => if event x then (1 : ℝ) else 0) fun _ => rfl


private theorem score_le_max (P : PairRow) (g : Letter) : y P g ≤ maxScore P := by
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)

theorem max_score_nonnegative (P : PairRow) : 0 ≤ maxScore P := by
  by_contra! h
  have upper (g : Letter) : Real.exp (y P g) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact (score_le_max P g).trans_lt h
  have total : ∑ g, Real.exp (y P g) < ∑ _ : Letter, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => upper g)
  have mean := mean_pair_odds P
  norm_num [Letter, Fintype.card_prod, Fintype.card_fin] at total
  linarith

theorem center_score_upper (P : PairRow) {L : ℕ} (x : Word L) (b j : ℕ) :
    centerScore P x b j ≤ j * maxScore P := by
  unfold centerScore partialScore
  calc
    _ ≤ ∑ _i ∈ Finset.range j, maxScore P :=
      Finset.sum_le_sum fun _ _ => score_le_max P _
    _ = _ := by simp

private theorem candidate_nonempty {m L : ℕ} (hm : 1 ≤ m) (hL : 5 ≤ L) :
    (candidates m L).Nonempty := by
  refine ⟨(2, 1), ?_⟩
  simp [candidates, depths, feasible, hm, show 2 < L by omega, show 4 < L by omega]

theorem cyk_endpoint_bound (P : PairRow) {m L : ℕ} (x : Word L)
    (hm : 1 ≤ m) (hL : 5 ≤ L) :
    cyk P m x - scoreOffset m L ≤ m * maxScore P - span m * Real.log (p L) := by
  unfold cyk
  rw [add_sub_cancel_left]
  have present := (candidate_nonempty hm hL).to_set
  apply csSup_le (present.image _)
  rintro _ ⟨⟨b,j⟩, hbj, rfl⟩
  have leDepth : j ≤ m := by
    simpa [candidates, depths, feasible] using
      (Finset.mem_filter.mp (Finset.mem_coe.mp hbj)).2.2.1
  have rd : (j : ℝ) ≤ m := by exact_mod_cast leDepth
  have rs : (span j : ℝ) ≤ span m := by
    exact_mod_cast (show span j ≤ span m by unfold span; omega)
  have logNegative := Real.log_nonpos (p_pos (L := L) (by omega)).le (p_lt_one L).le
  have shiftBound := mul_le_mul_of_nonpos_right rs logNegative
  have depthBound := mul_le_mul_of_nonneg_right rd (max_score_nonnegative P)
  linarith [center_score_upper P x b j]

theorem cyk_endpoint_attained (P : PairRow) {m L b : ℕ} (x : Word L)
    (fit : feasible m L b m) (attains : centerScore P x b m = m * maxScore P) :
    cyk P m x - scoreOffset m L = m * maxScore P - span m * Real.log (p L) := by
  have hm := fit.1
  have hL : 5 ≤ L := by unfold feasible at fit; omega
  apply le_antisymm (cyk_endpoint_bound P x hm hL)
  have entry : (b,m) ∈ candidates m L := by
    have bound : b < L := by unfold feasible at fit; omega
    simp [candidates, depths, fit, bound, hm]
  unfold cyk
  rw [add_sub_cancel_left]
  have finite : ((candidates m L : Set (ℕ × ℕ)).image (fun bj =>
      centerScore P x bj.1 bj.2 - span bj.2 * Real.log (p L))).Finite :=
    (candidates m L).finite_toSet.image _
  apply le_csSup finite.bddAbove
  exact ⟨(b,m), by simpa using entry, by simp [attains]⟩


theorem candidate_depth_placement_sum (m L : ℕ) (f : ℕ → ℝ) :
    (∑ bj ∈ candidates m L, f bj.2) =
      ∑ j ∈ depths m, ((L - 2*j - 2 : ℕ) : ℝ) * f j := by
  classical
  unfold candidates
  rw [Finset.sum_filter]
  calc
    _ = ∑ b ∈ Finset.range L, ∑ j ∈ depths m, if feasible m L b j then f j else 0 :=
      Finset.sum_product' (Finset.range L) (depths m) (fun b j => if feasible m L b j then f j else 0)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      have hdepth := Finset.mem_Icc.mp hj
      have positions : (Finset.range L).filter (fun b => feasible m L b j) =
          Finset.Ico (j+1) (L-j-1) := by
        apply Finset.ext
        intro b
        have left : b ∈ ((Finset.range L).filter (fun i => feasible m L i j)) ↔
            b < L ∧ feasible m L b j :=
          Finset.mem_filter.trans (and_congr Finset.mem_range Iff.rfl)
        rw [left, Finset.mem_Ico]
        unfold feasible
        omega
      rw [positions]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      congr 2
      omega

theorem tilted_mean_positive (P : PairRow) : 0 < tiltedMean P := by
  classical
  have input (g : Letter) : 0 < 4 * P.π g := by have := P.positive g; positivity
  have lower (g : Letter) : P.π g - 1/4 ≤ P.π g * y P g := by
    have inequality := Real.log_le_sub_one_of_pos (inv_pos.mpr (input g))
    rw [Real.log_inv] at inequality
    have scale := mul_le_mul_of_nonneg_left inequality (P.positive g).le
    have cancel : P.π g * (4 * P.π g)⁻¹ = 1/4 := by field_simp [(P.positive g).ne']
    unfold y
    nlinarith
  obtain ⟨g, diff⟩ := P.informative
  have inverse : (4 * P.π g)⁻¹ ≠ 1 := by
    intro equal
    have direct := congrArg Inv.inv equal
    simp only [inv_inv, inv_one] at direct
    exact diff (by linarith)
  have strict : P.π g - 1/4 < P.π g * y P g := by
    have inequality := Real.log_lt_sub_one_of_pos (inv_pos.mpr (input g)) inverse
    rw [Real.log_inv] at inequality
    have scale := mul_lt_mul_of_pos_left inequality (P.positive g)
    have cancel : P.π g * (4 * P.π g)⁻¹ = 1/4 := by field_simp [(P.positive g).ne']
    unfold y
    nlinarith
  have bound := Finset.sum_lt_sum (fun g _ => lower g) ⟨g, Finset.mem_univ g, strict⟩
  have left : (∑ g, (P.π g - 1/4)) = 0 := by
    norm_num [Finset.sum_sub_distrib, P.normalized, Letter, Fintype.card_prod, Fintype.card_fin]
  rw [left] at bound
  exact bound

theorem tilted_variance_positive (P : PairRow) : 0 < tiltedVariance P := by
  classical
  have distinct : ∃ g, y P g ≠ tiltedMean P := by
    by_contra! equal
    have identical (g : Letter) : P.π g = Real.exp (tiltedMean P) / 4 := by
      have := congrArg Real.exp (equal g)
      rw [tilted_pair_odds] at this
      linarith
    have total := P.normalized
    simp_rw [identical] at total
    norm_num [Letter, Fintype.card_prod, Fintype.card_fin] at total
    obtain ⟨g, diff⟩ := P.informative
    exact diff (by rw [identical]; linarith)
  obtain ⟨g, gap⟩ := distinct
  unfold tiltedVariance
  apply Finset.sum_pos'
  · intro k _
    have := P.positive k
    positivity
  · exact ⟨g, Finset.mem_univ g, mul_pos (P.positive g) (sq_pos_of_ne_zero (sub_ne_zero.mpr gap))⟩


private theorem conditional_derivation_odds (P : PairRow) {m L : ℕ} (x : Word L)
    (hL : 5 ≤ L) (hm : 1 ≤ m) (bj : ℕ × ℕ) :
    Real.exp (scoreOffset m L + (centerScore P x bj.1 bj.2 -
        span bj.2 * Real.log (p L))) =
      uncollapsedOdds P m x bj / (gamma L * normalizer m L) := by
  have np := normalizer_positive hm hL
  have gp := gamma_pos (L := L) (by omega)
  have pp := p_pos (L := L) (by omega)
  have wp := fragment_pos hm
  unfold scoreOffset uncollapsedOdds
  rw [Real.exp_add, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (div_pos wp np), Real.exp_log pp]
  field_simp [np.ne', gp.ne', pp.ne']

theorem collapse_cyk (P : PairRow) {m L : ℕ} (x : Word L) (hL : 5 ≤ L) (hm : 1 ≤ m) :
    Real.exp (cyk P m x) = fragmentMax P m x / (gamma L * normalizer m L) := by
  let s := fun bj : ℕ × ℕ => centerScore P x bj.1 bj.2 - span bj.2 * Real.log (p L)
  let c : Set (ℕ × ℕ) := candidates m L
  obtain ⟨best, hbest, heq⟩ :=
    ((candidate_nonempty hm hL).to_set.image s).csSup_mem ((candidates m L).finite_toSet.image s)
  have sign : 0 < gamma L * normalizer m L :=
    mul_pos (gamma_pos (L := L) (by omega)) (normalizer_positive hm hL)
  have grand : IsGreatest ((uncollapsedOdds P m x) '' c) (uncollapsedOdds P m x best) := by
    refine ⟨⟨best, hbest, rfl⟩, ?_⟩
    rintro _ ⟨bj, hb, rfl⟩
    have scoreCmp : s bj ≤ s best := heq ▸
      le_csSup ((candidates m L).finite_toSet.image s).bddAbove (Set.mem_image_of_mem s hb)
    have expCmp : Real.exp (scoreOffset m L + s bj) ≤ Real.exp (scoreOffset m L + s best) :=
      Real.exp_le_exp.mpr (add_le_add_right scoreCmp (scoreOffset m L))
    dsimp only [s] at expCmp
    rw [conditional_derivation_odds P x hL hm, conditional_derivation_odds P x hL hm] at expCmp
    exact (div_le_div_iff_of_pos_right sign).mp expCmp
  change Real.exp (scoreOffset m L + sSup (s '' c)) =
    sSup (uncollapsedOdds P m x '' c) / (gamma L * normalizer m L)
  rw [grand.csSup_eq, ← heq]
  exact conditional_derivation_odds P x hL hm best


theorem inside_unit_mean_of_candidate_means (P : PairRow) {m L : ℕ}
    (hL : 5 ≤ L) (hm : 1 ≤ m)
    (hmean : ∀ bj ∈ candidates m L, (∑ x : Word L, Real.exp (centerScore P x bj.1 bj.2) / 4^L) = 1) :
    (∑ x : Word L, insideOdds P m x / 4^L) = 1 := by
  classical
  let weight (j : ℕ) := depthWeight m j / p L ^ span j
  have hpoint (x : Word L) : insideOdds P m x / 4^L =
      (∑ bj ∈ candidates m L, weight bj.2 * (Real.exp (centerScore P x bj.1 bj.2) / 4^L)) /
        normalizer m L := by
    unfold insideOdds
    rw [div_right_comm, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro bj _
    simp only [weight, div_eq_mul_inv]
    ring
  simp_rw [hpoint]
  rw [← Finset.sum_div, Finset.sum_comm]
  have count : ∑ bj ∈ candidates m L,
      ∑ x : Word L, weight bj.2 * (Real.exp (centerScore P x bj.1 bj.2) / 4^L) =
        normalizer m L := by
    have sums :
        (∑ bj ∈ candidates m L, ∑ x : Word L,
            weight bj.2 * (Real.exp (centerScore P x bj.1 bj.2) / 4^L)) =
          ∑ bj ∈ candidates m L, weight bj.2 := by
      apply Finset.sum_congr rfl
      intro bj hb
      rw [← Finset.mul_sum, hmean bj hb, mul_one]
    rw [sums, candidate_depth_placement_sum]
    unfold normalizer
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc]
  rw [count, div_self (normalizer_positive hm hL).ne']


private theorem depth_multiplicity_sum (m : ℕ) :
    (∑ j ∈ depths m, ((m - j + 1 : ℕ) : ℝ)) = (m : ℝ) * (m+1) / 2 := by
  induction m with
  | zero => simp [depths]
  | succ m ih =>
    have endpoints : depths (m+1) = insert (m+1) (depths m) := by
      apply Finset.ext
      intro j
      simp only [depths, Finset.mem_Icc, Finset.mem_insert]
      omega
    have outside : m+1 ∉ depths m := by simp [depths]
    have expand :
        (∑ j ∈ depths m, ((m+1-j+1 : ℕ) : ℝ)) =
          ∑ j ∈ depths m, (((m-j+1 : ℕ) : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have le := (Finset.mem_Icc.mp hj).2
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      congr 1
      omega
    have cardinal : (depths m).card = m := by simp [depths, Nat.card_Icc]
    rw [endpoints, Finset.sum_insert outside, expand, Finset.sum_add_distrib, ih]
    simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, Finset.sum_const,
      cardinal, nsmul_eq_mul, mul_one, Nat.cast_succ]
    ring

theorem depth_weights_total {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ depths m, depthWeight m j) = 1 := by
  unfold depthWeight
  rw [← Finset.mul_sum, depth_multiplicity_sum]
  unfold fragment
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp [hm'.ne', show (m : ℝ) + 1 ≠ 0 by positivity]

end PairedStemOdds
