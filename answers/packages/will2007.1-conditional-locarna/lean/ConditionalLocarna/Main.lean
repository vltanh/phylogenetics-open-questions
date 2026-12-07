module

public import ConditionalLocarna.Defs

@[expose] public section

open scoped BigOperators

namespace ConditionalLocarna

noncomputable section

private theorem log_perturbation (c x y : ℝ) (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hxpos := hc.trans_le hx
  have hypos := hc.trans_le hy
  have ordered (u v : ℝ) (hu : 0 < u) (hv : c ≤ v) (huv : v ≤ u) :
      Real.log u - Real.log v ≤ (u - v) / c := by
    have hvpos := hc.trans_le hv
    calc
      Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu.ne' hvpos.ne').symm
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hvpos)
      _ = (u - v) / v := by rw [sub_div, div_self hvpos.ne']
      _ ≤ (u - v) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hc hv
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hypos h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered x y hxpos hy h
  · rw [abs_sub_comm (Real.log x) (Real.log y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hxpos h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered y x hypos hx h

private theorem grouped_markovMass {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (mu : A → ℝ) (trans : A → A → ℝ) (w : Fin (n + 1) → A) :
    markovMass mu trans w =
      mu (w 0) * ∏ ab : A × A, (trans ab.1 ab.2) ^ transitionCount w ab.1 ab.2 := by
  classical
  unfold markovMass
  congr 1
  rw [← Finset.prod_fiberwise' (s := Finset.univ)
    (fun i : Fin n => (w i.castSucc, w i.succ)) (fun ab => trans ab.1 ab.2)]
  simp [transitionCount, Prod.ext_iff]


theorem arc_perturbation (c p p' z z' : ℝ)
    (hc : 0 < c) (hp : c ≤ p) (hp1 : p ≤ 1)
    (hp' : c ≤ p') (_hp1' : p' ≤ 1) (_hz : 0 ≤ z) (hz' : 0 ≤ z') :
    |arcWeight z p - arcWeight z' p'| ≤
      |Real.log c| * |z - z'| + (max z z' / c) * |p - p'| := by
  have hc1 := hp.trans hp1
  have hlog : |Real.log p| ≤ |Real.log c| := by
    rw [abs_of_nonpos (Real.log_nonpos (hc.trans_le hp).le hp1),
      abs_of_nonpos (Real.log_nonpos hc.le hc1)]
    exact neg_le_neg (Real.log_le_log hc hp)
  have hadd : arcWeight z p - arcWeight z' p' =
      Real.log p * (z - z') + z' * (Real.log p - Real.log p') := by
    unfold arcWeight
    ring
  rw [hadd]
  calc
    |Real.log p * (z - z') + z' * (Real.log p - Real.log p')| ≤
        |Real.log p| * |z - z'| + z' * |Real.log p - Real.log p'| := by
      simpa [abs_mul, abs_of_nonneg hz'] using
        abs_add_le (Real.log p * (z - z')) (z' * (Real.log p - Real.log p'))
    _ ≤ |Real.log c| * |z - z'| + (max z z' / c) * |p - p'| := by
      apply add_le_add (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
      calc
        z' * |Real.log p - Real.log p'| ≤ z' * (|p - p'| / c) :=
          mul_le_mul_of_nonneg_left (log_perturbation c p p' hc hp hp') hz'
        _ ≤ max z z' * (|p - p'| / c) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (abs_nonneg _) hc.le)
        _ = (max z z' / c) * |p - p'| := by ring

theorem optimal_score_perturbation {C : Type*} [Fintype C] [Nonempty C]
    (s s' : C → ℝ) (delta : ℝ) (h : ∀ c, |s c - s' c| ≤ delta) :
    |optimalScore s - optimalScore s'| ≤ delta := by
  classical
  have hs (c : C) : s c ≤ optimalScore s := Finset.le_sup' s (Finset.mem_univ c)
  have hs' (c : C) : s' c ≤ optimalScore s' := Finset.le_sup' s' (Finset.mem_univ c)
  have left : optimalScore s ≤ optimalScore s' + delta := by
    apply Finset.sup'_le
    intro c _
    linarith [(abs_le.mp (h c)).2, hs' c]
  have right : optimalScore s' ≤ optimalScore s + delta := by
    apply Finset.sup'_le
    intro c _
    linarith [(abs_le.mp (h c)).1, hs c]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clipped_distance_perturbation (q q' s s' delta : ℝ)
    (hq : |q - q'| ≤ delta) (hs : |s - s'| ≤ delta) :
    |clipped q s - clipped q' s'| ≤ 2 * delta := by
  unfold clipped
  rw [abs_le] at *
  rcases hq with ⟨hqlo, hqhi⟩
  rcases hs with ⟨hslo, hshi⟩
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem update_distance_perturbation (x x' y y' delta : ℝ)
    (hx : |x - x'| ≤ 2 * delta) (hy : |y - y'| ≤ 2 * delta) :
    |updateDistance x y - updateDistance x' y'| ≤ 2 * delta := by
  unfold updateDistance
  rw [abs_le] at *
  constructor <;> linarith

theorem margin_preserves_merge (chosen other chosen' other' delta : ℝ)
    (hchosen : |chosen - chosen'| ≤ 2 * delta)
    (hother : |other - other'| ≤ 2 * delta)
    (hmargin : 4 * delta < other - chosen) :
    chosen' < other' := by
  have h₁ := abs_le.mp hchosen
  have h₂ := abs_le.mp hother
  linarith

theorem clipped_zero_pattern {I : Type*} (s s' : I → ℝ)
    (high : I → Bool) (k : I) (delta : ℝ)
    (hk : high k = true)
    (hbest : ∀ i, high i = true → s' k ≤ s' i)
    (hsep : ∀ i j, high i = false → high j = true → 2 * delta < s j - s i)
    (hclose : ∀ i, |s i - s' i| ≤ delta) (i : I) :
    clipped (s' k) (s' i) = 0 ↔ high i = true := by
  unfold clipped
  constructor
  · intro hz
    have hle : s' k - s' i ≤ 0 := hz ▸ le_max_right 0 (s' k - s' i)
    cases h : high i
    · have hsep' := hsep i k h hk
      have hi' := (abs_le.mp (hclose i)).1
      have hk' := (abs_le.mp (hclose k)).2
      linarith
    · rfl
  · intro h
    exact max_eq_left (sub_nonpos.mpr (hbest i h))

theorem profile_is_uniform {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (mu : A → ℝ) (trans : A → A → ℝ) (w u : Fin (n + 1) → A)
    (hmember : u ∈ typeClass w) (hmass : 0 < markovMass mu trans w) :
    markovMass mu trans u / (∑ v ∈ typeClass w, markovMass mu trans v) =
      1 / ((typeClass w).card : ℝ) := by
  classical
  have same (v : Fin (n + 1) → A) (hv : v ∈ typeClass w) :
      markovMass mu trans v = markovMass mu trans w := by
    have hprofile : v 0 = w 0 ∧ ∀ a b, transitionCount v a b = transitionCount w a b := by
      simpa [typeClass] using hv
    rw [grouped_markovMass, grouped_markovMass, hprofile.1]
    congr 1
    exact Finset.prod_congr rfl (fun ab _ => by rw [hprofile.2])
  have hsum : (∑ v ∈ typeClass w, markovMass mu trans v) =
      ((typeClass w).card : ℝ) * markovMass mu trans w := by
    rw [Finset.sum_congr rfl same]
    simp
  rw [same u hmember, hsum, mul_comm]
  have hcard : ((typeClass w).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨u, hmember⟩).ne'
  field_simp [hmass.ne', hcard]

theorem conservative_rank_count {I : Type*} [Fintype I]
    (s : I → ℝ) (k : ℕ) :
    ((Finset.univ.filter fun i => upperRankAt s (s i) ≤ k).card) ≤ k := by
  classical
  let passing := Finset.univ.filter fun i => upperRankAt s (s i) ≤ k
  change passing.card ≤ k
  by_cases hp : passing.Nonempty
  · obtain ⟨i, hi, hmin⟩ := passing.exists_min_image s hp
    have hip : upperRankAt s (s i) ≤ k := (Finset.mem_filter.mp hi).2
    have hsub : passing ⊆ Finset.univ.filter (fun j => s i ≤ s j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin j hj⟩
    exact (Finset.card_le_card hsub).trans hip
  · simp [Finset.not_nonempty_iff_eq_empty.mp hp]

theorem selected_cluster_rank {I : Type*} [Fintype I]
    (maxima : I → ℝ) (observed : I) (clusterEvidence : ℝ)
    (hselected : clusterEvidence ≤ maxima observed) :
    upperRankAt maxima (maxima observed) ≤ upperRankAt maxima clusterEvidence := by
  classical
  unfold upperRankAt
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi', hle⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi', hselected.trans hle⟩

theorem independent_edge_replay_understates_max (z : ℝ) (hpos : 0 < z) (hlt : z < 1) :
    3 * z - 3 * z^2 + z^3 < 3 * z - 2 * z^2 := by
  nlinarith only [mul_pos (sq_pos_of_pos hpos) (sub_pos.mpr hlt)]

theorem first_true_holm_threshold {n : ℕ}
    (p : Fin n → ℝ) (null : Finset (Fin n)) (i : Fin n) (alpha : ℝ)
    (ha : 0 ≤ alpha) (hi : i ∈ null)
    (hfirst : ∀ j ∈ null, i ≤ j)
    (hrejected : p i ≤ alpha / ((n - i.val : ℕ) : ℝ)) :
    p i ≤ alpha / (null.card : ℝ) := by
  have hsub : null ⊆ Finset.Ici i := fun j hj => Finset.mem_Ici.mpr (hfirst j hj)
  have hcard : null.card ≤ n - i.val := by
    simpa [Fin.card_Ici] using Finset.card_le_card hsub
  have hpos : (0 : ℝ) < null.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  exact hrejected.trans (div_le_div_of_nonneg_left ha hpos (by exact_mod_cast hcard))

theorem confirmed_paths_stay_within_classes {V L : Type*}
    (edge : V → V → Prop) (label : V → L)
    (hvalid : ∀ x y, edge x y → label x = label y) {x y : V}
    (hpath : Relation.ReflTransGen edge x y) :
    label x = label y := by
  induction hpath with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hvalid _ _ h)


/-- An order statistic is characterized by the counts strictly below and at most its value. -/
theorem order_statistic_perturbation {I : Type*} [Fintype I]
    (s s' : I → ℝ) (k : ℕ) (q q' delta : ℝ)
    (hbelow : (Finset.univ.filter fun i => s i < q).card < k)
    (hatMost : k ≤ (Finset.univ.filter fun i => s i ≤ q).card)
    (hbelow' : (Finset.univ.filter fun i => s' i < q').card < k)
    (hatMost' : k ≤ (Finset.univ.filter fun i => s' i ≤ q').card)
    (hclose : ∀ i, |s i - s' i| ≤ delta) :
    |q - q'| ≤ delta := by
  classical
  have upper (u v : I → ℝ) (a b : ℝ)
      (ha : k ≤ (Finset.univ.filter fun i => u i ≤ a).card)
      (hb : (Finset.univ.filter fun i => v i < b).card < k)
      (hδ : ∀ i, v i - u i ≤ delta) : b ≤ a + delta := by
    by_contra! hg
    have hsub : (Finset.univ.filter fun i => u i ≤ a) ⊆
        (Finset.univ.filter fun i => v i < b) := by
      intro i hi
      obtain ⟨hi', hle⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi', by linarith [hδ i]⟩
    exact (not_lt_of_ge (ha.trans (Finset.card_le_card hsub))) hb
  have hq' := upper s s' q q' hatMost hbelow' (fun i => by linarith [(abs_le.mp (hclose i)).1])
  have hq := upper s' s q' q hatMost' hbelow (fun i => (abs_le.mp (hclose i)).2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Among pooled rows, at most k rows have any eligible cluster with adjusted rank at most k. -/
theorem selected_cluster_rank_count {I C : Type*} [Fintype I]
    (maxima : I → ℝ) (eligible : I → C → Prop) (evidence : I → C → ℝ) (k : ℕ)
    (hselected : ∀ i c, eligible i c → evidence i c ≤ maxima i) :
    letI := Classical.propDecidable
    (Finset.univ.filter fun i => ∃ c, eligible i c ∧ upperRankAt maxima (evidence i c) ≤ k).card
      ≤ k := by
  classical
  have hsub : (Finset.univ.filter fun i => ∃ c, eligible i c ∧ upperRankAt maxima (evidence i c) ≤ k)
      ⊆ (Finset.univ.filter fun i => upperRankAt maxima (maxima i) ≤ k) := by
    intro i hi
    obtain ⟨hi', c, hc, hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi', (selected_cluster_rank maxima i _ (hselected i c hc)).trans hr⟩
  exact (Finset.card_le_card hsub).trans (conservative_rank_count maxima k)

end

end ConditionalLocarna
