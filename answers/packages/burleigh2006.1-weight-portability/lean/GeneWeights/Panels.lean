import GeneWeights.Rigidity

namespace GeneWeights
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem pair_score_zero (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 0 = w i*m := by
  simp [score, pairPanel, mul_ite]

@[simp] theorem pair_score_one (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 1 = w j*n := by
  simp [score, pairPanel, mul_ite]

@[simp] theorem pair_score_two (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 2 = 0 := by
  simp [score, pairPanel]

theorem pair_winner_one (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : ι) (m n : ℕ) :
    Winner (score w (pairPanel i j m n)) 1 ↔ (m : ℝ)*w i ≤ n*w j := by
  constructor
  · intro h
    have h0 := h 0
    simpa [mul_comm] using h0
  · intro h t
    fin_cases t
    · simpa [mul_comm] using h
    · exact le_refl _
    · change score w (pairPanel i j m n) 2 ≤ score w (pairPanel i j m n) 1
      simp only [pair_score_two, pair_score_one]
      exact mul_nonneg (hw j) (Nat.cast_nonneg n)

theorem single_winner_one (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    Winner (score w (pairPanel i i 1 0)) 1 ↔ w i=0 := by
  rw [pair_winner_one w hw]
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
  constructor
  · intro h; exact le_antisymm h (hw i)
  · intro h; simp [h]

/-- Portability forces every two-class replication comparison to be preserved. -/
theorem portable_integer_comparisons (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (i j : ι) (m n : ℕ) :
    (m : ℝ)*w i ≤ n*w j ↔
      (m : ℝ)*logWeight (r i) u ≤ n*logWeight (r j) u := by
  rw [← pair_winner_one w hw i j m n,
    hp u hu0 hu1 (pairPanel i j m n) 1,
    likelihood_winner r hr u hu0 hu1 (pairPanel i j m n) 1,
    pair_winner_one _ (fun k => logWeight_nonneg (r k) u (hr k) hu0 hu1)]

/-- Even uninformative locus classes have their weight forced: exactly zero. -/
theorem portable_zero_pattern (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (i : ι) : r i=0 ↔ w i=0 := by
  have he := portable_integer_comparisons w r hw hr hp (1/2)
    (by norm_num) (by norm_num) i i 1 0
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at he
  constructor
  · intro h
    have hle : w i ≤ 0 := he.2 (by simp [h])
    exact le_antisymm hle (hw i)
  · intro h
    have hle : logWeight (r i) (1/2) ≤ 0 := he.1 (by simp [h])
    by_contra hn
    have hp' := logWeight_pos (r i) (1/2)
      (lt_of_le_of_ne (hr i).1 (Ne.symm hn)) (hr i).2 (by norm_num) (by norm_num)
    linarith

theorem portable_positive_pair (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (i j : ι)
    (hi : 0 < r i) (hj : 0 < r j) : r i=r j ∧ w i=w j := by
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
    intro h
    exact (ne_of_gt hi) ((portable_zero_pattern w r hw hr hp i).2 h)))
  have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm (by
    intro h
    exact (ne_of_gt hj) ((portable_zero_pattern w r hw hr hp j).2 h)))
  have hprop : ∀ u : ℝ, 0 < u → u < 1 →
      logWeight (r i) u = (w i/w j)*logWeight (r j) u := by
    intro u hu0 hu1
    have hfi := logWeight_pos (r i) u hi (hr i).2 hu0 hu1
    have hfj := logWeight_pos (r j) u hj (hr j).2 hu0 hu1
    have he := ratios_from_integer_panels (w i) (w j)
      (logWeight (r i) u) (logWeight (r j) u) hwi hwj hfi hfj
      (portable_integer_comparisons w r hw hr hp u hu0 hu1 i j)
    field_simp [ne_of_gt hwj, ne_of_gt hfj] at he ⊢
    nlinarith [he]
  obtain ⟨hrij,hk⟩ := proportional_rigidity (r i) (r j) (w i/w j)
    hi (hr i).2 hj (hr j).2 hprop
  refine ⟨hrij, ?_⟩
  exact (div_eq_one_iff_eq (ne_of_gt hwj)).1 hk

theorem score_smul (w : ι → ℝ) (n : Panel ι) (c : ℝ) (t : Topology) :
    score (fun i => c*w i) n t = c*score w n t := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem winner_pos_scale (v : Topology → ℝ) (c : ℝ) (hc : 0 < c) (t : Topology) :
    Winner (fun j => c*v j) t ↔ Winner v t := by
  unfold Winner
  exact forall_congr' (fun j => mul_le_mul_iff_right₀ hc)

/-- Complete portability characterization, including an empty class set and
zero-reliability classes. Every finite repeated panel is quantified explicitly. -/
theorem portability_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : Qualities r) :
    Portable w r ↔ UniformInformative w r := by
  constructor
  · intro hp
    exact ⟨portable_zero_pattern w r hw hr hp,
      portable_positive_pair w r hw hr hp⟩
  · rintro ⟨hz,heq⟩ u hu0 hu1 n t
    rw [likelihood_winner r hr u hu0 hu1 n t]
    by_cases hex : ∃ i, 0 < r i
    · obtain ⟨i,hi⟩ := hex
      have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
        intro h; exact (ne_of_gt hi) ((hz i).2 h)))
      let c := logWeight (r i) u / w i
      have hc : 0 < c := div_pos
        (logWeight_pos (r i) u hi (hr i).2 hu0 hu1) hwi
      have hfun : (fun j => logWeight (r j) u) = (fun j => c*w j) := by
        funext j
        by_cases hj : r j=0
        · simp [hj,(hz j).1 hj]
        · obtain ⟨hrji,hwji⟩ := heq j i
            (lt_of_le_of_ne (hr j).1 (Ne.symm hj)) hi
          rw [hrji,hwji]
          dsimp [c]
          field_simp [ne_of_gt hwi]
      rw [hfun]
      have hs : score (fun j => c*w j) n = fun j => c*score w n j := by
        funext j
        exact score_smul w n c j
      rw [hs,winner_pos_scale _ c hc]
    · have hrzero : ∀ i, r i=0 := by
        intro i
        apply le_antisymm _ (hr i).1
        exact le_of_not_gt (fun h => hex ⟨i,h⟩)
      have hwzero : ∀ i, w i=0 := fun i => (hz i).1 (hrzero i)
      simp [Winner,score,hrzero,hwzero]

end GeneWeights
