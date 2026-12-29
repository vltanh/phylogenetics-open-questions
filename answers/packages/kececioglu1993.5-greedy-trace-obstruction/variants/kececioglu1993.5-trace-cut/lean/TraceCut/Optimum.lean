module

public import TraceCut.Defs

@[expose] public section
namespace TraceCut

theorem goodsScore_le_total {n : ℕ} (p : Fin n → ℕ) (A : Alignment n) :
    goodsScore p A ≤ total p := by
  apply Finset.sum_le_sum
  intro i hi
  split_ifs <;> omega

theorem both_anchors_exclude_goods {n : ℕ} (A : Alignment n)
    (hl : A.anchorLeftRank = A.bridgeRank)
    (hr : A.anchorRightRank = A.bridgeRank) (i : Fin n) :
    A.leftRank i ≠ A.rightRank i := by
  have h1 := A.left_before_spacer i
  have h2 := A.spacer_before_left_anchor
  have h3 := A.right_anchor_before_spacer
  have h4 := A.spacer_before_right i
  omega

theorem both_anchors_zero_goods {n : ℕ} (p : Fin n → ℕ) (A : Alignment n)
    (hl : A.anchorLeftRank = A.bridgeRank)
    (hr : A.anchorRightRank = A.bridgeRank) :
    goodsScore p A = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp only [ite_eq_right (both_anchors_exclude_goods A hl hr i)]

theorem score_upper_bound {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (A : Alignment n) : score p a b A ≤ optimumFormula p a b := by
  have hg := goodsScore_le_total p A
  have ha : a ≤ max a b := Nat.le_max_left _ _
  have hb : b ≤ max a b := Nat.le_max_right _ _
  have hfirst : a + b ≤ optimumFormula p a b := Nat.le_max_left _ _
  have hsecond : total p + max a b ≤ optimumFormula p a b := Nat.le_max_right _ _
  by_cases hl : A.anchorLeftRank = A.bridgeRank
  · by_cases hr : A.anchorRightRank = A.bridgeRank
    · have hz := both_anchors_zero_goods p A hl hr
      simp only [score, ite_eq_left hl, ite_eq_left hr, hz, zero_add]
      exact hfirst
    · simp only [score, ite_eq_left hl, ite_eq_right hr, add_zero]
      omega
  · by_cases hr : A.anchorRightRank = A.bridgeRank
    · simp only [score, ite_eq_right hl, ite_eq_left hr, add_zero]
      omega
    · simp only [score, ite_eq_right hl, ite_eq_right hr, add_zero]
      omega

theorem greedy_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (greedyAlignment n) = a + b := by
  have h : ∀ i : Fin n,
      (greedyAlignment n).leftRank i ≠ (greedyAlignment n).rightRank i := by
    intro i
    dsimp [greedyAlignment]
    omega
  have hg : goodsScore p (greedyAlignment n) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [ite_eq_right (h i)]
  unfold score
  rw [hg]
  simp [greedyAlignment]

theorem left_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (leftWitness n) = total p + a := by
  simp [score, goodsScore, total, leftWitness]

theorem right_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (rightWitness n) = total p + b := by
  simp [score, goodsScore, total, rightWitness]

/-- An attained optimum, over actual order-preserving column assignments. -/
theorem optimum_exact {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    IsGreatest {m : ℕ | ∃ A : Alignment n, score p a b A = m}
      (optimumFormula p a b) := by
  constructor
  · by_cases h : total p + max a b ≤ a + b
    · refine ⟨greedyAlignment n, ?_⟩
      rw [greedy_score]
      exact (max_eq_left h).symm
    · by_cases hab : a ≤ b
      · refine ⟨rightWitness n, ?_⟩
        rw [right_witness_score]
        simp only [optimumFormula, max_eq_right hab]
        have hh : a + b ≤ total p + b := by
          simp only [max_eq_right hab] at h
          omega
        exact (max_eq_right hh).symm
      · refine ⟨leftWitness n, ?_⟩
        rw [left_witness_score]
        have hba : b ≤ a := by omega
        simp only [optimumFormula, max_eq_left hba]
        have hh : a + b ≤ total p + a := by
          simp only [max_eq_left hba] at h
          omega
        exact (max_eq_right hh).symm
  · intro m hm
    obtain ⟨A, rfl⟩ := hm
    exact score_upper_bound p a b A

theorem unit_total (n : ℕ) : total (fun _ : Fin n => 1) = n := by
  simp [total]

theorem unit_optimum (n : ℕ) :
    optimumFormula (fun _ : Fin n => 1) 2 2 = max 4 (n + 2) := by
  simp [optimumFormula, unit_total]

theorem unit_greedy_score (n : ℕ) :
    score (fun _ : Fin n => 1) 2 2 (greedyAlignment n) = 4 := by
  exact greedy_score _ _ _

/-- For every integer factor, a concrete member defeats that factor.
This implies that no finite real approximation factor exists either.
-/
theorem no_constant_factor (K : ℕ) :
    K * score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  rw [unit_greedy_score, unit_optimum]
  have h : 4 * K + 1 + 2 ≤ max 4 (4 * K + 1 + 2) := Nat.le_max_right _ _
  omega

/-- Reversal and exchange of the two long rows reverse the good weights and
swap the two anchors. The canonical scores in either orientation agree. -/
theorem forward_reverse_scores {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    max (score p a b (greedyAlignment n))
      (score (fun i => p i.rev) b a (greedyAlignment n)) = a + b := by
  rw [greedy_score, greedy_score]
  simp [Nat.add_comm]

theorem no_constant_factor_bidirectional (K : ℕ) :
    K * max
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)))
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1))) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  simpa only [max_self] using no_constant_factor K

end TraceCut
