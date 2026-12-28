module
public import StarBias.Laws

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private theorem sum_fin_seven (f : Fin 7 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem cone_gain (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) (X Y : ℝ) :
    weightedCat w X Y - catSuccess 2 X Y =
      (3/2) * (w 3 + w 4 + w 5) * gainA X Y + (w 4/2 + w 5) * gainB X Y ∧
    weightedBal w X Y = balSuccess 2 X Y := by
  have hs : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) = 1 := by
    simpa [Fin.sum_univ_succ] using hw.2
  rcases hc with ⟨h0,h6,hrel⟩
  have hw1 : w 1 = (w 3+w 4+w 5)/2 := by linarith
  have hw2 : w 2 = 1-(3/2)*(w 3+w 4+w 5) := by linarith
  rcases caterpillar_identities X Y with ⟨ha,hb,ht⟩
  have hlow : catSuccess 1 X Y = 3*gainA X Y + 3*catSuccess 2 X Y - 2*catSuccess 3 X Y := by linarith
  have hhigh : catSuccess 5 X Y = catSuccess 3 X Y + gainB X Y := by linarith
  have htie : catSuccess 4 X Y = catSuccess 3 X Y + gainB X Y/2 := by linarith
  rcases balanced_identities X Y with ⟨bm,bt,bs⟩
  have blow : balSuccess 1 X Y = 3*balSuccess 2 X Y - 2*balSuccess 5 X Y := by linarith
  constructor
  · simp only [weightedCat,sum_fin_seven,h0,h6,zero_mul,add_zero,zero_add,
      hlow,htie,hhigh,hw1,hw2]
    ring
  · simp only [weightedBal,sum_fin_seven,h0,h6,zero_mul,add_zero,zero_add,
      blow,bm,bt,hw1,hw2]
    ring

/-- A fixed randomized numbering rule is uniformly non-worse exactly in this polytope.
The quantifier ranges over positive finite branches for both species-tree shapes. -/
theorem dominance_iff (w : Fin 7 → ℝ) (hw : WeightLaw w) :
    DominatesStandard w ↔ Cone w := by
  constructor
  · intro hd
    have hs : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) = 1 := by
      simpa [Fin.sum_univ_succ] using hw.2
    have hzero : 0 ≤ weightedCat w 0 0 - catSuccess 2 0 0 := by
      apply nonneg_at_zero (fun t => weightedCat w t t - catSuccess 2 t t)
      · exact (weightedCat_continuous w id id continuous_id continuous_id).sub
          (cat_continuous 2 id id continuous_id continuous_id)
      · intro t ht0 ht1
        exact sub_nonneg.mpr (hd t t ht0 ht1 ht0 ht1).1
    have hcstar : 0 ≤ weightedCat w 1 1 - catSuccess 2 1 1 := by
      have hh := nonneg_at_zero
        (fun t => weightedCat w (1-t) (1-t) - catSuccess 2 (1-t) (1-t))
        ((weightedCat_continuous w (fun t => 1-t) (fun t => 1-t)
          (by fun_prop) (by fun_prop)).sub
          (cat_continuous 2 (fun t => 1-t) (fun t => 1-t) (by fun_prop) (by fun_prop)))
        (fun t ht0 ht1 => sub_nonneg.mpr
          (hd (1-t) (1-t) (by linarith) (by linarith) (by linarith) (by linarith)).1)
      simpa using hh
    have hbstar : 0 ≤ weightedBal w 1 1 - balSuccess 2 1 1 := by
      have hh := nonneg_at_zero
        (fun t => weightedBal w (1-t) (1-t) - balSuccess 2 (1-t) (1-t))
        ((weightedBal_continuous w (fun t => 1-t) (fun t => 1-t)
          (by fun_prop) (by fun_prop)).sub
          (bal_continuous 2 (fun t => 1-t) (fun t => 1-t) (by fun_prop) (by fun_prop)))
        (fun t ht0 ht1 => sub_nonneg.mpr
          (hd (1-t) (1-t) (by linarith) (by linarith) (by linarith) (by linarith)).2)
      simpa using hh
    simp only [weightedCat,weightedBal,Fin.sum_univ_succ] at hzero hcstar hbstar
    norm_num [cat_risk_formula,bal_risk_formula,catPolynomial,balPolynomial] at hzero hcstar hbstar
    have hw0 := hw.1 0
    have hw6 := hw.1 6
    have hz0 : w 0 = 0 := by linarith
    have hz6 : w 6 = 0 := by linarith
    exact ⟨hz0,hz6,by linarith⟩
  · intro hc X Y hX0 hX1 hY0 hY1
    have hg := cone_gain w hw hc X Y
    have hp := gains_positive X Y hX0 hX1 hY0 hY1
    have w3 := hw.1 3
    have w4 := hw.1 4
    have w5 := hw.1 5
    have hsum : 0 ≤ (3/2) * (w 3+w 4+w 5) * gainA X Y + (w 4/2+w 5)*gainB X Y := by
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg w3 w4) w5)) hp.1.le)
        (mul_nonneg (add_nonneg (div_nonneg w4 (by norm_num)) w5) hp.2.le)
    exact ⟨by linarith [hg.1],by linarith [hg.2]⟩

/-- Explicit convex coordinates for the four-vertex dominance polytope. -/
theorem cone_vertices (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) :
    w 2 + (3/2)*w 3 + (3/2)*w 4 + (3/2)*w 5 = 1 ∧
    (∀ i : Fin 4, 0 ≤ (![w 2,(3/2)*w 3,(3/2)*w 4,(3/2)*w 5] : Fin 4 → ℝ) i) ∧
    (∀ c : Fin 7, w c = w 2 * standardWeights c + (3/2)*w 3 * middleWeights c +
      (3/2)*w 4 * tieWeights c + (3/2)*w 5 * optimalWeights c) := by
  have hs : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) = 1 := by
    simpa [Fin.sum_univ_succ] using hw.2
  rcases hc with ⟨h0,h6,hrel⟩
  constructor
  · linarith
  constructor
  · intro i
    have h2 := hw.1 2
    have h3 := hw.1 3
    have h4 := hw.1 4
    have h5 := hw.1 5
    fin_cases i <;> norm_num <;> positivity
  · intro c
    fin_cases c <;> norm_num [standardWeights,middleWeights,tieWeights,optimalWeights] <;> linarith

theorem optimal_weights_valid : WeightLaw optimalWeights ∧ Cone optimalWeights := by
  constructor
  · constructor
    · intro c; fin_cases c <;> norm_num [optimalWeights]
    · norm_num [optimalWeights,Fin.sum_univ_succ]
  · norm_num [Cone,optimalWeights]

/-- A concrete algorithm: choose a=1/4 with probability 1/3, otherwise a=3/4. -/
theorem randomized_dominance (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    catSuccess 2 X Y < weightedCat optimalWeights X Y ∧
    balSuccess 2 X Y = weightedBal optimalWeights X Y ∧
    weightedCat optimalWeights X Y - catSuccess 2 X Y = gainA X Y + (2/3)*gainB X Y := by
  have hg := cone_gain optimalWeights optimal_weights_valid.1 optimal_weights_valid.2 X Y
  have hp := gains_positive X Y hX0 hX1 hY0 hY1
  norm_num [optimalWeights] at hg
  have he : weightedCat optimalWeights X Y - catSuccess 2 X Y = gainA X Y + (2/3)*gainB X Y := by
    exact hg.1
  exact ⟨by linarith [he, hp.1, hp.2],hg.2.symm,he⟩

/-- The high class strictly improves both intermediate upper classes on every positive
caterpillar while leaving balanced-tree recovery unchanged. -/
theorem high_dominates_intermediate (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    catSuccess 3 X Y < catSuccess 4 X Y ∧ catSuccess 4 X Y < catSuccess 5 X Y ∧
    balSuccess 3 X Y = balSuccess 4 X Y ∧ balSuccess 4 X Y = balSuccess 5 X Y := by
  have hc := caterpillar_identities X Y
  have hb := balanced_identities X Y
  have hp := (gains_positive X Y hX0 hX1 hY0 hY1).2
  constructor
  · linarith [hc.2.1,hc.2.2]
  constructor
  · linarith [hc.2.1,hc.2.2]
  exact ⟨by linarith [hb.1,hb.2.1],hb.2.1⟩

/-- Exact gap from the best uniform dominator to any other uniform dominator. -/
theorem optimal_gap (w : Fin 7 → ℝ) (hw : WeightLaw w) (hc : Cone w) (X Y : ℝ) :
    weightedCat optimalWeights X Y - weightedCat w X Y =
      w 2 * (gainA X Y + (2/3)*gainB X Y) + w 3 * gainB X Y + (w 4/2)*gainB X Y := by
  have hs : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) = 1 := by
    simpa [Fin.sum_univ_succ] using hw.2
  have he := cone_gain w hw hc X Y
  have ho := cone_gain optimalWeights optimal_weights_valid.1 optimal_weights_valid.2 X Y
  norm_num [optimalWeights] at ho
  rcases hc with ⟨h0,h6,hrel⟩
  have h5 : w 5 = (2/3)*(1-w 2)-w 3-w 4 := by linarith
  rw [h5] at he
  have he' : weightedCat w X Y - catSuccess 2 X Y =
      (1-w 2)*gainA X Y + ((2/3)*(1-w 2)-w 3-w 4/2)*gainB X Y := by
    calc
      _ = (3/2) * (w 3+w 4+((2/3)*(1-w 2)-w 3-w 4))*gainA X Y +
          (w 4/2+((2/3)*(1-w 2)-w 3-w 4))*gainB X Y := he.1
      _ = _ := by ring
  have hopt : weightedCat optimalWeights X Y - catSuccess 2 X Y =
      gainA X Y + (2/3)*gainB X Y := ho.1
  calc
    _ = (weightedCat optimalWeights X Y - catSuccess 2 X Y) -
        (weightedCat w X Y - catSuccess 2 X Y) := by ring
    _ = _ := by rw [hopt, he']; ring

/-- Unique optimal class distribution among every fixed randomized numbering rule that
uniformly dominates standard STAR. Equality at one positive caterpillar already forces it. -/
theorem optimal_among_dominators (w : Fin 7 → ℝ) (hw : WeightLaw w)
    (hd : DominatesStandard w) (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) :
    weightedCat w X Y ≤ weightedCat optimalWeights X Y ∧
    (weightedCat w X Y = weightedCat optimalWeights X Y ↔ w = optimalWeights) := by
  have hc := (dominance_iff w hw).mp hd
  have hg := optimal_gap w hw hc X Y
  have hp := gains_positive X Y hX0 hX1 hY0 hY1
  have hp' : 0 < gainA X Y + (2/3)*gainB X Y := by linarith
  have w2 := hw.1 2
  have w3 := hw.1 3
  have w4 := hw.1 4
  have t2 : 0 ≤ w 2*(gainA X Y+(2/3)*gainB X Y) := mul_nonneg w2 hp'.le
  have t3 : 0 ≤ w 3*gainB X Y := mul_nonneg w3 hp.2.le
  have t4 : 0 ≤ (w 4/2)*gainB X Y := mul_nonneg (div_nonneg w4 (by norm_num)) hp.2.le
  constructor
  · linarith
  constructor
  · intro heq
    have hz2 : w 2 = 0 := by
      by_contra hn
      have hh : 0 < w 2 := lt_of_le_of_ne w2 (Ne.symm hn)
      have hpos := mul_pos hh hp'
      linarith
    have hz3 : w 3 = 0 := by
      by_contra hn
      have hh : 0 < w 3 := lt_of_le_of_ne w3 (Ne.symm hn)
      have hpos := mul_pos hh hp.2
      linarith
    have hz4 : w 4 = 0 := by
      by_contra hn
      have hh : 0 < w 4/2 := by have h4 := lt_of_le_of_ne w4 (Ne.symm hn); linarith
      have hpos := mul_pos hh hp.2
      linarith
    have hs : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))) = 1 := by
      simpa [Fin.sum_univ_succ] using hw.2
    rcases hc with ⟨hz0,hz6,hrel⟩
    have hz1 : w 1 = 1/3 := by linarith
    have hz5 : w 5 = 2/3 := by linarith
    funext c
    fin_cases c <;> simp [optimalWeights,hz0,hz1,hz2,hz3,hz4,hz5,hz6]
  · intro heq
    rw [heq]

end StarBias
