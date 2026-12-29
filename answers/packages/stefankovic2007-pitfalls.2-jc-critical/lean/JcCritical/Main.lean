module

public import JcCritical.Defs

@[expose] public section

set_option autoImplicit false

namespace JcCritical

theorem jc_row_sum (p : ℝ) (a : State) : ∑ b, jc p a b = 1 := by
  calc
    (∑ b, jc p a b) = ∑ b : State, (p + if b = a then 1-4*p else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = a
      · subst b
        simp [jc]
        ring
      · simp [jc, h, Ne.symm h]
    _ = 1 := by simp [Finset.sum_add_distrib]

theorem tree_law_total (i : Topology) (p : Leaf → ℝ) (a : ℝ) :
    ∑ y, treeLaw i p a y = 1 := by
  classical
  have sumLeaves (u v : State) :
      (∑ y : Pattern, ∏ j : Leaf, jc (p j) (rootState i u v j) (y j)) = 1 := by
    simpa [jc_row_sum] using
      (Finset.sum_prod_piFinset (Finset.univ : Finset State)
        (fun j : Leaf => jc (p j) (rootState i u v j)))
  unfold treeLaw
  rw [← Finset.sum_div, Finset.sum_comm]
  calc
    (∑ u : State, ∑ y : Pattern, ∑ v : State,
      jc a u v * ∏ j : Leaf, jc (p j) (rootState i u v j) (y j)) / 4
        = (∑ u : State, ∑ v : State, jc a u v) / 4 := by
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          rw [← Finset.mul_sum, sumLeaves, mul_one]
    _ = 1 := by norm_num [jc_row_sum]

theorem invariant_separation (f z alpha : ℝ) (hz : 0 ≤ z) (hSmall : 32*z ≤ f^2)
    (ha : 0 ≤ alpha) (haMax : alpha ≤ 1/4) :
    let A := f^2-16*z
    let B := f^2+16*z
    let t := 1-4*alpha
    f^4*alpha ≤ A^2*(1-t^2) ∧
      f^4*alpha-64*f^2*z ≤ A^2-t^2*B^2 := by
  let A := f^2-16*z
  let B := f^2+16*z
  let t := 1-4*alpha
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have htSq : t^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have htGap : 4*alpha ≤ 1-t^2 := by
    dsimp [t]
    nlinarith [mul_nonneg ha (show 0 ≤ 1-4*alpha by linarith)]
  have hA : f^2/2 ≤ A := by dsimp [A]; linarith
  have hASq : (f^2/2)^2 ≤ A^2 := by
    have hf : 0 ≤ f^2/2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (add_nonneg (hf.trans hA) hf)]
  have hFirst : f^4*alpha ≤ A^2*(1-t^2) := by
    calc
      f^4*alpha = (f^2/2)^2*(4*alpha) := by ring
      _ ≤ A^2*(4*alpha) := mul_le_mul_of_nonneg_right hASq (by positivity)
      _ ≤ A^2*(1-t^2) := mul_le_mul_of_nonneg_left htGap (sq_nonneg A)
  have hLoss : t^2*(B^2-A^2) ≤ 64*f^2*z := by
    have hDiff : B^2-A^2 = 64*f^2*z := by dsimp [A, B]; ring
    rw [hDiff]
    simpa using mul_le_mul_of_nonneg_right htSq
      (show 0 ≤ 64*f^2*z by positivity)
  exact ⟨hFirst, by nlinarith only [hFirst, hLoss]⟩

private theorem square_pos_part_lt {u v : ℝ} (hv : 0 < v) (huv : u < v) :
    (max 0 u)^2 < (max 0 v)^2 := by
  rw [max_eq_right hv.le]
  have hM : max 0 u < v := max_lt hv huv
  nlinarith [mul_pos (sub_pos.mpr hM) (add_pos_of_nonneg_of_pos (le_max_left 0 u) hv)]

theorem normal_profile_order (b o m₁ m₃ beta : ℝ) (hb : 0 < b) (ho : o < 0)
    (hCauchy : -b ≤ o) (hm₁ : m₁ < 0) (hm₃ : -m₁ < m₃) (hbeta : 0 ≤ beta) :
    let root := (m₃-m₁)/(b-o)
    let first := (max 0 (b*beta + m₁))^2 / (2*b)
    let third := (max 0 (o*beta + m₃))^2 / (2*b)
    0 < root ∧ 0 < b*root + m₁ ∧
      (first < third ↔ beta < root) ∧
      (first = third ↔ beta = root) ∧
      (third < first ↔ root < beta) ∧
      (max 0 (o*beta + m₁))^2 / (2*b) < max first third := by
  let root := (m₃-m₁)/(b-o)
  let first (x : ℝ) := b*x + m₁
  let third (x : ℝ) := o*x + m₃
  have hbo : 0 < b-o := by linarith
  have hd : 0 < 2*b := by positivity
  have hRoot : 0 < root := div_pos (by linarith) hbo
  have hMul : root * (b-o) = m₃-m₁ := div_mul_cancel₀ _ hbo.ne'
  have hDiff (x : ℝ) : first x - third x = (b-o) * (x-root) := by
    dsimp only [first, third]
    calc
      b*x + m₁ - (o*x + m₃) = (b-o)*x - (m₃-m₁) := by ring
      _ = _ := by rw [← hMul]; ring
  have hTie : first root = third root := by
    have h := hDiff root
    rw [sub_self, mul_zero] at h
    exact sub_eq_zero.mp h
  have hPositive : 0 < first root := by
    apply (mul_pos_iff_of_pos_right hbo).mp
    calc
      0 < b*m₃ - o*m₁ := by
        have h₁ : o*m₁ ≤ (-b)*m₁ := mul_le_mul_of_nonpos_right hCauchy hm₁.le
        have h₂ : b*(-m₁) < b*m₃ := mul_lt_mul_of_pos_left hm₃ hb
        nlinarith only [h₁, h₂]
      _ = first root * (b-o) := by
        unfold first
        calc
          b*m₃-o*m₁ = b*(m₃-m₁) + m₁*(b-o) := by ring
          _ = _ := by rw [← hMul]; ring
  have hSmall (h : beta < root) :
      (max 0 (first beta))^2 / (2*b) < (max 0 (third beta))^2 / (2*b) := by
    have hv : 0 < third beta := by
      have hMonotone := mul_lt_mul_of_neg_left h ho
      rw [hTie] at hPositive
      unfold third at *
      linarith
    have huv : first beta < third beta := by
      have h := mul_neg_of_pos_of_neg hbo (sub_neg.mpr h)
      rw [← hDiff] at h
      exact sub_neg.mp h
    exact div_lt_div_of_pos_right (square_pos_part_lt hv huv) hd
  have hLarge (h : root < beta) :
      (max 0 (third beta))^2 / (2*b) < (max 0 (first beta))^2 / (2*b) := by
    have hv : 0 < first beta := by
      have hMonotone := mul_lt_mul_of_pos_left h hb
      unfold first at *
      linarith
    have huv : third beta < first beta := by
      have h := mul_pos hbo (sub_pos.mpr h)
      rw [← hDiff] at h
      exact sub_pos.mp h
    exact div_lt_div_of_pos_right (square_pos_part_lt hv huv) hd
  have hEqual (h : beta = root) :
      (max 0 (first beta))^2 / (2*b) = (max 0 (third beta))^2 / (2*b) := by
    rw [h, hTie]
  change 0 < root ∧ 0 < first root ∧ _
  refine ⟨hRoot, hPositive, ⟨?_, hSmall⟩, ⟨?_, hEqual⟩, ⟨?_, hLarge⟩, ?_⟩
  · intro h
    by_contra! hNot
    rcases hNot.eq_or_lt with he | hl
    · exact h.ne (hEqual he.symm)
    · exact (not_lt_of_gt (hLarge hl)) h
  · intro h
    rcases lt_trichotomy beta root with hl | he | hg
    · exact ((hSmall hl).ne h).elim
    · exact he
    · exact ((hLarge hg).ne h.symm).elim
  · intro h
    by_contra! hNot
    rcases hNot.eq_or_lt with he | hl
    · exact h.ne (hEqual he).symm
    · exact (not_lt_of_gt (hSmall hl)) h
  · have hThird : o*beta + m₁ ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg ho.le hbeta]
    rw [max_eq_left hThird, zero_pow (by decide), zero_div]
    rcases le_total root beta with h | h
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      have hp := mul_le_mul_of_nonneg_left h hb.le
      have hh : 0 < first beta := by unfold first at *; linarith
      change 0 < (max 0 (first beta))^2 / (2*b)
      rw [max_eq_right hh.le]
      positivity
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      have hp := mul_le_mul_of_nonpos_left h ho.le
      rw [hTie] at hPositive
      have hh : 0 < third beta := by unfold third at *; linarith
      change 0 < (max 0 (third beta))^2 / (2*b)
      rw [max_eq_right hh.le]
      positivity

theorem leading_contrast (C : ℝ) (hC : inRange C) :
    let r := C / (1 - 3*C)
    0 < normalContrast r ∧ 0 < mixedContrast r ∧
      mixedContrast r / normalContrast r = leadingBeta C := by
  let r := C / (1 - 3*C)
  have hDen : 0 < 1 - 3*C := by linarith [hC.2]
  have hr : 0 < r := div_pos hC.1 hDen
  have hr₁ : r < 1 := (div_lt_iff₀ hDen).2 (by linarith [hC.2])
  have hd : 0 < 1-r := sub_pos.mpr hr₁
  have hDouble : 0 < doubleBase r := by unfold doubleBase; positivity
  have hSingle : 0 < singleBase r := by unfold singleBase; positivity
  have hDoubleDiff : 0 < doubleDifference r := by unfold doubleDifference; positivity
  have hSingleDiff : 0 < singleDifference r := by unfold singleDifference; positivity
  have hNormal : 0 < normalContrast r := by unfold normalContrast; positivity
  have hMixed : 0 < mixedContrast r := by unfold mixedContrast; positivity
  refine ⟨hNormal, hMixed, ?_⟩
  change mixedContrast r / normalContrast r =
    4 * (1+3*r)^4 * (1+11*r+7*r^2+13*r^3) /
      ((1-r)^2*(1+r)*(1+4*r+46*r^2+20*r^3+57*r^4))
  apply (div_eq_iff hNormal.ne').mpr
  have hOne : 0 < 1+3*r := by positivity
  have hp : 0 < 1+4*r+46*r^2+20*r^3+57*r^4 := by positivity
  have hsq : 0 < 1+r^2 := by positivity
  have hplus : 0 < 1+r := by positivity
  have hplus' : 0 < r+1 := by positivity
  unfold normalContrast mixedContrast doubleDifference singleDifference doubleBase singleBase
  field_simp [hOne.ne', hp.ne', hsq.ne', (show r^2+1 ≠ 0 by positivity), hplus.ne', hplus'.ne', hr.ne', hd.ne']
  ring

theorem leading_benchmark : leadingBeta (1/8) = 1792/57 := by
  norm_num [leadingBeta]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem rational_benchmark :
    Benchmark.criticalCoefficients = (1792/57, -73405119954944/43472636937) := by
  decide +kernel

end JcCritical
