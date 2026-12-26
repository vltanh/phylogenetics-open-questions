import BookPCA.Projection

noncomputable section
open scoped BigOperators
namespace BookPCA
variable {I K : Type*} [DecidableEq K]

theorem canonical_valid (D : Sample I K) (j k : K) (b s : ℝ) :
    ValidRegime D j k (canonicalRegime D j k b s) b s := by
  unfold ValidRegime
  intro i
  unfold canonicalRegime
  split_ifs with hj hk hr hl
  · rfl
  · rfl
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    constructor <;> linarith

/-- Every closed regime has the same metric formula on its boundary. -/
theorem regime_residual (D : Sample I K) (j k : K) (b s : ℝ) (g : I → Side)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (hg : ValidRegime D j k g b s) (i : I) :
    residual D j k b s i = pieceResidual (D.x i - b) (D.y i) s (g i) := by
  have hv := hg i
  by_cases hj : D.page i = j
  · simp only [ValidRegime, hj, ↓reduceIte] at hv
    simp [residual, hj, hv, pieceResidual]
  · by_cases hk : D.page i = k
    · have hkj : k ≠ j := fun h => hj (hk.trans h)
      simp only [hj, hk, hkj, ↓reduceIte] at hv
      simp [residual, hj, hk, hkj, hv, pieceResidual]
    · simp only [ValidRegime, hj, hk, ↓reduceIte] at hv
      simp only [residual, hj, hk, ↓reduceIte]
      have hsy : 0 ≤ s * D.y i := mul_nonneg hs (hy i)
      have hd := ne_of_gt (denom_pos s)
      cases hgi : g i with
      | plus =>
        simp only [hgi] at hv
        simp [hgi, pieceResidual, foreignResidual, show s * D.y i ≤ D.x i - b by linarith]
      | minus =>
        simp only [hgi] at hv
        by_cases hr : s * D.y i ≤ D.x i - b
        · have hδ : D.x i - b = 0 := by linarith
          have hzero : s * D.y i = 0 := by linarith
          simp [hgi, pieceResidual, foreignResidual, hr, hδ, hzero, neg_sq]
        · simp [hgi, pieceResidual, foreignResidual, hr,
            show D.x i - b ≤ -(s * D.y i) by linarith]
      | middle =>
        simp only [hgi] at hv
        simp only [hgi, pieceResidual, foreignResidual]
        split_ifs with hr hl
        · have hb : D.x i - b = s * D.y i := by linarith [hv.1]
          rw [hb]
          dsimp [denom] at hd ⊢
          field_simp
          <;> ring
        · have hb : D.x i - b = -(s * D.y i) := by linarith [hv.2]
          rw [hb]
          dsimp [denom] at hd ⊢
          field_simp
          <;> ring
        · rfl

-- BEGIN PAGE DEFINITIONS
/-- Compatibility with the two chosen pages is separate from interval inequalities. -/
def PageCompatible (D : Sample I K) (j k : K) (g : I → Side) : Prop :=
  (∀ i, D.page i = j → g i = .minus) ∧
  (∀ i, D.page i ≠ j → D.page i = k → g i = .plus)
-- END PAGE DEFINITIONS

theorem regime_interval [Fintype I] (D : Sample I K) (j k : K) (g : I → Side) (b s : ℝ) :
    ValidRegime D j k g b s ↔ PageCompatible D j k g ∧
      IntervalFeasible (lowerTags D j k g) (upperTags D j k g) (fun t => lineValue D t s) b := by
  classical
  constructor
  · intro hv
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      simpa [ValidRegime, hi] using hv i
    · intro i hj hk
      have hkj : k ≠ j := fun h => hj (hk.trans h)
      simpa [ValidRegime, hj, hk, hkj] using hv i
    · intro t ht
      simp only [lowerTags, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hi := hv t.1
      simp only [ValidRegime, ht.1, ht.2.1, ↓reduceIte] at hi
      rcases ht.2.2 with ⟨hg, hb⟩ | ⟨hg, hb⟩
      · simpa [lineValue, hg, hb, mul_comm] using hi
      · simp only [hg] at hi
        simpa [lineValue, hb, mul_comm] using hi.1
    · intro t ht
      simp only [upperTags, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hi := hv t.1
      simp only [ValidRegime, ht.1, ht.2.1, ↓reduceIte] at hi
      rcases ht.2.2 with ⟨hg, hb⟩ | ⟨hg, hb⟩
      · simp only [hg] at hi
        simpa [lineValue, hb, sub_eq_add_neg, mul_comm] using hi
      · simp only [hg] at hi
        simpa [lineValue, hb, mul_comm] using hi.2
  · rintro ⟨hp, hl, hu⟩ i
    by_cases hj : D.page i = j
    · simpa [ValidRegime, hj] using hp.1 i hj
    · by_cases hk : D.page i = k
      · have hkj : k ≠ j := fun h => hj (hk.trans h)
        simpa [hj, hk, hkj] using hp.2 i hj hk
      · simp only [ValidRegime, hj, hk, ↓reduceIte]
        cases hg : g i with
        | minus =>
          have h := hl (i, true) (by simp [lowerTags, hj, hk, hg])
          simpa [lineValue, mul_comm] using h
        | plus =>
          have h := hu (i, false) (by simp [upperTags, hj, hk, hg])
          simp [lineValue] at h
          linarith
        | middle =>
          have h₁ := hl (i, false) (by simp [lowerTags, hj, hk, hg])
          have h₂ := hu (i, true) (by simp [upperTags, hj, hk, hg])
          exact ⟨by simpa [lineValue, mul_comm] using h₁,
            by simpa [lineValue, mul_comm] using h₂⟩

theorem quadratic_eq_sum [Fintype I] (D : Sample I K) (g : I → Side) (b s : ℝ) :
    quadratic (moments D g) b s = ∑ i, D.weight i * pieceResidual (D.x i - b) (D.y i) s (g i) := by
  have hd := ne_of_gt (denom_pos s)
  unfold quadratic A B C moments
  simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  cases hgi : g i <;> simp [Side.sign, pieceResidual, hgi]
    <;> dsimp [denom] at hd ⊢ <;> field_simp <;> ring

theorem regime_quadratic [Fintype I] (D : Sample I K) (j k : K) (b s : ℝ) (g : I → Side)
    (hy : ∀ i, 0 ≤ D.y i) (hs : 0 ≤ s) (hg : ValidRegime D j k g b s) :
    crossingLoss D j k b s = quadratic (moments D g) b s := by
  rw [quadratic_eq_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (D.weight i * ·) (regime_residual D j k b s g hy hs hg i)

theorem A_positive [Fintype I] (D : Sample I K) (g : I → Side)
    (hw : ∀ i, 0 ≤ D.weight i) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s) :
    0 < A (moments D g) s := by
  have hzero : 0 ≤ ∑ i, if g i = .middle then D.weight i else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> first | exact hw i | exact le_rfl
  have hprod := mul_pos hW (sq_pos_of_pos hs)
  dsimp [A, moments]
  linarith

end BookPCA
end
