import SphericalAgreement.Defs

set_option autoImplicit false

namespace SphericalAgreementChallenge

open SphericalAgreement

theorem shift_invariance {n : ℕ} (D W : Dissimilarity n) (c : Fin n → ℝ)
    (hD : symmetricZero D) (hW : symmetricZero W) (hRows : hasUnitRows W) :
    (∀ i j, i ≠ j → qScore (shifted D c) i j = qScore D i j - 2 * ∑ k, c k) ∧
      bmeScore W (shifted D c) = bmeScore W D + ∑ k, c k := by
  sorry

theorem forced_nj_cherry {n : ℕ} (hn : 5 ≤ n)
    (D : Dissimilarity n) (z : Fin n) (hD : symmetricZero D) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ < M →
      ∀ i j : Fin (n+1), i ≠ j →
        ¬ (i = z.castSucc ∧ j = Fin.last n) →
        ¬ (j = z.castSucc ∧ i = Fin.last n) →
        qScore (duplicated D z M) z.castSucc (Fin.last n) <
          qScore (duplicated D z M) i j := by
  sorry

theorem duplicate_reduction {n : ℕ} (D : Dissimilarity n) (z : Fin n) (M : ℝ)
    (hD : symmetricZero D) :
    reduceDistance (duplicated D z M) z = shifted D (fun i => if i = z then M/2 else 0) := by
  sorry

theorem cherry_objective {n : ℕ} (D W : Dissimilarity n) (U : Dissimilarity (n+1))
    (z : Fin n) (M : ℝ) (hD : symmetricZero D) (hW : symmetricZero W)
    (hU : symmetricZero U) (hCherry : U z.castSucc (Fin.last n) = 1/2)
    (hSame : ∀ i j, i ≠ z → j ≠ z → U i.castSucc j.castSucc = W i j)
    (hOther : ∀ i, i ≠ z →
      U z.castSucc i.castSucc + U (Fin.last n) i.castSucc = W z i) :
    bmeScore U (duplicated D z M) = bmeScore W D - M/2 := by
  sorry

theorem five_leaf_bme_witnesses (D : Dissimilarity 5)
    (hD : D = agreementData ∨ D = mismatchData) :
    ∀ C E : Finset (Fin 5), fiveCherryPair C E →
      ¬ (C = {0, 2} ∧ E = {1, 3}) → ¬ (E = {0, 2} ∧ C = {1, 3}) →
      bmeScore (fiveWeights {0, 2} {1, 3}) D < bmeScore (fiveWeights C E) D := by
  sorry

theorem five_leaf_nj_witnesses :
    (∀ i j : Fin 5, i < j → (i, j) ≠ (0, 2) →
      qScore agreementData 0 2 < qScore agreementData i j) ∧
    (∀ i j : Fin 5, i < j → (i, j) ≠ (1, 2) →
      qScore mismatchData 1 2 < qScore mismatchData i j) ∧
    remainingQuartetScore agreementData 0 2 1 3 4 <
      min (remainingQuartetScore agreementData 0 2 1 4 3)
        (remainingQuartetScore agreementData 0 2 3 4 1) ∧
    remainingQuartetScore mismatchData 1 2 0 4 3 <
      min (remainingQuartetScore mismatchData 1 2 0 3 4)
        (remainingQuartetScore mismatchData 1 2 3 4 0) := by
  sorry

theorem conditional_mass_error (pB pExtra qB qExtra d : ℝ)
    (hPos : 0 < pB + pExtra ∧ 0 < qB + qExtra)
    (hNonneg : 0 ≤ qB ∧ 0 ≤ qExtra)
    (hB : |pB - qB| ≤ d) (hExtra : |pExtra - qExtra| ≤ d) :
    |pB / (pB + pExtra) - qB / (qB + qExtra)| ≤ d / (pB + pExtra) := by
  sorry

theorem observed_separations :
    upper 7 120000 67 ⟨66469, 52482⟩ < lower 7 120000 67 ⟨53464, 44091⟩ ∧
    (∀ c : Counts, c ∈ [⟨62283, 44794⟩, ⟨46794, 32754⟩, ⟨11305, 7992⟩] →
      upper 8 180000 159 ⟨59459, 36707⟩ < lower 8 180000 159 c) ∧
    upper 7 120000 26 ⟨48457, 41200⟩ < lower 7 120000 26 ⟨71517, 63856⟩ ∧
    (∀ c : Counts, c ∈ [⟨73474, 59648⟩, ⟨50092, 40156⟩, ⟨24998, 20453⟩] →
      upper 8 180000 72 ⟨31364, 21847⟩ < lower 8 180000 72 c) := by
  sorry

end SphericalAgreementChallenge
