import Mathlib

set_option autoImplicit false

namespace SphericalAgreementChallenge

abbrev Dissimilarity (n : ℕ) := Fin n → Fin n → ℝ

def symmetricZero {n : ℕ} (D : Dissimilarity n) : Prop :=
  (∀ i, D i i = 0) ∧ ∀ i j, D i j = D j i

noncomputable def shifted {n : ℕ} (D : Dissimilarity n) (c : Fin n → ℝ) : Dissimilarity n :=
  fun i j => if i = j then 0 else D i j + c i + c j

noncomputable def qScore {n : ℕ} (D : Dissimilarity n) (i j : Fin n) : ℝ :=
  ((n : ℝ) - 2) * D i j - (∑ k, D i k) - (∑ k, D j k)

noncomputable def bmeScore {n : ℕ} (W D : Dissimilarity n) : ℝ :=
  (∑ i, ∑ j, W i j * D i j) / 2

def hasUnitRows {n : ℕ} (W : Dissimilarity n) : Prop := ∀ i, ∑ j, W i j = 1

def collapseLabel {n : ℕ} (z : Fin n) (i : Fin (n+1)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else z

noncomputable def duplicated {n : ℕ}
    (D : Dissimilarity n) (z : Fin n) (M : ℝ) : Dissimilarity (n+1) :=
  fun i j => if i = j then 0 else if collapseLabel z i = collapseLabel z j then -M
    else D (collapseLabel z i) (collapseLabel z j)

noncomputable def reduceDistance {n : ℕ} (D : Dissimilarity (n+1))
    (z : Fin n) : Dissimilarity n :=
  fun i j =>
    if i = j then 0 else if i = z then
      (D z.castSucc j.castSucc + D (Fin.last n) j.castSucc - D z.castSucc (Fin.last n)) / 2
    else if j = z then
      (D z.castSucc i.castSucc + D (Fin.last n) i.castSucc - D z.castSucc (Fin.last n)) / 2
    else D i.castSucc j.castSucc

noncomputable def mismatchData : Dissimilarity 5 := fun i j =>
  let data : Fin 5 → Fin 5 → ℝ :=
    ![![0, 12, 4, 3, 2], ![12, 0, 4, 1, 6], ![4, 4, 0, 12, 9],
      ![3, 1, 12, 0, 3], ![2, 6, 9, 3, 0]]
  data i j

noncomputable def agreementData : Dissimilarity 5 := fun i j =>
  let data : Fin 5 → Fin 5 → ℝ :=
    ![![0, 4, 1, 4, 3], ![4, 0, 4, 2, 3], ![1, 4, 0, 4, 3],
      ![4, 2, 4, 0, 3], ![3, 3, 3, 3, 0]]
  data i j

def fiveCherryPair (C E : Finset (Fin 5)) : Prop :=
  C.card = 2 ∧ E.card = 2 ∧ Disjoint C E

noncomputable def fiveWeights (C E : Finset (Fin 5)) : Dissimilarity 5 :=
  fun i j => if i = j then 0
    else if (i ∈ C ∧ j ∈ C) ∨ (i ∈ E ∧ j ∈ E) then 1/2
    else if i ∉ C ∪ E ∨ j ∉ C ∪ E then 1/4 else 1/8

noncomputable def remainingQuartetScore (D : Dissimilarity 5)
    (u v i j k : Fin 5) : ℝ :=
  2 * D i j + D u k + D v k - D u v

structure Counts where
  resolved : ℕ
  successes : ℕ

noncomputable def delta (n : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * (1 / 2^40 + 16 * (1 / 2^20 + 1 / 2^22))

noncomputable def epsilon (m : ℕ) : ℝ :=
  (Nat.ceil (10^6 * Real.sqrt (10 / (m : ℝ))) : ℝ) / 10^6

noncomputable def confidenceError (n N : ℕ) (c : Counts) : ℝ :=
  epsilon c.resolved + delta n / ((c.resolved : ℝ) / N - epsilon N - delta n)

noncomputable def lower (n N u : ℕ) (c : Counts) : ℝ :=
  (c.successes : ℝ) / (c.resolved + u) - confidenceError n N c

noncomputable def upper (n N u : ℕ) (c : Counts) : ℝ :=
  (c.successes + u : ℝ) / c.resolved + confidenceError n N c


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
