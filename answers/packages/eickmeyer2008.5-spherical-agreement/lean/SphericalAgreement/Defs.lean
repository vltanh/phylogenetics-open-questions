import Mathlib

set_option autoImplicit false

namespace SphericalAgreement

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

end SphericalAgreement
