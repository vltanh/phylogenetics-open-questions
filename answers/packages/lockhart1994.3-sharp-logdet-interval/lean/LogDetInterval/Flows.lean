module

public import LogDetInterval.Defs

@[expose] public section

namespace LogDetInterval

open scoped BigOperators

variable {n : ℕ}

abbrev Flow (n : ℕ) := State n → State n → ℝ

def SymmetricFlow (s : Flow n) : Prop :=
  (∀ i j, s i j = s j i) ∧ (∀ i j, 0 ≤ s i j) ∧ (∀ i, s i i = 0)

noncomputable def pairWeight (p : State n → ℝ) (i j : State n) : ℝ :=
  ((p i)⁻¹ + (p j)⁻¹) / 2

noncomputable def flowLength (p : State n → ℝ) (s : Flow n) : ℝ :=
  ∑ i, ∑ j, pairWeight p i j * s i j

noncomputable def flowCount (s : Flow n) : ℝ :=
  ∑ i, ∑ j, s i j

theorem pairWeight_pos {p : State n → ℝ} (hp : PositiveDistribution p) (i j : State n) :
    0 < pairWeight p i j := by
  unfold pairWeight
  exact div_pos (add_pos (inv_pos.mpr (hp.1 i)) (inv_pos.mpr (hp.1 j))) (by norm_num)

theorem harmonic_mul_pairWeight {p : State n → ℝ} (hp : PositiveDistribution p)
    (i j : State n) : harmonic p i j * pairWeight p i j = 1 := by
  have h : 0 < (p i)⁻¹ + (p j)⁻¹ := add_pos (inv_pos.mpr (hp.1 i)) (inv_pos.mpr (hp.1 j))
  unfold harmonic pairWeight
  set w := (p i)⁻¹ + (p j)⁻¹
  field_simp [h.ne']

theorem harmonic_comm (p : State n → ℝ) (i j : State n) : harmonic p i j = harmonic p j i := by
  simp [harmonic, add_comm]

theorem harmonic_bounds {p : State n → ℝ} {lo hi : ℝ} (extrema : PairExtrema p lo hi)
    {i j : State n} (hne : i ≠ j) : lo ≤ harmonic p i j ∧ harmonic p i j ≤ hi := by
  obtain hij | hji := lt_or_gt_of_ne hne
  · exact extrema.1 i j hij
  · rw [harmonic_comm]
    exact extrema.1 j i hji

theorem flowLength_left (p : State n → ℝ) {s : Flow n} (hs : SymmetricFlow s) :
    flowLength p s = ∑ i, (p i)⁻¹ * ∑ j, s i j := by
  have hcomm : (∑ i, ∑ j, (p j)⁻¹ * s i j) = ∑ i, ∑ j, (p i)⁻¹ * s i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs.1 j i]
  unfold flowLength pairWeight
  simp only [add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div, hcomm,
    ← Finset.mul_sum]
  ring

noncomputable def fromGenerator (p : State n → ℝ) (q : Generator n) : Flow n :=
  fun i j => if i = j then 0 else (p i * q i j + p j * q j i) / 2

theorem fromGenerator_sym {p : State n → ℝ} {q : Generator n} (hp : PositiveDistribution p)
    (hq : StationaryGenerator p q) : SymmetricFlow (fromGenerator p q) := by
  constructor
  · intro i j
    simp [fromGenerator, eq_comm, add_comm]
  constructor
  · intro i j
    by_cases he : i = j
    · simp [fromGenerator, he]
    · exact (by
        simpa [fromGenerator, he] using
          div_nonneg (add_nonneg (mul_nonneg (hp.1 i).le (hq.1 i j he))
            (mul_nonneg (hp.1 j).le (hq.1 j i (Ne.symm he)))) (by norm_num))
  · intro i
    simp [fromGenerator]

theorem fromGenerator_strict {p : State n → ℝ} {q : Generator n} (hp : PositiveDistribution p)
    (hq : PositiveRates q) (i j : State n) (hne : i ≠ j) :
    0 < fromGenerator p q i j := by
  simp only [fromGenerator, if_neg hne]
  exact div_pos (add_pos (mul_pos (hp.1 i) (hq i j hne))
    (mul_pos (hp.1 j) (hq j i hne.symm))) (by norm_num)

private theorem fromGenerator_rows {p : State n → ℝ} {q : Generator n}
    (hq : StationaryGenerator p q) (i : State n) :
    ∑ j, fromGenerator p q i j = -(p i * q i i) := by
  have replace (j : State n) : fromGenerator p q i j =
      (p i * q i j + p j * q j i) / 2 - (if i = j then p i * q i i else 0) := by
    by_cases h : i = j
    · subst j
      simp [fromGenerator]
    · simp [fromGenerator, h]
  simp only [replace, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib, ← Finset.mul_sum, hq.2.1, hq.2.2, mul_zero, zero_add, zero_div]
  simp

theorem fromGenerator_counts {p : State n → ℝ} {q : Generator n} (hp : PositiveDistribution p)
    (hq : StationaryGenerator p q) :
    flowLength p (fromGenerator p q) = determinantLength q ∧
    flowCount (fromGenerator p q) = changeCount p q := by
  constructor
  · rw [flowLength_left p (fromGenerator_sym hp hq)]
    unfold determinantLength
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [fromGenerator_rows hq, mul_neg, ← mul_assoc, inv_mul_cancel₀ (hp.1 i).ne', one_mul]
  · simp [flowCount, changeCount, fromGenerator_rows hq, ← Finset.sum_neg_distrib]

noncomputable def toGenerator (p : State n → ℝ) (s : Flow n) : Generator n :=
  fun i j => s i j / p i - if i = j then (∑ k, s i k) / p i else 0

theorem toGenerator_reversible {p : State n → ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) : Reversible p (toGenerator p s) := by
  intro i j
  by_cases he : i = j
  · subst j
    rfl
  · simp only [toGenerator, if_neg he, if_neg (Ne.symm he), sub_zero, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hp.1 _).ne']
    exact hs.1 i j

theorem toGenerator_stationary {p : State n → ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) : StationaryGenerator p (toGenerator p s) := by
  have hrow (i : State n) : ∑ j, toGenerator p s i j = 0 := by
    simp [toGenerator, Finset.sum_sub_distrib, Finset.sum_div]
  refine ⟨?_, hrow, ?_⟩
  · intro i j h
    simpa [toGenerator, h] using div_nonneg (hs.2.1 i j) (hp.1 i).le
  · intro j
    simp_rw [toGenerator_reversible hp hs _ j, ← Finset.mul_sum, hrow, mul_zero]

theorem toGenerator_strict {p : State n → ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (h : ∀ i j, i ≠ j → 0 < s i j) :
    PositiveRates (toGenerator p s) := by
  intro i j hn
  simpa [toGenerator, hn] using div_pos (h i j hn) (hp.1 i)

theorem toGenerator_counts {p : State n → ℝ} {s : Flow n}
    (hp : PositiveDistribution p) (hs : SymmetricFlow s) :
    determinantLength (toGenerator p s) = flowLength p s ∧
    changeCount p (toGenerator p s) = flowCount s := by
  have hdiag (i : State n) : toGenerator p s i i = -((∑ k, s i k) / p i) := by
    simp [toGenerator, hs.2.2]
  constructor
  · simp [determinantLength, hdiag, flowLength_left p hs, ← Finset.sum_neg_distrib,
      div_eq_inv_mul]
  · simp [changeCount, hdiag, flowCount, ← Finset.sum_neg_distrib, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hp.1 _).ne']

end LogDetInterval
