module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace QuartetConfidence

variable {S : Type} [Fintype S]

def bound (π : S → ℝ) : ℝ := ∑ i, (π i)^2 * (1 - π i)

variable [DecidableEq S] in
def pairMass (π : S → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (π i)^2 * (π j)^2

variable [DecidableEq S] in
private def pairTerm (π : S → ℝ) (i j : S) : ℝ :=
  if i = j then 0 else (π i)^2 * π j

private theorem freq_le_one (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) (i : S) : π i ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem bound_nonneg (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : 0 ≤ bound π :=
  Finset.sum_nonneg (fun i _ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (freq_le_one π hn hs i)))

theorem bound_le_quarter (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : bound π ≤ 1/4 := by
  calc
    bound π ≤ ∑ i, π i * (1/4) := by
      apply Finset.sum_le_sum
      intro i _
      have h : π i * (1 - π i) ≤ 1/4 := by nlinarith [sq_nonneg (π i - 1/2)]
      nlinarith [mul_le_mul_of_nonneg_left h (hn i)]
    _ = 1/4 := by rw [← Finset.sum_mul, hs, one_mul]

variable [DecidableEq S]

private theorem pair_le_one (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) {i j : S} (h : i ≠ j) : π i + π j ≤ 1 := by
  calc
    π i + π j = ∑ k ∈ ({i,j} : Finset S), π k := by simp [h]
    _ ≤ ∑ k, π k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn k)
    _ = 1 := hs

private theorem pair_sum (π : S → ℝ) (hs : ∑ i, π i = 1) (i : S) :
    (∑ j, pairTerm π i j) = (π i)^2 * (1 - π i) := by
  have e : ∀ j, pairTerm π i j = (π i)^2 * (π j - if i = j then π i else 0) := by
    intro j
    by_cases h : i = j
    · subst j
      simp [pairTerm]
    · simp [pairTerm, h]
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
  simp

theorem singleton_wrong_le_bound (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : 2 * pairMass π ≤ bound π := by
  calc
    2 * pairMass π =
        ∑ i, ∑ j, (if i = j then 0 else 2 * (π i)^2 * (π j)^2) := by
      unfold pairMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> ring
    _ ≤ ∑ i, ∑ j, (pairTerm π i j + pairTerm π j i) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i = j
      · simp [h, pairTerm]
      · simp only [h, ite_false, pairTerm, Ne.symm h]
        have hi := hn i
        have hj := hn j
        have sumLe := pair_le_one π hn hs h
        have hsq : (π i + π j)^2 ≤ π i + π j := by
          nlinarith [mul_nonneg (add_nonneg hi hj) (sub_nonneg.mpr sumLe)]
        have hm : 4 * π i * π j ≤ π i + π j := by
          nlinarith [sq_nonneg (π i - π j)]
        nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hi hj)]
    _ = ∑ i, ∑ j, pairTerm π i j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      have e : (∑ i, ∑ j, pairTerm π j i) = ∑ i, ∑ j, pairTerm π i j :=
        Finset.sum_comm
      rw [e]
      ring
    _ = bound π := Finset.sum_congr rfl (fun i _ => pair_sum π hs i)

theorem binary_uniform_bound : bound (fun _ : Fin 2 => (1/2 : ℝ)) = 1/4 := by
  norm_num [bound]

theorem four_state_uniform_bound : bound (fun _ : Fin 4 => (1/4 : ℝ)) = 3/16 := by
  norm_num [bound]

end QuartetConfidence
