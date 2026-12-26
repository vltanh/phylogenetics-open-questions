module
public import SiteFilter.Defs
@[expose] public noncomputable section
namespace SiteFilter
open Finset


variable {S : Type} [Fintype S]
variable [DecidableEq S] in
def pairTerm (π : S → ℝ) (i j : S) : ℝ :=
  if i = j then 0 else (π i)^2 * π j

lemma freq_le_one (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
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

lemma pair_le_one (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) {i j : S} (h : i ≠ j) : π i + π j ≤ 1 := by
  calc
    π i + π j = ∑ k ∈ ({i,j} : Finset S), π k := by simp [h]
    _ ≤ ∑ k, π k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn k)
    _ = 1 := hs

lemma pair_sum (π : S → ℝ) (hs : ∑ i, π i = 1) (i : S) :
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

theorem compatible_wrong_pairs {c : Cuts} :
    (firstCompatible c = true → !(sameBlock c 0 2 && sameBlock c 1 3) = true) ∧
    (secondCompatible c = true → !(sameBlock c 0 3 && sameBlock c 1 2) = true) := by
  have h : ∀ d : Cuts,
      (firstCompatible d = true → !(sameBlock d 0 2 && sameBlock d 1 3) = true) ∧
      (secondCompatible d = true → !(sameBlock d 0 3 && sameBlock d 1 2) = true) := by
    decide +kernel
  exact h c

theorem cut_classification (c : Cuts) :
    (threeBlockCount c, fourBlockCount c) = (0, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (1, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (0, 2) := by
  have h : ∀ d : Cuts, (threeBlockCount d, fourBlockCount d) = (0, 0) ∨
      (threeBlockCount d, fourBlockCount d) = (1, 0) ∨
      (threeBlockCount d, fourBlockCount d) = (0, 2) := by
    decide +kernel
  exact h c

theorem conditional_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (c : Cuts) :
    conditionalWrong π c ≤ bound π := by
  rcases cut_classification c with h | h | h
  all_goals
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [conditionalWrong, h₁, h₂]
    norm_num
  · exact bound_nonneg π hn hs
  · exact singleton_wrong_le_bound π hn hs

theorem boundary_wrong_mass {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) :
    conditionalWrong π boundaryCuts = bound π := by
  have h₁ : threeBlockCount boundaryCuts = 1 := by decide +kernel
  have h₂ : fourBlockCount boundaryCuts = 0 := by decide +kernel
  rw [conditionalWrong, h₁, h₂]
  norm_num

theorem site_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong π c) ≤ bound π := by
  calc
    _ ≤ ∑ c, w c * bound π :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (conditional_wrong_le π hn hs c) (hw c))
    _ = bound π := by rw [← Finset.sum_mul, total, one_mul]

theorem components (c : Cuts) :
    1 ≤ blocks c ∧
    ((threeBlockCount c = 0 ∧ fourBlockCount c = 0) ∨ 3 ≤ blocks c) := by
  have h : ∀ d : Cuts, 1 ≤ blocks d ∧
      ((threeBlockCount d = 0 ∧ fourBlockCount d = 0) ∨ 3 ≤ blocks d) := by
    decide +kernel
  exact h c

end SiteFilter
