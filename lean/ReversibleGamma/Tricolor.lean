module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

open Finset

/-- Distinct labels for the blocks of each partition other than the discrete one. -/
private def labels : Part → Leaf → Fin 3 :=
  ![![0, 0, 0, 0],
    ![0, 0, 1, 2],
    ![0, 1, 0, 2],
    ![0, 1, 1, 2],
    ![0, 2, 1, 0],
    ![0, 1, 2, 1],
    ![0, 2, 1, 1],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, 0, 1, 1],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 1, 0],
    ![0, 1, 1, 1],
    ![0, 0, 0, 0]]

/-- The partition joining just one of the cherries of the split. -/
private def cherry (s : Split) (a : Fin 2) := localPart s (![1, 6] a)

private theorem labels_rep : ∀ i l, labels i (rep i l) = labels i l := by decide

private theorem above : ∀ i j : Part, i ≠ 0 → i < j → ∃ l, labels i l ≠ labels i (rep j l) := by
  decide

private theorem cherry_ne : ∀ s a, (0 : Part) ≠ cherry s a := by decide

private theorem cherry_exclusion : ∀ s a j, j ∉ ({0, cherry s a} : Finset Part) →
    ∃ l, labels (cherry s a) l ≠ labels (cherry s a) (rep j l) := by decide

private theorem split_exclusion : ∀ s j,
    j ∉ ({0, cherry s 0, cherry s 1, displayedPart s} : Finset Part) →
    ∃ l, labels (displayedPart s) l ≠ labels (displayedPart s) (rep j l) := by decide

private theorem split_distinct : ∀ s,
    (0 : Part) ∉ ({cherry s 0, cherry s 1, displayedPart s} : Finset Part) ∧
    cherry s 0 ∉ ({cherry s 1, displayedPart s} : Finset Part) ∧
    cherry s 1 ≠ displayedPart s := by decide

section
variable {S : Type*} [DecidableEq S] (colors : Fin 3 ↪ S) (π : S → ℝ)

private def entry (i j : Part) := colorKernel π j (colors ∘ labels i)

private theorem excluded {i j : Part} (h : ∃ l, labels i l ≠ labels i (rep j l)) :
    entry colors π i j = 0 := by
  obtain ⟨l, hl⟩ := h
  have hj : rep j l ≠ l := fun e => hl (by rw [e])
  unfold entry colorKernel
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hj, hl, copied])

private theorem diagonal_pos (hp : ∀ z, 0 < π z) (i : Part) : 0 < entry colors π i i := by
  unfold entry colorKernel
  apply Finset.prod_pos
  intro l _
  simp only [Function.comp_apply, labels_rep, copied, ite_true]
  split <;> first | exact hp _ | norm_num

private theorem cherry_ratio (s : Split) (a : Fin 2) :
    entry colors π (cherry s a) 0 =
      π (colors a.castSucc) * entry colors π (cherry s a) (cherry s a) := by
  cases s <;> fin_cases a <;>
    simp [entry, colorKernel, Fin.prod_univ_four, cherry, localPart, labels, rep, copied] <;>
    ring

private theorem split_ratios (s : Split) :
    let K := entry colors π (displayedPart s)
    K 0 = π (colors 0) * π (colors 1) * K (displayedPart s) ∧
    K (cherry s 0) = π (colors 1) * K (displayedPart s) ∧
    K (cherry s 1) = π (colors 0) * K (displayedPart s) := by
  cases s <;>
    simp [entry, colorKernel, Fin.prod_univ_four, displayedPart, cherry, localPart, labels, rep,
      copied, mul_comm, mul_left_comm]

private theorem cherry_difference (hp : ∀ z, 0 < π z) (δ : Part → ℝ)
    (eq : ∀ i, ∑ j, δ j * entry colors π i j = 0)
    (s : Split) (a : Fin 2) :
    δ (cherry s a) = -(π (colors a.castSucc) * δ 0) := by
  have h : ∑ j ∈ ({0, cherry s a} : Finset Part), δ j * entry colors π (cherry s a) j = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (eq (cherry s a))
    intro j _ hj
    exact mul_eq_zero_of_right _ (excluded colors π (cherry_exclusion s a j hj))
  rw [Finset.sum_pair (cherry_ne s a), cherry_ratio] at h
  apply eq_neg_of_add_eq_zero_left
  apply Or.resolve_right _ (diagonal_pos colors π hp (cherry s a)).ne'
  apply mul_eq_zero.mp
  linear_combination h

private theorem discrete_difference (hp : ∀ z, 0 < π z) (δ : Part → ℝ)
    (eq : ∀ i, ∑ j, δ j * entry colors π i j = 0)
    (s : Split) (hs : δ (displayedPart s) = 0) : δ 0 = 0 := by
  have h : ∑ j ∈ ({0, cherry s 0, cherry s 1, displayedPart s} : Finset Part),
      δ j * entry colors π (displayedPart s) j = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans (eq (displayedPart s))
    intro j _ hj
    exact mul_eq_zero_of_right _ (excluded colors π (split_exclusion s j hj))
  obtain ⟨h₀, h₁, h₂⟩ := split_distinct s
  obtain ⟨r₀, r₁, r₂⟩ := split_ratios colors π s
  rw [Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_pair h₂, hs, zero_mul, add_zero,
    r₀, r₁, r₂] at h
  have e : π (colors 0) * π (colors 1) * δ 0 +
      π (colors 1) * δ (cherry s 0) + π (colors 0) * δ (cherry s 1) = 0 := by
    apply Or.resolve_right _ (diagonal_pos colors π hp (displayedPart s)).ne'
    apply mul_eq_zero.mp
    linear_combination h
  rw [cherry_difference colors π hp δ eq s 0, cherry_difference colors π hp δ eq s 1,
    Fin.castSucc_zero, Fin.castSucc_one] at e
  apply Or.resolve_right _ (mul_pos (hp (colors 0)) (hp (colors 1))).ne'
  apply mul_eq_zero.mp
  linear_combination -e

end

/-- A two-pair partition absent from both quartets allows inversion with three colors.  Paper `lem:color`. -/
theorem tricolor_mixture {S : Type*} [DecidableEq S]
    (colors : Fin 3 ↪ S) (π : S → ℝ) (hp : ∀ x, 0 < π x) (v w : Part → ℝ)
    (missing : ∃ s : Split, v (displayedPart s) = w (displayedPart s))
    (eq : colorMix π v = colorMix π w) : v = w := by
  let δ := fun j => v j - w j
  have h (i : Part) : ∑ j, δ j * entry colors π i j = 0 := by
    simp only [δ, sub_mul, Finset.sum_sub_distrib, entry]
    exact sub_eq_zero.mpr (congrFun eq (colors ∘ labels i))
  obtain ⟨s, hs⟩ := missing
  have h₀ := discrete_difference colors π hp δ h s (sub_eq_zero.mpr hs)
  funext i
  apply sub_eq_zero.mp
  change δ i = 0
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · exact hi ▸ h₀
    have e := h i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
    · exact (mul_eq_zero.mp e).resolve_right (diagonal_pos colors π hp i).ne'
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt, zero_mul]
      · rw [excluded colors π (above i j hi hgt), mul_zero]

end ReversibleGamma
