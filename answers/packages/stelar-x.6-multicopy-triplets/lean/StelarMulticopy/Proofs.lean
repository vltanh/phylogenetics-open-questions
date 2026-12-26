module

public import StelarMulticopy.Defs

public section

open scoped BigOperators

namespace StelarMulticopy

private theorem sum_erase_sub {S : Type} [DecidableEq S] (xs : Finset S)
    {i : S} (hi : i ∈ xs) (f : S → ℝ) :
    (∑ j ∈ xs.erase i, f j) = (∑ j ∈ xs, f j) - f i :=
  eq_sub_of_add_eq (Finset.sum_erase_add _ _ hi)

private theorem distinct_pair_sum {S : Type} [DecidableEq S] (xs : Finset S)
    (b d : S → ℝ) :
    (∑ j ∈ xs, ∑ l ∈ xs.erase j, b j * d l) =
      (∑ j ∈ xs, b j) * (∑ j ∈ xs, d j) - ∑ j ∈ xs, b j * d j := by
  calc
    (∑ j ∈ xs, ∑ l ∈ xs.erase j, b j * d l) =
        ∑ j ∈ xs, b j * ((∑ l ∈ xs, d l) - d j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, sum_erase_sub xs hj d]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem different_species_pair_mass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) :
    pairMass species mass = (∑ s ∈ species, ∑ t ∈ species.erase s, mass s * mass t) / 2 := by
  rw [distinct_pair_sum, pairMass]
  simp only [pow_two]

theorem different_arms_outside_pair_arm {I : Type} [DecidableEq I]
    (arms : Finset I) {i : I} (hi : i ∈ arms) (b d : I → ℝ)
    (hOutgroup : (∑ j ∈ arms, d j) = 1) :
    differentArmMass arms i b d =
      ((∑ j ∈ arms, b j) - b i) * (1 - d i) -
        (∑ j ∈ arms.erase i, b j * d j) := by
  unfold differentArmMass
  rw [distinct_pair_sum, sum_erase_sub arms hi b, sum_erase_sub arms hi d, hOutgroup]

theorem weighted_two_branchpoint_count {W V : Type} [Fintype W] [Fintype V]
    (probability matched : W → ℝ) (contributes : W → V → ℝ)
    (incidence : ∀ w, (∑ v, contributes w v) = 2 * matched w) :
    (∑ v, ∑ w, probability w * contributes w v) / 2 =
      ∑ w, probability w * matched w := by
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, incidence]
  ring

theorem modal_orientation_sum {Q O : Type} [Fintype Q]
    (support : Q → O → ℝ) (truth candidate : Q → O)
    (modes : ∀ q, ∀ o, o ≠ truth q → support q o < support q (truth q))
    (disagree : ∃ q, candidate q ≠ truth q) :
    (∑ q, support q (candidate q)) < ∑ q, support q (truth q) := by
  apply Finset.sum_lt_sum
  · intro q _
    by_cases equal : candidate q = truth q
    · rw [equal]
    · exact (modes q (candidate q) equal).le
  · obtain ⟨q, hq⟩ := disagree
    exact ⟨q, Finset.mem_univ q, modes q (candidate q) hq⟩

end StelarMulticopy
