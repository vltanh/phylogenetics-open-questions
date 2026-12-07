module

public import MultiCopyMetric.Defs

public section

open scoped BigOperators

namespace MultiCopyMetric

private theorem sum_erase_sub {S : Type} [DecidableEq S] (xs : Finset S)
    {i : S} (hi : i ∈ xs) (f : S → ℝ) :
    (∑ j ∈ xs.erase i, f j) = (∑ j ∈ xs, f j) - f i :=
  eq_sub_of_add_eq (Finset.sum_erase_add _ _ hi)

private theorem distinct_pair_sum {S : Type} [DecidableEq S] (xs : Finset S)
    (r t : S → ℝ) :
    (∑ j ∈ xs, ∑ l ∈ xs.erase j, r j * t l) =
      (∑ j ∈ xs, r j) * (∑ j ∈ xs, t j) - ∑ j ∈ xs, r j * t j := by
  calc
    (∑ j ∈ xs, ∑ l ∈ xs.erase j, r j * t l) =
        ∑ j ∈ xs, r j * ((∑ l ∈ xs, t l) - t j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, sum_erase_sub xs hj t]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem distinct_witness_mass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) :
    let B := ∑ r ∈ species, mass r
    let C := ∑ r ∈ species, mass r ^ 2
    witnessMass species mass = B * ((species.card : ℝ) - 1 - B) + C := by
  dsimp only [witnessMass]
  rw [distinct_pair_sum species mass (fun s => 1 - mass s)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub, pow_two]
  ring

theorem distinct_outside_arm_mass {I : Type} [DecidableEq I]
    (arms : Finset I) {i : I} (hi : i ∈ arms) (r t : I → ℝ)
    (hr : ∑ j ∈ arms, r j = 1) (ht : ∑ j ∈ arms, t j = 1) :
    distinctArmMass arms i r t =
      (1 - r i) * (1 - t i) - (∑ j ∈ arms, r j * t j) + r i * t i := by
  unfold distinctArmMass
  rw [distinct_pair_sum, sum_erase_sub arms hi r, sum_erase_sub arms hi t,
    sum_erase_sub arms hi (fun j => r j * t j), hr, ht]
  ring

theorem weighted_two_branchpoint_identity {W V : Type} [Fintype W] [Fintype V]
    (weight count : W → ℝ) (atNode : W → V → ℝ)
    (incidence : ∀ w, ∑ v, atNode w v = 2 * count w) :
    (∑ v, ∑ w, weight w * atNode w v) / 2 = ∑ w, weight w * count w := by
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, incidence]
  ring

theorem half_edges_sum_to_local_separation (a b c : ℝ) :
    halfEdge a b c + halfEdge b a c = c * (a + b - 2) / 2 := by
  unfold halfEdge
  ring

end MultiCopyMetric
