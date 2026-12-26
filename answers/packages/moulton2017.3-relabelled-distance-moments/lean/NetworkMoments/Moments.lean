module

public import NetworkMoments.Fibres
public import NetworkMoments.Threshold

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section

theorem average_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℚ) :
    average (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, average (f i) := by
  simp only [average]
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_affine {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℚ) (a b : ℚ) :
    average (fun ω => a + b * f ω) = a + b * average f := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]

theorem variance_eq_second_sub_square {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℚ) : variance f = average (fun ω => (f ω)^2) - (average f)^2 := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [variance, average, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]
  ring

theorem variance_affine {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℚ) (a b : ℚ) :
    variance (fun ω => a + b*f ω) = b^2 * variance f := by
  unfold variance
  rw [average_affine]
  have hp (ω : Ω) : (a + b*f ω - (a + b*average f))^2 =
      b^2 * (f ω-average f)^2 := by ring
  simp_rw [hp]
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem average_first_match (x y : Feature α) :
    average (fun e : Equiv.Perm α => if matching e x y then 1 else 0) =
      firstKernel x y := by
  classical
  by_cases h : x.2 = y.2
  · simpa only [matching, h, true_and, firstKernel, ite_true, membership_match_iff]
      using average_colour_match (membershipColour x.1) (membershipColour y.1)
  · simp [matching, firstKernel, h, average]

theorem average_second_match (x x' y y' : Feature α) :
    average (fun e : Equiv.Perm α =>
      (if matching e x y then 1 else 0) * (if matching e x' y' then 1 else 0)) =
      secondKernel x x' y y' := by
  classical
  by_cases hk : x.2 = y.2
  · by_cases hk' : x'.2 = y'.2
    · have hp (e : Equiv.Perm α) :
          (if matching e x y then (1:ℚ) else 0) *
              (if matching e x' y' then 1 else 0) =
          if x.1 = y.1.map e.toEmbedding ∧ x'.1 = y'.1.map e.toEmbedding
              then 1 else 0 := by
        simp only [matching, hk, hk', true_and]
        split_ifs <;> simp_all
      simp_rw [hp]
      simpa only [secondKernel, hk, hk', and_self, ite_true, pair_match_iff]
        using average_colour_match (pairColour x.1 x'.1) (pairColour y.1 y'.1)
    · simp [matching, secondKernel, hk', average]
  · simp [matching, secondKernel, hk, average]

theorem mean_overlap (F G : Finset (Feature α)) :
    average (overlap F G) = firstMoment F G := by
  unfold overlap firstMoment
  simp_rw [average_sum, average_first_match]

theorem second_moment_overlap (F G : Finset (Feature α)) :
    average (fun e => (overlap F G e)^2) = secondMoment F G := by
  have h (e : Equiv.Perm α) : (overlap F G e)^2 =
      ∑ x ∈ F, ∑ x' ∈ F, ∑ y ∈ G, ∑ y' ∈ G,
        (if matching e x y then (1 : ℚ) else 0) *
          (if matching e x' y' then 1 else 0) := by
    rw [overlap, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := G) (t := F)]
  unfold secondMoment
  simp_rw [h, average_sum, average_second_match]

omit [Fintype α] in
theorem distance_affine (F G : Finset (Feature α)) :
    distance F G = fun e => (F.card + G.card : ℚ) + (-2) * overlap F G e := by
  funext e
  unfold distance
  ring

/-- The exact mean under an actual uniformly chosen leaf permutation. -/
theorem mean_distance (F G : Finset (Feature α)) :
    average (distance F G) = F.card + G.card - 2 * firstMoment F G := by
  rw [distance_affine, average_affine, mean_overlap]
  ring

/-- The exact variance, including all dependencies between cluster matches. -/
theorem variance_distance (F G : Finset (Feature α)) :
    variance (distance F G) = 4 * (secondMoment F G - (firstMoment F G)^2) := by
  rw [distance_affine, variance_affine, variance_eq_second_sub_square, mean_overlap,
    second_moment_overlap]
  norm_num

end
end NetworkMoments
