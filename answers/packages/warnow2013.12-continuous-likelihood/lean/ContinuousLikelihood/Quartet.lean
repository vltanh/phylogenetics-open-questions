module

public import ContinuousLikelihood.Model
public import ContinuousLikelihood.Determinant

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

private theorem sum_joint {n r : ℕ} (p : Law (Pattern n r)) (a b : Fin n) :
    ∑ i, ∑ j, joint p a b i j = ∑ x, p x := by
  unfold joint
  simp_rw [sum_comm (s := (univ : Finset (Fin r))) (t := (univ : Finset (Pattern n r)))]
  simp [ite_and, sum_ite_irrel]

private theorem joint_probability {n r : ℕ} (p : Law (Pattern n r)) (hp : ProbabilityLaw p)
    (a b : Fin n) : ProbabilityMatrix (joint p a b) := by
  refine ⟨?_, (sum_joint p a b).trans hp.2⟩
  intro i j
  unfold joint
  refine sum_nonneg fun x _ => ?_
  split
  · exact hp.1 x
  · exact le_rfl

/-- Summing out the other leaves does not increase the entrywise error.  Paper `eq:perturb`. -/
theorem pair_perturbation {n r : ℕ} (p q : Law (Pattern n r))
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (a b : Fin n) :
    |mag p a b - mag q a b| ≤ 2 * tv p q := by
  unfold mag
  refine (abs_abs_sub_abs_le _ _).trans <|
    (probability_determinant_lipschitz r _ _ (joint_probability p hp a b)
      (joint_probability q hq a b)).trans ?_
  rw [tv, mul_div_cancel₀ _ (by norm_num), ← sum_joint (fun x => |p x - q x|) a b]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold joint
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases hx : x a = i ∧ x b = j <;> simp [hx]

/-- A cross factorization gives equality of the determinant products even at singular matrices.  Paper `eq:cross`. -/
theorem cross_identity {n r : ℕ} (q : Law (Pattern n r)) (a b c d : Fin n)
    (hc : crosses q a b c d) :
    mag q a b * mag q c d = mag q a d * mag q c b := by
  obtain ⟨X, Y, Z, W, M, hab, hcd, had, hcb⟩ := hc
  simp only [mag, hab, hcd, had, hcb, Matrix.det_mul, abs_mul]
  ac_rfl

private theorem mag_comm {n r : ℕ} (p : Law (Pattern n r)) (a b : Fin n) :
    mag p a b = mag p b a := by
  have h : joint p a b = (joint p b a).transpose := by
    ext i j
    simp only [Matrix.transpose_apply, joint, and_comm]
  unfold mag
  rw [h, Matrix.det_transpose]

/-- Dividing by the true arm factors separates the two products on a wrong quartet.  Paper `lem:gap`. -/
theorem quartet_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (a b c d : Fin n) (ht : arms p s u a b c d)
    (hqf : crosses q a b c d ∨ crosses q a b d c) :
    gap s u ≤ tv p q := by
  by_contra! htv
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hab, hcd, hac, had, hbc, hbd⟩ := ht
  let t := (1 + u) / 2
  have htpos : 0 < t := by unfold t; positivity
  have error (i j : Fin n) {X Y : ℝ} (hX : s ≤ X) (hY : s ≤ Y) :
      |mag p i j - mag q i j| < (1 - u) / 2 * (X * Y) := by
    calc
      _ ≤ 2 * tv p q := pair_perturbation p q hp hq i j
      _ < 2 * gap s u := mul_lt_mul_of_pos_left htv (by norm_num)
      _ = (1 - u) / 2 * (s * s) := by unfold gap; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hX hY hs.le (hs.le.trans hX))
        (div_nonneg (sub_nonneg.mpr hu1.le) (by norm_num))
  have lower (i j : Fin n) {X Y : ℝ} (hX : s ≤ X) (hY : s ≤ Y)
      (h : mag p i j = X * Y) : t * (X * Y) < mag q i j := by
    unfold t
    linarith only [h, (abs_sub_lt_iff.mp (error i j hX hY)).1]
  have upper (i j : Fin n) {X Y : ℝ} (hX : s ≤ X) (hY : s ≤ Y)
      (h : mag p i j ≤ u * (X * Y)) : mag q i j < t * (X * Y) := by
    unfold t
    linarith only [h, (abs_sub_lt_iff.mp (error i j hX hY)).2]
  have big : t ^ 2 * (A * B) * (C * D) < mag q a b * mag q c d := by
    calc
      _ = t * (A * B) * (t * (C * D)) := by ring
      _ < _ := mul_lt_mul (lower a b hA hB hab) (lower c d hC hD hcd).le
        (mul_pos htpos (mul_pos (hs.trans_le hC) (hs.trans_le hD))) (abs_nonneg _)
  apply not_le_of_gt big
  rcases hqf with hc | hc
  · rw [cross_identity q a b c d hc, mag_comm q c b]
    calc
      _ ≤ t * (A * D) * (t * (B * C)) :=
        mul_le_mul (upper a d hA hD had).le (upper b c hB hC hbc).le (abs_nonneg _)
          (mul_nonneg htpos.le (mul_nonneg (hs.le.trans hA) (hs.le.trans hD)))
      _ = _ := by ring
  · rw [mag_comm q c d, cross_identity q a b d c hc, mag_comm q d b]
    calc
      _ ≤ t * (A * C) * (t * (B * D)) :=
        mul_le_mul (upper a c hA hC hac).le (upper b d hB hD hbd).le (abs_nonneg _)
          (mul_nonneg htpos.le (mul_nonneg (hs.le.trans hA) (hs.le.trans hC)))
      _ = _ := by ring

end ContinuousLikelihood
