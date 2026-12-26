import DiscreteBootstrap.LowScale

noncomputable section
open scoped BigOperators
namespace DiscreteBootstrap

theorem powerSum_replicate (k n : ℕ) (x : ℝ) :
    powerSum k (List.replicate n x) = (n : ℝ) * x ^ k := by
  simp [powerSum, nsmul_eq_mul]

theorem response_three_equal_rivals (n : ℕ) (hn : 0 < n) (p : ℝ) :
    response 3 p (List.replicate n ((1 - p) / n)) =
      p * (1 + p - p ^ 2 - (1 - p) ^ 2 / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnorm : p + powerSum 1 (List.replicate n ((1 - p) / n)) = 1 := by
    rw [powerSum_replicate]
    field_simp [hn0]
    <;> ring
  rw [response_three p _ hnorm, powerSum_replicate]
  unfold moment3
  field_simp [hn0]
  <;> ring

/-- Exact recovery of the number of equally probable rivals, for every positive number of rivals. -/
theorem recover_equal_rival_count (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    (n : ℝ) = p * (1 - p) ^ 2 /
      (p * (1 + p - p ^ 2) - response 3 p (List.replicate n ((1 - p) / n))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [response_three_equal_rivals n hn p]
  have hden : p * (1 + p - p ^ 2) - p * (1 + p - p ^ 2 - (1 - p) ^ 2 / n) =
      p * (1 - p) ^ 2 / n := by ring
  rw [hden]
  field_simp [hp, h1p, hn0]
  <;> ring

/-- The same inversion returns the reciprocal-Simpson effective count for unequal rivals. -/
theorem recover_effective_rival_count (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    p * (1 - p) ^ 2 / (p * (1 + p - p ^ 2) - response 3 p q) =
      (1 - p) ^ 2 / powerSum 2 q := by
  rw [response_three p q hnorm]
  unfold moment3
  have hden : p * (1 + p - p ^ 2) - p * (1 + p - p ^ 2 - powerSum 2 q) =
      p * powerSum 2 q := by ring
  rw [hden, mul_div_mul_left _ _ hp]

/-- The effective competitor number is bounded by the number of supplied rivals. -/
theorem effective_count_upper (p : ℝ) (q : List ℝ)
    (hnorm : p + powerSum 1 q = 1) (h2 : 0 < powerSum 2 q) :
    (1 - p) ^ 2 / powerSum 2 q ≤ (q.length : ℝ) := by
  have hcs : (powerSum 1 q) ^ 2 ≤ (q.length : ℝ) * powerSum 2 q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin q.length => q.get i)
    have hs : (∑ i : Fin q.length, (q.get i)^2) = (q.map (fun x => x^2)).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun x : ℝ => x^2) ∘ q.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
    rw [hs] at h
    simpa [powerSum, List.get_eq_getElem, Fin.sum_univ_fun_getElem] using h
  apply (div_le_iff₀ h2).mpr
  have hs : 1 - p = powerSum 1 q := by linarith
  rw [hs]
  exact hcs

theorem collision_normalized :
    (1 / 2 : ℝ) + powerSum 1 collisionA = 1 ∧
    (1 / 2 : ℝ) + powerSum 1 collisionB = 1 := by
  norm_num [powerSum, collisionA, collisionB]

/-- Every category in both examples has strictly positive probability. -/
theorem collision_positive :
    (∀ x ∈ collisionA, 0 < x) ∧ (∀ x ∈ collisionB, 0 < x) := by
  norm_num [collisionA, collisionB]

/-- First, second and third scales agree exactly for two different positive rival laws. -/
theorem collision_first_three :
    response 1 (1 / 2) collisionA = response 1 (1 / 2) collisionB ∧
    response 2 (1 / 2) collisionA = response 2 (1 / 2) collisionB ∧
    response 3 (1 / 2) collisionA = response 3 (1 / 2) collisionB ∧
    response 3 (1 / 2) collisionA = 37 / 64 := by
  simp_rw [response_one,
    response_two _ _ collision_normalized.1, response_two _ _ collision_normalized.2,
    response_three _ _ collision_normalized.1, response_three _ _ collision_normalized.2]
  norm_num [moment3, powerSum, collisionA, collisionB]

/-- The fourth-scale probability differs despite identical first and third scales. -/
theorem collision_fourth_gap :
    response 4 (1 / 2) collisionB - response 4 (1 / 2) collisionA = 1 / 1152 := by
  rw [response_four _ _ collision_normalized.1, response_four _ _ collision_normalized.2]
  norm_num [moment4, powerSum, collisionA, collisionB]

/-- No correction using only the first and third responses predicts the fourth response universally. -/
theorem no_universal_two_scale_predictor :
    ¬ ∃ f : ℝ → ℝ → ℝ,
      ∀ (p : ℝ) (q : List ℝ),
        0 < p → (∀ x ∈ q, 0 < x) → p + powerSum 1 q = 1 →
        f (response 1 p q) (response 3 p q) = response 4 p q := by
  rintro ⟨f, hf⟩
  have ha := hf (1 / 2) collisionA (by norm_num) collision_positive.1 collision_normalized.1
  have hb := hf (1 / 2) collisionB (by norm_num) collision_positive.2 collision_normalized.2
  have hsame : response 4 (1 / 2) collisionA = response 4 (1 / 2) collisionB := by
    calc
      response 4 (1 / 2) collisionA = f (response 1 (1 / 2) collisionA)
          (response 3 (1 / 2) collisionA) := ha.symm
      _ = f (response 1 (1 / 2) collisionB) (response 3 (1 / 2) collisionB) := by
        rw [collision_first_three.1, collision_first_three.2.2.1]
      _ = response 4 (1 / 2) collisionB := hb
  have hgap := collision_fourth_gap
  rw [hsame, sub_self] at hgap
  norm_num at hgap

end DiscreteBootstrap
