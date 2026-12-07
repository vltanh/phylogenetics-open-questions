module

public import QuartetReplication.Defs

@[expose] public section

open scoped BigOperators
open Finset

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

theorem energy_nonneg (p x : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ energy p x := by
  exact sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)

theorem weighted_square_le (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (x i) ^ 2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  intro i _
  apply le_of_eq
  ring

theorem weighted_gap_identity (w x : I → ℝ) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * ((∑ i, w i) * (∑ i, w i * (x i) ^ 2) - (∑ i, w i * x i) ^ 2) := by
  calc
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
        ∑ i, ∑ j, ((w i * (x i) ^ 2) * w j +
          w i * (w j * (x j) ^ 2) - 2 * ((w i * x i) * (w j * x j))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = (∑ i, w i * (x i) ^ 2) * (∑ j, w j) +
        (∑ i, w i) * (∑ j, w j * (x j) ^ 2) -
          2 * ((∑ i, w i * x i) * (∑ j, w j * x j)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ = _ := by ring

theorem weighted_square_lt (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : I) (hi : 0 < w i) (hj : 0 < w j) (hne : x i ≠ x j) :
    (∑ k, w k * x k) ^ 2 < (∑ k, w k) * ∑ k, w k * (x k) ^ 2 := by
  have hnn : ∀ a b, 0 ≤ w a * w b * (x a - x b) ^ 2 :=
    fun a b => mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
  have hij : 0 < w i * w j * (x i - x j) ^ 2 :=
    mul_pos (mul_pos hi hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hinner : w i * w j * (x i - x j) ^ 2 ≤ ∑ b, w i * w b * (x i - x b) ^ 2 :=
    single_le_sum (fun b _ => hnn i b) (mem_univ j)
  have houter : (∑ b, w i * w b * (x i - x b) ^ 2) ≤
      ∑ a, ∑ b, w a * w b * (x a - x b) ^ 2 :=
    single_le_sum (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ i)
  have hpos := lt_of_lt_of_le hij (hinner.trans houter)
  rw [weighted_gap_identity] at hpos
  linarith

theorem weighted_energy_le (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) :
    energy p (weightedScore w x) ≤ (totalWeight w) ^ 2 * v := by
  calc
    energy p (weightedScore w x) ≤
        ∑ ω, p ω * ((∑ i, w i) * ∑ i, w i * (x i ω) ^ 2) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (weighted_square_le w (fun i => x i ω) hw) (hp ω)
    _ = (∑ i, w i) * ∑ i, w i * energy p (x i) := by
      let W : ℝ := ∑ j, w j
      change (∑ ω, p ω * (W * ∑ j, w j * (x j ω) ^ 2)) =
        W * ∑ j, w j * energy p (x j)
      calc
        _ = W * ∑ ω, ∑ j, w j * (p ω * (x j ω) ^ 2) := by
          conv_rhs => rw [mul_sum]
          apply sum_congr rfl
          intro ω _
          calc
            _ = W * (p ω * ∑ j, w j * (x j ω) ^ 2) := by ring
            _ = _ := by
              rw [mul_sum]
              congr 1
              apply sum_congr rfl
              intro j _
              ring
        _ = _ := by
          rw [sum_comm]
          simp only [energy, mul_sum]

    _ = (totalWeight w) ^ 2 * v := by
      simp only [hm, totalWeight, ← sum_mul]
      ring

theorem weighted_energy_lt (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) (ω₀ : Ω) (i j : I)
    (hp₀ : 0 < p ω₀) (hi : 0 < w i) (hj : 0 < w j)
    (hne : x i ω₀ ≠ x j ω₀) :
    energy p (weightedScore w x) < (totalWeight w) ^ 2 * v := by
  have hsum : energy p (weightedScore w x) <
      ∑ ω, p ω * ((∑ k, w k) * ∑ k, w k * (x k ω) ^ 2) := by
    apply sum_lt_sum
    · intro ω _
      exact mul_le_mul_of_nonneg_left
        (weighted_square_le w (fun k => x k ω) hw) (hp ω)
    · refine ⟨ω₀, mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left
        (weighted_square_lt w (fun k => x k ω₀) hw i j hi hj hne) hp₀
  have heq : (∑ ω, p ω * ((∑ k, w k) * ∑ k, w k * (x k ω) ^ 2)) =
      (totalWeight w) ^ 2 * v := by
    calc
      _ = (∑ k, w k) * ∑ k, w k * energy p (x k) := by
        let W : ℝ := ∑ j, w j
        change (∑ ω, p ω * (W * ∑ j, w j * (x j ω) ^ 2)) =
          W * ∑ j, w j * energy p (x j)
        calc
          _ = W * ∑ ω, ∑ j, w j * (p ω * (x j ω) ^ 2) := by
            conv_rhs => rw [mul_sum]
            apply sum_congr rfl
            intro ω _
            calc
              _ = W * (p ω * ∑ j, w j * (x j ω) ^ 2) := by ring
              _ = _ := by
                rw [mul_sum]
                congr 1
                apply sum_congr rfl
                intro j _
                ring
          _ = _ := by
            rw [sum_comm]
            simp only [energy, mul_sum]
      _ = _ := by
        simp only [hm, totalWeight, ← sum_mul]
        ring
  exact heq ▸ hsum

theorem weighted_mean (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ)
    (hx : ∀ i, mean p (x i) = 0) : mean p (weightedScore w x) = 0 := by
  simp only [mean, weightedScore, mul_sum]
  rw [sum_comm]
  calc
    (∑ i, ∑ ω, p ω * (w i * x i ω)) = ∑ i, w i * mean p (x i) := by
      apply sum_congr rfl
      intro i _
      simp only [mean, mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = 0 := by simp [hx]

theorem mixture_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) :
    energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) =
      r * (totalWeight w) ^ 2 * energy p f +
        (1 - r) * energy q (weightedScore w x) := by
  simp only [energy, Fintype.sum_sum_type, mixtureMass, weightedScore, mixtureScore]
  congr 1
  · calc
      (∑ k, r * p k * (∑ i, w i * f k) ^ 2) =
          ∑ k, (r * (totalWeight w) ^ 2) * (p k * (f k) ^ 2) := by
        apply sum_congr rfl
        intro k _
        rw [← sum_mul]
        unfold totalWeight
        ring
      _ = _ := by rw [← mul_sum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    ring

theorem mixture_lower (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hq : ∀ ω, 0 ≤ q ω) :
    r * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  rw [mixture_energy]
  have h := mul_nonneg (sub_nonneg.mpr hr) (energy_nonneg q (weightedScore w x) hq)
  linarith

theorem uniform_near_maximum (r ε : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hε : 1 - ε ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  have hv := energy_nonneg p f hp
  have h1 : (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      r * (totalWeight w) ^ 2 * energy p f := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hε (sq_nonneg _)) hv
  exact h1.trans (mixture_lower r p q w f x hr hq)

theorem equal_weight_ratio (m : ℕ) (hm : 0 < m) :
    (totalWeight (fun _ : Fin m => (1 : ℝ))) ^ 2 /
      weightSquares (fun _ : Fin m => (1 : ℝ)) = m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp [totalWeight, weightSquares, pow_two, hm0]

theorem inflation_bounds (A W S v r : ℝ) (hv : 0 < v) (hS : 0 < S)
    (hl : r * W ^ 2 * v ≤ A) (hu : A ≤ W ^ 2 * v) :
    r * (W ^ 2 / S) ≤ A / (v * S) ∧ A / (v * S) ≤ W ^ 2 / S := by
  have hv0 := ne_of_gt hv
  have hS0 := ne_of_gt hS
  constructor
  · apply (le_div_iff₀ (mul_pos hv hS)).2
    convert hl using 1
    field_simp
  · apply (div_le_iff₀ (mul_pos hv hS)).2
    convert hu using 1
    field_simp

end QuartetReplication
