import CollisionRegularization.Channels

namespace CollisionRegularization
open scoped BigOperators
open Finset

theorem bit_square_sum (s : ℝ) (a : Bool) :
    ∑ b : Bool, bitAmplitude s a b ^ 2 = 1 := by
  cases a <;> simp [bitAmplitude, Fintype.sum_bool, Real.sin_sq_add_cos_sq,
    Real.cos_sq_add_sin_sq]

theorem noise_isKernel (n : ℕ) (s : ℝ) : IsKernel (noiseKernel n s) := by
  constructor
  · intro x y; exact sq_nonneg _
  · intro x
    simp only [noiseKernel, noiseAmplitude, ← prod_pow]
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => bitAmplitude s (x i) b ^ 2)]
    simp only [bit_square_sum, prod_const_one]

theorem regularize_isLaw (n : ℕ) (s : ℝ) (p : Character n → ℝ)
    (hp : IsLaw p) : IsLaw (regularize n s p) :=
  push_isLaw p (noiseKernel n s) hp (noise_isKernel n s)

theorem bitAmplitude_nonneg (s : ℝ) (hs : Angle s) (a b : Bool) :
    0 ≤ bitAmplitude s a b := by
  unfold bitAmplitude
  split_ifs
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])

theorem noiseAmplitude_nonneg (n : ℕ) (s : ℝ) (hs : Angle s) (x y : Character n) :
    0 ≤ noiseAmplitude n s x y :=
  prod_nonneg (fun i _ => bitAmplitude_nonneg s hs (x i) (y i))

theorem bit_affinity (s t : ℝ) (a : Bool) :
    ∑ b : Bool, bitAmplitude s a b * bitAmplitude t a b = Real.cos (s - t) := by
  cases a <;> simp [bitAmplitude, Fintype.sum_bool, Real.cos_sub] <;> ring

theorem noise_affinity (n : ℕ) (s t : ℝ) (x : Character n) :
    (∑ y, noiseAmplitude n s x y * noiseAmplitude n t x y) =
      Real.cos (s - t) ^ n := by
  calc
    _ = ∑ y : Character n, ∏ i,
          bitAmplitude s (x i) (y i) * bitAmplitude t (x i) (y i) := by
      simp only [noiseAmplitude, prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, bitAmplitude s (x i) b * bitAmplitude t (x i) b :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        bitAmplitude s (x i) b * bitAmplitude t (x i) b)).symm
    _ = _ := by simp only [bit_affinity, prod_const, card_univ, Fintype.card_fin]

theorem noise_h2_exact (n : ℕ) (s t : ℝ) (hs : Angle s) (ht : Angle t)
    (x : Character n) :
    h2 (noiseKernel n s x) (noiseKernel n t x) =
      2 - 2 * Real.cos (s - t) ^ n := by
  rw [h2_expand _ _ ((noise_isKernel n s).1 x) ((noise_isKernel n t).1 x)]
  rw [(noise_isKernel n s).2 x, (noise_isKernel n t).2 x]
  have he : (∑ y, Real.sqrt (noiseKernel n s x y) *
      Real.sqrt (noiseKernel n t x y)) = Real.cos (s - t) ^ n := by
    calc
      _ = ∑ y, noiseAmplitude n s x y * noiseAmplitude n t x y := by
        apply sum_congr rfl
        intro y _
        rw [noiseKernel, noiseKernel, Real.sqrt_sq (noiseAmplitude_nonneg n s hs x y),
          Real.sqrt_sq (noiseAmplitude_nonneg n t ht x y)]
      _ = _ := noise_affinity n s t x
  rw [he]
  ring

theorem one_sub_pow_bound (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    1 - c ^ n ≤ (n : ℝ) * (1 - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hc
    have hsmall : c * ((n : ℝ) * (1 - c)) ≤ (n : ℝ) * (1 - c) := by
      exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc1)) hc1
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem regularize_h2_angle (n : ℕ) (s t : ℝ) (hs : Angle s) (ht : Angle t)
    (p : Character n → ℝ) (hp : IsLaw p) :
    h2 (regularize n s p) (regularize n t p) ≤ (n : ℝ) * (s - t) ^ 2 := by
  have hm := mixture_contraction p (noiseKernel n s) (noiseKernel n t) hp.1
    (noise_isKernel n s).1 (noise_isKernel n t).1
  have hm' : h2 (regularize n s p) (regularize n t p) ≤
      2 - 2 * Real.cos (s - t) ^ n := by
    simpa only [regularize, noise_h2_exact n s t hs ht, ← sum_mul, hp.2, one_mul] using hm
  have hc : 0 ≤ Real.cos (s - t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, ht.2, Real.pi_pos],
      by linarith [hs.2, ht.1, Real.pi_pos]⟩
  have hb := one_sub_pow_bound (Real.cos (s - t)) hc (Real.cos_le_one _) n
  have hb2 := Real.one_sub_sq_div_two_le_cos (x := s - t)
  have hm2 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ (n : ℝ) by positivity)
  nlinarith

theorem regularize_angle_bound (n : ℕ) (s t : ℝ) (hs : Angle s) (ht : Angle t)
    (p : Character n → ℝ) (hp : IsLaw p) :
    hellinger (regularize n s p) (regularize n t p) ≤
      Real.sqrt n * |s - t| := by
  unfold hellinger
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      _ ≤ (n : ℝ) * (s - t) ^ 2 := regularize_h2_angle n s t hs ht p hp
      _ = (Real.sqrt n * |s - t|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]

theorem regularize_contraction (n : ℕ) (s : ℝ) (p q : Character n → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    hellinger (regularize n s p) (regularize n s q) ≤ hellinger p q :=
  channel_hellinger_contraction p q (noiseKernel n s) hp.1 hq.1 (noise_isKernel n s)

theorem noise_zero (n : ℕ) (x y : Character n) :
    noiseKernel n 0 x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [noiseKernel, noiseAmplitude, bitAmplitude]
  · have he : ∃ i, x i ≠ y i := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨i, hi⟩ := he
    have hz : noiseAmplitude n 0 x y = 0 :=
      prod_eq_zero (mem_univ i) (by simp [bitAmplitude, hi])
    simp [noiseKernel, hz, h]

theorem regularize_zero (n : ℕ) (p : Character n → ℝ) : regularize n 0 p = p := by
  classical
  funext y
  simp [regularize, push, noise_zero]

theorem bit_floor (s : ℝ) (hs : Angle s) (a b : Bool) :
    Real.sin s ^ 2 ≤ bitAmplitude s a b ^ 2 := by
  unfold bitAmplitude
  split_ifs
  · have hc : 0 ≤ Real.cos (2 * s) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    have hd := Real.cos_two_mul s
    have hn := Real.sin_sq_add_cos_sq s
    nlinarith
  · exact le_rfl

theorem noise_floor (n : ℕ) (s : ℝ) (hs : Angle s) (x y : Character n) :
    (Real.sin s ^ 2) ^ n ≤ noiseKernel n s x y := by
  have hh : (∏ i : Fin n, Real.sin s ^ 2) ≤
      ∏ i : Fin n, bitAmplitude s (x i) (y i) ^ 2 :=
    prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => bit_floor s hs (x i) (y i))
  simpa only [prod_const, card_univ, Fintype.card_fin, prod_pow, noiseKernel,
    noiseAmplitude] using hh

theorem regularize_floor (n : ℕ) (s : ℝ) (hs : Angle s)
    (p : Character n → ℝ) (hp : IsLaw p) (y : Character n) :
    (Real.sin s ^ 2) ^ n ≤ regularize n s p y := by
  calc
    _ = ∑ x, p x * (Real.sin s ^ 2) ^ n := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ x, p x * noiseKernel n s x y :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (noise_floor n s hs x y) (hp.1 x))
    _ = _ := rfl

theorem regularize_positive (n : ℕ) (s : ℝ) (hs : Angle s) (hs0 : 0 < s)
    (p : Character n → ℝ) (hp : IsLaw p) (y : Character n) :
    0 < regularize n s p y := by
  have hh : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0
    (by linarith [hs.2, Real.pi_pos])
  exact (pow_pos (sq_pos_of_pos hh) n).trans_le (regularize_floor n s hs p hp y)

end CollisionRegularization
