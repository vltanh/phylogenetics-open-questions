module

public import InversionMoments.Defs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset

private theorem offset_cases {n p s : ℕ} (hp : p < n) (hs : s < n) :
    offset n p s = if s ≤ p then p - s else p + n - s := by
  unfold offset
  split_ifs with h
  · rw [show p+n-s = (p-s)+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem offset_invol {n p s : ℕ} (hp : p < n) (hs : s < n) :
    offset n p (offset n p s) = s := by
  rw [offset_cases hp (show offset n p s < n from Nat.mod_lt _ (by omega)),
      offset_cases hp hs]
  split_ifs <;> omega

noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_period {n : ℕ} (k j : ℕ) (hn : 0 < n) :
    wave (angle n k * (n * (j : ℝ))) = 1 := by
  have h : angle n k * (n * (j : ℝ)) = ((k * j : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold angle
    push_cast
    have h0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h, wave, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  push_cast
  simpa only [Nat.cast_mul] using Complex.exp_nat_mul_two_pi_mul_I (k*j)

theorem wave_mod {n : ℕ} (k a : ℕ) (hn : 0 < n) :
    wave (angle n k * ((a % n : ℕ) : ℝ)) = wave (angle n k * a) := by
  have h : (a : ℝ) = ((a % n : ℕ) : ℝ) + n * ((a / n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div a n).symm
  conv => rhs; rw [h, mul_add, wave_add, wave_period k _ hn, mul_one]

private def rotation (x : ℝ) (l j : ℕ) : ℝ := (l - 1 - 2 * (j : ℝ)) * x

private theorem moved {n p s l : ℕ} (k : ℕ) (hp : p < n) (hs : s < n)
    (hj : offset n p s < l) (b : Bool) :
    factor (angle n k) (invertPosition n p s l) (invertSign n p s l b) =
      -wave (rotation (angle n k) l (offset n p s)) * factor (angle n k) p b := by
  let j := offset n p s
  let x := angle n k
  have h0 : 0 < n := by omega
  have h1 : s + j = p ∨ s + j = p + n := by
    unfold j; rw [offset_cases hp hs]; split_ifs <;> omega
  have h2 : wave (x * ((s : ℝ) + j)) = wave (x * p) := by
    rw [← Nat.cast_add]
    rcases h1 with e | e
    · rw [e]
    · have ht := wave_period  k 1 h0
      simp only [Nat.cast_one, mul_one] at ht
      rw [e, Nat.cast_add, mul_add, wave_add, ht, mul_one]
  have h3 : phase x ((s + l - 1 - j) % n) = wave (rotation x l j) * phase x p := by
    change wave (angle n k * (((s + l - 1 - j) % n : ℕ) : ℝ)) = _ * wave (x * p)
    rw [wave_mod k _ h0, Nat.cast_sub (show j ≤ s+l-1 by unfold j; omega),
        Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
    rw [show angle n k * (s + (l : ℝ) - 1 - j) =
           rotation x l j + x * ((s : ℝ) + j) by unfold rotation x; ring, wave_add, h2]
  unfold invertPosition invertSign
  simp only [hj, ↓reduceIte]
  cases b <;> simp [factor, show phase (angle n k) ((s + l - 1 - offset n p s) % n) =
    wave (rotation (angle n k) l (offset n p s)) * phase (angle n k) p from h3]

private theorem reflected (x : ℝ) (l : ℕ) :
    ∑ j ∈ Finset.range l, wave (rotation x l j) =
      ((∑ j ∈ Finset.range l, Real.cos (rotation x l j) : ℝ) : ℂ) := by
  have h (j : ℕ) (hj : j ∈ Finset.range l) :
      rotation x l (l - 1 - j) = -rotation x l j := by
    have hl := Finset.mem_range.mp hj
    unfold rotation
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have e := Finset.sum_range_reflect (fun i => wave (rotation x l i)) l
  have g : ∑ j ∈ Finset.range l, (wave (rotation x l j) + wave (rotation x l (l-1-j))) =
      2 * ((∑ j ∈ Finset.range l, Real.cos (rotation x l j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj]
    simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [Finset.sum_add_distrib, e, ← two_mul] at g
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) g

theorem interval_character_average (n k length p : ℕ) (sign : Bool)
    (hn : 0 < n) (hLength : 1 ≤ length ∧ 2 * length ≤ n) (hp : p < n) :
    (∑ start ∈ Finset.range n,
      factor (angle n k) (invertPosition n p start length) (invertSign n p start length sign)) /
      (n : ℂ) =
    ((1 - kernel length (angle n k) / n : ℝ) : ℂ) * factor (angle n k) p sign := by
  let x := angle n k
  let f := factor x p sign
  let delta := fun j => (1 + wave (rotation x length j)) * f
  have per (s : ℕ) (hs : s ∈ Finset.range n) :
      factor x (invertPosition n p s length) (invertSign n p s length sign) =
        f - (if offset n p s < length then delta (offset n p s) else 0) := by
    by_cases h : offset n p s < length
    · simp only [h, ↓reduceIte]
      rw [show factor x (invertPosition n p s length) (invertSign n p s length sign) =
        -wave (rotation x length (offset n p s)) * f from moved k hp (Finset.mem_range.mp hs) h sign]
      unfold delta
      ring
    · simp [invertPosition, invertSign, h, f]
  have perm : ∑ s ∈ Finset.range n, (if offset n p s < length then delta (offset n p s) else 0) =
      ∑ j ∈ Finset.range n, (if j < length then delta j else 0) := by
    refine Finset.sum_bij' (fun s _ => offset n p s) (fun j _ => offset n p j)
      (fun s _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
      (fun s h => offset_invol hp (Finset.mem_range.mp h))
      (fun j h => offset_invol hp (Finset.mem_range.mp h)) (fun _ _ => rfl)
  have cut : ∑ j ∈ Finset.range n, (if j < length then delta j else 0) =
      ∑ j ∈ Finset.range length, delta j := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have total : ∑ j ∈ Finset.range length, delta j = (kernel length x : ℂ) * f := by
    unfold delta
    rw [← Finset.sum_mul, Finset.sum_add_distrib, reflected, Finset.sum_const, Finset.card_range]
    simp [kernel, rotation]
  rw [Finset.sum_congr rfl per, Finset.sum_sub_distrib, perm, cut, total,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  change ((n:ℂ) * f - (kernel length x : ℂ) * f) / n =
    (1 - (kernel length x : ℂ) / n) * f
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end InversionMoments
