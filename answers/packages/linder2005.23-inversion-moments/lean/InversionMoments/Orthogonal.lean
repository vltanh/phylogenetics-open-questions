module

public import InversionMoments.Interval

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


private theorem primitive {n d : ℕ} (hd : 0 < d) (h : d < n) : wave (angle n d) ≠ 1 := by
  intro q
  unfold wave at q
  have g : Real.cos (angle n d) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re,q]; rfl
  obtain ⟨k,e⟩ := (Real.cos_eq_one_iff _).mp g
  have a : (d : ℝ) < n := by exact_mod_cast h
  have b : (0 : ℝ) < d := by exact_mod_cast hd
  have z := Real.pi_pos
  unfold angle at e
  have nn := b.trans a
  have k0 : (0 : ℝ) < k := pos_of_mul_pos_left (e.symm ▸
    (by positivity : 0 < 2 * Real.pi * d / n)) (by positivity)
  have p : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast k0
    omega
  have t : (1 : ℝ) ≤ k := by exact_mod_cast p
  have r : (k : ℝ) * n = d := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linarith only [(eq_div_iff nn.ne').mp e]
  nlinarith

private theorem wave_pow (j : ℕ) (x : ℝ) : wave x ^ j = wave (x * j) := by
  unfold wave
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 1; ring

theorem cos_sum {n d : ℕ} (hd : d < n) :
    ∑ k ∈ range n, Real.cos (d * angle n k) = if d=0 then (n : ℝ) else 0 := by
  split
  next e => simp [e]
  next e =>
    let z := wave (angle n d)
    have q : z ^ n = 1 := by
      rw [wave_pow]
      simpa using wave_period d 1 (Nat.zero_le _ |>.trans_lt hd)
    have g : ∑ j ∈ range n, z ^ j = 0 := by
      have t := geom_sum_mul z n
      rw [q,sub_self] at t
      exact (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr (primitive (Nat.pos_of_ne_zero e) hd))
    have r := congrArg Complex.re g
    rw [Complex.re_sum,Complex.zero_re] at r
    refine Eq.trans (sum_congr rfl fun k _ => ?_) r
    rw [wave_pow, wave, Complex.exp_ofReal_mul_I_re]
    unfold angle
    congr 1; ring

theorem cos_pair {n d e : ℕ} (he : 0 < e) (hn : d+e < n) :
    ∑ k ∈ range n, (2 * Real.cos (e * angle n k)) * Real.cos (d * angle n k) =
       if d=e then (n : ℝ) else 0 := by
  let b := if d ≤ e then e-d else d-e
  have eq (x : ℝ) :
      (2 * Real.cos (e * x)) * Real.cos (d * x) =
        Real.cos (((d+e : ℕ) : ℝ) * x) + Real.cos (b * x) := by
    have m : Real.cos (b * x) = Real.cos (d*x - e*x) := by
      unfold b
      split
      next de =>
        rw [Nat.cast_sub de,← Real.cos_neg (d*x-e*x)]
        congr 1; ring
      next de => rw [Nat.cast_sub (by omega),sub_mul]
    rw [m,Nat.cast_add,add_mul,Real.cos_add,Real.cos_sub]
    ring
  simp_rw [eq]
  rw [sum_add_distrib,cos_sum hn,cos_sum (show b < n by unfold b; split <;> omega)]
  have u : b = 0 ↔ d=e := by unfold b; split <;> omega
  rw [ite_eq_right (show d+e ≠ 0 by omega),zero_add,if_congr u rfl rfl]

end InversionMoments
