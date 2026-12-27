module

public import HorizontalHybrid.Common

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {K m r M : ℕ} {a L b w v u s t : ℝ} {x y : Parameters m r} {i : Fin 3}
  {p p' q q' : QRow}

lemma uniform_mass : mass uniform := by
  constructor
  · intro j
    norm_num [uniform]
  norm_num [uniform]

lemma mass.le (d : mass p) (i : Fin 3) : p i ≤ 1 := by
  rw [← d.2]
  exact single_le_sum (f := p) (fun j _ => d.1 j) (mem_univ i)

lemma mass.mix (d : mass p) (h : mass q) (g : w ∈ Set.Icc (0 : ℝ) 1) :
    mass (mix w p q) := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg g.1 (d.1 j)) (mul_nonneg (sub_nonneg.mpr g.2) (h.1 j))
  unfold HorizontalHybrid.mix
  rw [sum_add_distrib,← mul_sum,← mul_sum,h.2,d.2]
  ring

lemma mix_lower (g : w ∈ Set.Icc (0 : ℝ) 1) (d : a ≤ p i) (h : a ≤ q i) :
    a ≤ mix w p q i := by
  unfold mix
  nlinarith [mul_le_mul_of_nonneg_left d g.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr g.2)]

lemma mix_weights (d : mass p) (h : mass q) (w v : ℝ) (i : Fin 3) :
    |mix w p q i - mix v p q i| ≤ |w - v| := by
  have t : |p i - q i| ≤ 1 := abs_le.mpr
    ⟨by linarith [d.1 i,h.le i],by linarith [d.le i,h.1 i]⟩
  rw [show mix w p q i - mix v p q i = (w-v)*(p i - q i) by unfold mix;ring,abs_mul]
  simpa using mul_le_mul_of_nonneg_left t (abs_nonneg (w-v))

lemma mix_rows (g : w ∈ Set.Icc (0 : ℝ) 1)
    (d : |p i - p' i| ≤ a) (h : |q i - q' i| ≤ a) :
    |mix w p q i - mix w p' q' i| ≤ a := by
  rw [show mix w p q i - mix w p' q' i =
    w * (p i - p' i) + (1-w) * (q i - q' i) by unfold mix;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg g.1,abs_of_nonneg (sub_nonneg.mpr g.2)]
  nlinarith [mul_le_mul_of_nonneg_left d g.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr g.2)]

lemma vary_mix (d : mass p) (h : mass q) (g : w ∈ Set.Icc (0 : ℝ) 1)
    (j : |p i - p' i| ≤ a) (k : |q i - q' i| ≤ a) (v : ℝ) :
    |mix v p q i - mix w p' q' i| ≤ |v-w| + a :=
  (abs_sub_le _ (mix w p q i) _).trans (add_le_add (mix_weights d h _ _ i) (mix_rows g j k))

lemma exp_one_side (u v : ℝ) (h : u ≤ 0) : Real.exp u - Real.exp v ≤ |u-v| := by
  by_cases t : v ≤ u
  · have b := Real.add_one_le_exp (v-u)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at b
    have w : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr h
    exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr w)] :
      Real.exp u - Real.exp v ≤ u-v) (le_abs_self _)
  exact le_trans (sub_nonpos.mpr (Real.exp_le_exp.mpr (not_le.mp t).le)) (abs_nonneg _)

lemma exp_variation (h : u ≤ 0) (j : v ≤ 0) : |Real.exp u - Real.exp v| ≤ |u-v| := by
  refine abs_le.mpr ⟨?_,exp_one_side u v h⟩
  have b := exp_one_side v u j
  rw [abs_sub_comm v u] at b
  linarith

lemma PairPool.hit_mass (d : PairPool) : mass d.strike := by
  by_cases b : d.n = 0
  · rw [show d.strike = uniform from by ext j;simp [strike,b,uniform]]
    exact uniform_mass
  constructor
  · intro i
    simp only [PairPool.strike,b,ite_false]
    positivity
  simp only [PairPool.strike,b,ite_false,← sum_div]
  rw [sum_comm]
  simp [b]

lemma PairPool.survive (d : PairPool) (h : 0 ≤ t) :
    Real.exp (-(d.n : ℝ) * t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) h)⟩

lemma PairPool.step_mass (d : PairPool) (h : 0 ≤ t) (e : mass p) : mass (d.step t p) :=
  e.mix d.hit_mass (d.survive h)

lemma PairPool.floor (d : PairPool) (h : 0 ≤ t) (e : b ≤ p i) (u : mass p) :
    Real.exp (-6*t) * b ≤ d.step t p i := by
  have rate : (d.n : ℝ) ≤ 6 := by exact_mod_cast d.bound
  have y : Real.exp (-6*t) ≤ Real.exp (-(d.n : ℝ) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h)
  have b' : 0 ≤ (1 - Real.exp (-(d.n : ℝ) * t)) * d.strike i :=
    mul_nonneg (sub_nonneg.mpr (d.survive h).2) (d.hit_mass.1 i)
  unfold step mix
  by_cases g : 0 ≤ b
  · exact (mul_le_mul y e g (Real.exp_pos _).le).trans (le_add_of_nonneg_right b')
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_le.mp g).le)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (u.1 i)) b')

lemma PairPool.change (d : PairPool) (h : 0 ≤ t) (j : 0 ≤ s)
    (e : mass p) (u : |p i - p' i| ≤ b) : |d.step t p i - d.step s p' i| ≤
    6 * |t - s| + b := by
  have v := vary_mix e d.hit_mass (d.survive j) u (p' := p') (q' := d.strike)
    (by simpa using (abs_nonneg _).trans u) (Real.exp (-(d.n : ℝ) * t))
  refine v.trans (add_le_add_left ?_ _)
  have y := exp_variation (Real.exp_le_one_iff.mp (d.survive h).2)
    (Real.exp_le_one_iff.mp (d.survive j).2)
  refine y.trans ?_
  rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast d.bound) (abs_nonneg _)

lemma Exposure.step_mass (d : Exposure) (h : 0 ≤ t) (e : mass p) : mass (d.step t p) :=
  d.left.step_mass (mul_nonneg d.valid.1 h)
    (d.right.step_mass (mul_nonneg (sub_nonneg.mpr d.valid.2) h) e)

lemma Exposure.lower (d : Exposure) (h : 0 ≤ t) (e : mass p) (u : b ≤ p i) :
    Real.exp (-6*t) * b ≤ d.step t p i := by
  have w := mul_nonneg (sub_nonneg.mpr d.valid.2) h
  have v := d.left.floor (mul_nonneg d.valid.1 h)
    (d.right.floor w u e) (d.right.step_mass w e)
  rw [← mul_assoc,← Real.exp_add,show
    -6 * (d.split * t) + -6 * ((1-d.split)*t) = -6*t by ring] at v
  exact v

lemma Exposure.change (d : Exposure) (h : 0 ≤ t) (j : 0 ≤ s)
    (e : mass p) (u : |p i - p' i| ≤ b) : |d.step t p i - d.step s p' i| ≤
    6 * |t - s| + b := by
  have w := mul_nonneg (sub_nonneg.mpr d.valid.2) h
  have v := d.left.change (mul_nonneg d.valid.1 h) (mul_nonneg d.valid.1 j)
    (d.right.step_mass w e) (d.right.change w (mul_nonneg (sub_nonneg.mpr d.valid.2) j) e u)
  rw [← mul_sub,← mul_sub (1-d.split),abs_mul,abs_mul,abs_of_nonneg d.valid.1,
    abs_of_nonneg (sub_nonneg.mpr d.valid.2)] at v
  exact v.trans_eq (by ring)

end
end HorizontalHybrid
