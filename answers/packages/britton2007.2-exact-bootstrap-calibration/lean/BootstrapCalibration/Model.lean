import BootstrapCalibration.Defs

namespace BootstrapCalibration
noncomputable section

theorem complement_symmetry (x y : ℝ) (a b c d : Bool) :
    rawPattern x y a b c d = rawPattern x y (!a) (!b) (!c) (!d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [rawPattern,kernel] <;> ring

theorem quartet_classes (x y : ℝ) :
    pairPattern x y false false false false = constantBase x - shift x y ∧
    pairPattern x y false false true true = splitBase x + shift x y ∧
    pairPattern x y false true false true = splitBase x ∧
    pairPattern x y false true true false = splitBase x ∧
    pairPattern x y false false false true = singletonBase x ∧
    pairPattern x y false false true false = singletonBase x ∧
    pairPattern x y false true false false = singletonBase x ∧
    pairPattern x y true false false false = singletonBase x := by
  simp [pairPattern, rawPattern, kernel, constantBase, splitBase,
    singletonBase, shift]
  repeat' constructor <;> first | trivial | ring

theorem class_normalization (x z : ℝ) :
    (constantBase x-z) + (splitBase x+z) + 2*splitBase x +
      4*singletonBase x = 1 := by
  dsimp [constantBase, splitBase, singletonBase]
  ring

theorem kernel_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (a b : Bool) : 0 < kernel x a b := by
  unfold kernel
  split_ifs <;> linarith

theorem rawPattern_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (a b c d : Bool) :
    0 < rawPattern x y a b c d := by
  unfold rawPattern
  have hx := kernel_pos hx0 hx1
  have hy := kernel_pos hy0 hy1
  exact div_pos
    (add_pos
      (mul_pos (mul_pos (hx false a) (hx false b))
        (add_pos (mul_pos (mul_pos (hy false false) (hx false c)) (hx false d))
          (mul_pos (mul_pos (hy false true) (hx true c)) (hx true d))))
      (mul_pos (mul_pos (hx true a) (hx true b))
        (add_pos (mul_pos (mul_pos (hy true false) (hx false c)) (hx false d))
          (mul_pos (mul_pos (hy true true) (hx true c)) (hx true d)))))
    (by norm_num)

theorem splitBase_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < splitBase x := by
  have h : x^2 < 1 := by nlinarith
  unfold splitBase
  positivity

theorem contrast_gt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 1 < contrast x y := by
  have hb := splitBase_pos hx0 hx1
  unfold contrast shift
  have : 0 < x^2 * (1-y)/2 / splitBase x := by positivity
  linarith

theorem finite_parameter_witness :
    splitBase (9/10) = 361/80000 ∧
    shift (9/10) (1/2) = 81/400 ∧
    contrast (9/10) (1/2) = 16561/361 ∧
    (27:ℝ) < 16561/361 := by
  norm_num [splitBase, shift, contrast]

theorem small_contrast_realization (u : ℝ) :
    contrast (1/2) (1 - 9*u/16) = 1 + u := by
  norm_num [contrast, shift, splitBase]
  ring

theorem small_contrast_admissible {u : ℝ} (hu : 0 < u) (hu1 : u < 16/9) :
    0 < 1-9*u/16 ∧ 1-9*u/16 < 1 := by
  constructor <;> nlinarith

theorem likelihood_factorization (b r : ℝ) (i j k : ℕ) :
    likelihood0 b r i j k = b^(i+j+k) * r^i ∧
    likelihood1 b r i j k = b^(i+j+k) * r^j ∧
    likelihood2 b r i j k = b^(i+j+k) * r^k := by
  simp only [likelihood0, likelihood1, likelihood2, mul_pow, pow_add]
  exact ⟨by ring, by ring, by ring⟩

theorem profile_informative {b r R : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hrR : r ≤ R) (i j k : ℕ) :
    likelihood0 b r i j k ≤ likelihood0 b R i j k := by
  dsimp [likelihood0]
  gcongr

theorem normalized_likelihood {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (i j k : ℕ) :
    likelihood0 b r i j k /
      (likelihood0 b r i j k + likelihood1 b r i j k + likelihood2 b r i j k) =
      relativeProfile r i j k := by
  rcases likelihood_factorization b r i j k with ⟨h0,h1,h2⟩
  rw [h0,h1,h2]
  unfold relativeProfile
  have hB : b^(i+j+k) ≠ 0 := ne_of_gt (pow_pos hb _)
  have hD : r^i+r^j+r^k ≠ 0 := by positivity
  field_simp
  <;> ring

end
end BootstrapCalibration
