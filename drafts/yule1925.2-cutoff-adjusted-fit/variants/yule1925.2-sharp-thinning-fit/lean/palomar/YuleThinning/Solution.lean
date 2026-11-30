import Mathlib

/- Source-level proof draft; no kernel verification has been run. -/
namespace YuleThinningChallenge

def den (p x : ℝ) : ℝ := p + (1 - p) * x
def post (p x : ℝ) : ℝ := x / den p x
def survival (p x : ℝ) : ℝ := p / den p x
def geomPGF (x z : ℝ) : ℝ := x * z / (1 - (1 - x) * z)
def contWeight (p α y : ℝ) : ℝ := 1 / (1 - (1 - p) * y) ^ α
def atomWeight (p α b : ℝ) : ℝ := (1 - (1 - p) * b) * contWeight p α b

theorem thinning_pgf (p x z : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geomPGF x (1 - p + p * z) =
      1 - survival p x + survival p x * geomPGF (post p x) z := by
  have hd : 0 < den p x := by
    unfold den
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hx.le]
  have h0 : 0 < 1 - (1 - x) * (1 - p + p * z) := by
    calc
      0 < x + p * (1 - x) * (1 - z) :=
        add_pos_of_pos_of_nonneg hx
          (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hz1))
      _ = _ := by ring
  have hpost : 0 < post p x := div_pos hx hd
  have hpost1 : post p x ≤ 1 := by
    unfold post
    apply (div_le_iff₀ hd).2
    unfold den
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx1)]
  have h1 : 0 < 1 - (1 - post p x) * z := by
    calc
      0 < post p x + (1 - post p x) * (1 - z) :=
        add_pos_of_pos_of_nonneg hpost
          (mul_nonneg (sub_nonneg.mpr hpost1) (sub_nonneg.mpr hz1))
      _ = _ := by ring
  have hh : 1 - (1 - post p x) * z =
      (1 - (1 - x) * (1 - p + p * z)) / den p x := by
    unfold post
    field_simp [ne_of_gt hd]
    unfold den
    <;> ring
  unfold geomPGF
  rw [hh]
  unfold survival post
  field_simp [ne_of_gt hd, ne_of_gt h0]
  unfold den
  <;> ring

theorem inverse_post (p x : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) :
    p * post p x / (1 - (1 - p) * post p x) = x := by
  have hd : 0 < den p x := by
    unfold den
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hx]
  have hh : 1 - (1 - p) * post p x = p / den p x := by
    unfold post
    field_simp [ne_of_gt hd]
    unfold den
    <;> ring
  rw [hh]
  unfold post
  field_simp [ne_of_gt hd, ne_of_gt hp] <;> ring

theorem density_change (p y h α : ℝ)
    (hp : 0 < p) (hy : 0 < y) (hh : 0 < h) :
    α * (p * y / h) ^ (α - 1) * (p / h ^ (2 : ℕ)) * h =
      p ^ α * (α * y ^ (α - 1) / h ^ α) := by
  rw [Real.div_rpow (mul_nonneg hp.le hy.le) hh.le,
      Real.mul_rpow hp.le hy.le]
  have hp' : p ^ (α - 1) = p ^ α / p := by
    rw [Real.rpow_sub hp, Real.rpow_one]
  have hh' : h ^ (α - 1) = h ^ α / h := by
    rw [Real.rpow_sub hh, Real.rpow_one]
  rw [hp', hh']
  field_simp [ne_of_gt hp, ne_of_gt hh, ne_of_gt (Real.rpow_pos_of_pos hh α)] <;> ring

theorem atom_change (p b h α : ℝ)
    (hp : 0 < p) (hb : 0 < b) (hh : 0 < h) :
    (p * b / h) ^ α * h = p ^ α * b ^ α * h ^ (1 - α) := by
  rw [Real.div_rpow (mul_nonneg hp.le hb.le) hh.le,
      Real.mul_rpow hp.le hb.le, Real.rpow_sub hh, Real.rpow_one]
  ring

theorem contWeight_monotone (p α y z : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1) (hα : 0 ≤ α) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    contWeight p α y ≤ contWeight p α z := by
  have hZ : 0 < 1 - (1 - p) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hz)]
  have hYZ : 1 - (1 - p) * z ≤ 1 - (1 - p) * y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hyz)]
  have hpow := Real.rpow_le_rpow hZ.le hYZ hα
  unfold contWeight
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hZ α) hpow

theorem atom_le_cont (p α b : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    atomWeight p α b ≤ contWeight p α b := by
  have hh : 0 < 1 - (1 - p) * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hb1)]
  have hh1 : 1 - (1 - p) * b ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hb]
  have hc : 0 ≤ contWeight p α b := by
    unfold contWeight
    exact div_nonneg zero_le_one (Real.rpow_nonneg hh.le α)
  unfold atomWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr hh1) hc]

theorem pointwise_tilt (m M u H : ℝ)
    (hmM : m < M) (hmu : m ≤ u) (huM : u ≤ M)
    (hmH : m ≤ H) (hHM : H ≤ M) :
    max (H - u) 0 ≤ (M - u) * (H - m) / (M - m) := by
  have hd : 0 < M - m := sub_pos.mpr hmM
  by_cases h : H ≤ u
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr huM) (sub_nonneg.mpr hmH)) hd.le
  · have h' : 0 ≤ H - u := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
    rw [max_eq_left h']
    apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hmu) (sub_nonneg.mpr hHM)]

theorem sharp_tilt (A B u : ℝ) (hA : 0 < A) (hAB : A < B)
    (hu : 0 < u) :
    (B^2 - u) * (u - A^2) / (u * (B^2 - A^2)) ≤ (B - A) / (B + A) := by
  have hB : 0 < B := lt_trans hA hAB
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hsum : 0 < B + A := add_pos hB hA
  have hd : 0 < B^2 - A^2 := by
    rw [show B^2 - A^2 = (B - A) * (B + A) by ring]
    exact mul_pos hBA hsum
  have hcore : (B^2 - u) * (u - A^2) ≤ u * (B - A)^2 := by
    nlinarith [sq_nonneg (u - A * B)]
  calc
    _ ≤ (u * (B - A)^2) / (u * (B^2 - A^2)) :=
      div_le_div_of_nonneg_right hcore (mul_pos hu hd).le
    _ = (B - A) / (B + A) := by
      field_simp [ne_of_gt hu, ne_of_gt hd, ne_of_gt hsum] <;> ring

theorem opposite_covariance_term (H1 H2 t1 t2 : ℝ)
    (hH : H1 ≤ H2) (ht : t2 ≤ t1) :
    (H1 - H2) * (t1 - t2) ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hH) (sub_nonneg.mpr ht)

theorem two_point_identifiability (α β r s y z : ℝ)
    (hα : 0 < α) (hyz : y ≠ z)
    (hry : 1 - r*y ≠ 0) (hsy : 1 - s*y ≠ 0)
    (hrz : 1 - r*z ≠ 0) (hsz : 1 - s*z ≠ 0)
    (hy : α / (1-r*y) = β / (1-s*y))
    (hz : α / (1-r*z) = β / (1-s*z)) :
    α = β ∧ r = s := by
  have ey := (div_eq_div_iff hry hsy).1 hy
  have ez := (div_eq_div_iff hrz hsz).1 hz
  have he : (y-z) * (β*r-α*s) = 0 := by
    linear_combination ey - ez
  have hzero : β*r-α*s = 0 :=
    (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hyz)
  have hab : α = β := by
    linear_combination ey - y * hzero
  constructor
  · exact hab
  · rw [← hab] at hzero
    have hr : α * (r-s) = 0 := by linear_combination hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (ne_of_gt hα))

end YuleThinningChallenge
