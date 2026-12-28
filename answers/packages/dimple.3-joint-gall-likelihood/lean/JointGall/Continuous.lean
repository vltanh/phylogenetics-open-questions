module

public import JointGall.Bounds

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

lemma tangent_bound (a b : ℕ) {x y z w : ℝ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pw : 0 < w)
    (same : x + y = z + w)
    (slope : ((a:ℝ)*w - b*z)*(x-z) ≤ 0) :
    x^a * y^b ≤ z^a * w^b := by
  have ha := Real.log_le_sub_one_of_pos (div_pos px pz)
  have hb := Real.log_le_sub_one_of_pos (div_pos py pw)
  rw [Real.log_div px.ne' pz.ne'] at ha
  rw [Real.log_div py.ne' pw.ne'] at hb
  have h : (a:ℝ)*(x/z - 1) + b*(y/w - 1) ≤ 0 := by
    rw [← mul_le_mul_iff_of_pos_right (mul_pos pz pw), zero_mul]
    have e : y = z + w - x := by linarith only [same]
    rw [e]
    convert slope using 1
    field_simp
    ring
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  linarith only [h, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) b)]

lemma clipped_slope {a b l u x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc l u) :
    let z := max l (min u (a*(l+u)/(a+b)))
    (a*((l+u)-z)-b*z)*(x-z) ≤ 0 := by
  by_cases pos : 0 < a+b
  · let t := a*(l+u)/(a+b)
    have e : ∀ z, a*(l+u-z)-b*z = (a+b)*(t-z) := by
      intro z
      dsimp [t]
      field_simp
      ring
    change (a*(l+u-max l (min u t))-b*max l (min u t))*(x-max l (min u t)) ≤ 0
    rw [e]
    rcases le_total u t with hu|hu
    · rw [min_eq_left hu, max_eq_right (hx.1.trans hx.2)]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg pos.le (sub_nonneg.mpr hu)) (sub_nonpos.mpr hx.2)
    rw [min_eq_right hu]
    rcases le_total l t with hl|hl
    · simp [max_eq_right hl]
    rw [max_eq_left hl]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr hl)) (sub_nonneg.mpr hx.1)
  · have za : a = 0 := by linarith
    have zb : b = 0 := by linarith
    simp [za,zb]

theorem clipped_maximum (a b : ℕ) (l u x : ℝ)
    (pos : 0 < l) (hx : x ∈ Set.Icc l u) :
    let z := max l (min u ((a:ℝ)*(l+u)/(a+b)))
    z ∈ Set.Icc l u ∧ x^a * (l+u-x)^b ≤ z^a * (l+u-z)^b := by
  let z := max l (min u ((a:ℝ)*(l+u)/(a+b)))
  have hz : z ∈ Set.Icc l u := ⟨le_max_left _ _,
    max_le (hx.1.trans hx.2) (min_le_left _ _)⟩
  refine ⟨hz, tangent_bound a b (pos.trans_le hx.1) ?_ (pos.trans_le hz.1) ?_
    (by ring) (clipped_slope (Nat.cast_nonneg a) (Nat.cast_nonneg b) hx)⟩
  · linarith [hx.2]
  · change 0 < l+u-z
    linarith [hz.2]

theorem critical_grid (M : ℕ) (epsilon gamma : ℝ) (a b : ℕ)
    (counts : a + b ≤ M) (hs : epsilon ∈ Set.Ioc (0:ℝ) 1)
    (hg : gamma ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j : ℕ, i + j ≤ M ∧ ∃ g ∈ Set.Icc (0:ℝ) 1,
      (epsilon = 1 ∨ smooth epsilon g =
        max (epsilon/3) (min (smooth epsilon 1) ((i:ℝ)*(1-epsilon/3)/(i+j)))) ∧
      smooth epsilon gamma ^ a * smooth epsilon (1-gamma) ^ b ≤
        smooth epsilon g ^ a * smooth epsilon (1-g) ^ b := by
  refine ⟨a,b,counts,?_⟩
  rcases hs.2.eq_or_lt with he|he
  · exact ⟨gamma,hg,Or.inl he,le_rfl⟩
  have p := sub_pos.mpr he
  have ep := hs.1
  let l := epsilon/3
  let u := smooth epsilon 1
  let z := max l (min u ((a:ℝ)*(l+u)/(a+b)))
  have hx : smooth epsilon gamma ∈ Set.Icc l u := by
    exact ⟨le_add_of_nonneg_right (mul_nonneg p.le hg.1),
      add_le_add_right (mul_le_mul_of_nonneg_left hg.2 p.le) _⟩
  obtain ⟨hz,top⟩ := clipped_maximum a b l u (smooth epsilon gamma) (by unfold l; positivity) hx
  let g := (z-l)/(1-epsilon)
  have hg' : g ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hz.1) p.le, (div_le_iff₀ p).mpr ?_⟩
    have up : z ≤ u := hz.2
    unfold u smooth at up
    unfold l
    linarith
  have val : smooth epsilon g = z := by
    unfold g smooth l
    field_simp
    ring
  have c : l + u = 1-epsilon/3 := by unfold l u smooth; ring
  have other : ∀ t, smooth epsilon (1-t) = l+u-smooth epsilon t := by
    intro t
    rw [c]
    unfold smooth
    ring
  refine ⟨g,hg',Or.inr ?_,?_⟩
  · rw [val]
    unfold z
    rw [c]
  · rw [other,other,val]
    exact top

theorem joint_regret (finite chosen bestLimit chosenLimit d gap : ℝ)
    (over : finite - bestLimit ≤ d)
    (discretization : bestLimit - chosenLimit ≤ gap)
    (under : chosenLimit - chosen ≤ 2*d) :
    finite - chosen ≤ 3*d + gap := by
  linarith

end JointGallProof
