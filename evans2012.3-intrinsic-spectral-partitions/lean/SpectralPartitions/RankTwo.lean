import SpectralPartitions.Defs

namespace SpectralPartitions

lemma sameSign_of_mul_pos {a b : ℝ} (h : 0 < a*b) : SameSign a b := by
  rcases mul_pos_iff.mp h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma sameSign_iff_mul_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    SameSign a b ↔ 0 < a*b := by
  constructor
  · rintro (h | h | h)
    · exact False.elim (ha h.1)
    · exact mul_pos h.1 h.2
    · exact mul_pos_of_neg_of_neg h.1 h.2
  · exact sameSign_of_mul_pos


lemma turnProd_div (x : Point2) (c s r : ℝ) (hr : r ≠ 0) :
    turnProd x (c/r) (s/r) = turnProd x c s / r^2 := by
  unfold turnProd
  field_simp [hr]
  <;> ring

lemma sameSign_pos_div (a b d : ℝ) (hd : 0 < d) :
    SameSign (a/d) (b/d) ↔ SameSign a b := by
  simp [SameSign, div_eq_zero_iff, div_pos_iff, div_neg_iff, hd,
    ne_of_gt hd, not_lt_of_ge (le_of_lt hd)]

/-- The formal frame convention is exactly equivalent to orthonormal rotations. -/
theorem frame_normalization (c s : ℝ) (h : frame c s) :
    let r := Real.sqrt (c^2+s^2)
    0 < r ∧ (c/r)^2+(s/r)^2 = 1 ∧
      ∀ x y : Point2,
        (SameSign (turnProd x (c/r) (s/r)) (turnProd y (c/r) (s/r)) ↔
         SameSign (turnProd x c s) (turnProd y c s)) := by
  change 0 < c^2+s^2 at h
  let r := Real.sqrt (c^2+s^2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hsquare : r^2 = c^2+s^2 := Real.sq_sqrt (le_of_lt h)
  refine ⟨hr, ?_, ?_⟩
  · change (c/r)^2+(s/r)^2 = 1
    field_simp [hr0]
    nlinarith [hsquare]
  · intro x y
    rw [turnProd_div x c s r hr0, turnProd_div y c s r hr0]
    exact sameSign_pos_div _ _ _ (sq_pos_of_pos hr)


lemma lagrange (x y : Point2) :
    dot2 x y ^ 2 + cross2 x y ^ 2 = norm2 x * norm2 y := by
  dsimp [dot2, cross2, norm2]
  ring

lemma product_identity (x y : Point2) (c s : ℝ) :
    norm2 x ^ 2 * turnProd y c s =
      (dot2 x y ^ 2 - cross2 x y ^ 2) * turnProd x c s +
      (dot2 x y * cross2 x y) *
        ((c*x.1+s*x.2)^2 - (-s*x.1+c*x.2)^2) := by
  dsimp [dot2, cross2, norm2, turnProd]
  ring

lemma tilt_norm (x : Point2) (t : ℝ) :
    tiltC x t ^ 2 + tiltS x t ^ 2 = (1+t^2)*norm2 x := by
  dsimp [tiltC, tiltS, norm2]
  ring

lemma tilt_self (x : Point2) (t : ℝ) :
    turnProd x (tiltC x t) (tiltS x t) = -t * norm2 x ^ 2 := by
  dsimp [turnProd, tiltC, tiltS, norm2]
  ring

lemma tilt_other (x y : Point2) (t : ℝ) :
    turnProd y (tiltC x t) (tiltS x t) =
      (dot2 x y * cross2 x y)*(1-t^2) +
      t*(cross2 x y ^ 2 - dot2 x y ^ 2) := by
  dsimp [turnProd, tiltC, tiltS, dot2, cross2]
  ring

/-- The explicit rational perturbations retain the nonzero second product's sign. -/
lemma rational_tilt_sign (r q : ℝ) (hr : r ≠ 0) :
    let d := 1+r^2+q^2
    0 < r*(r*(1-(r/(4*d))^2)+(r/(4*d))*q) ∧
    0 < r*(r*(1-(-r/(4*d))^2)+(-r/(4*d))*q) := by
  dsimp
  let d : ℝ := 1+r^2+q^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by dsimp [d]; nlinarith [sq_nonneg r, sq_nonneg q]
  have hr2 : r^2 ≤ d := by dsimp [d]; nlinarith [sq_nonneg q]
  have hqp : q ≤ d := by dsimp [d]; nlinarith [sq_nonneg r, sq_nonneg (q-1/2)]
  have hqm : -q ≤ d := by dsimp [d]; nlinarith [sq_nonneg r, sq_nonneg (q+1/2)]
  have hp : 0 < 16*d^2-r^2+4*d*q := by
    have h := mul_nonneg (le_of_lt hd) (show 0 ≤ d+q by linarith)
    nlinarith [sq_nonneg (d-1)]
  have hm : 0 < 16*d^2-r^2-4*d*q := by
    have h := mul_nonneg (le_of_lt hd) (show 0 ≤ d-q by linarith)
    nlinarith [sq_nonneg (d-1)]
  have hrp : 0 < r^2 := sq_pos_of_ne_zero hr
  have heq₁ :
      (16*d^2)*(r*(r*(1-(r/(4*d))^2)+(r/(4*d))*q)) =
        r^2*(16*d^2-r^2+4*d*q) := by
    field_simp [ne_of_gt hd]
    <;> ring
  have heq₂ :
      (16*d^2)*(r*(r*(1-(-r/(4*d))^2)+(-r/(4*d))*q)) =
        r^2*(16*d^2-r^2-4*d*q) := by
    field_simp [ne_of_gt hd]
    <;> ring
  have hpos₁ := mul_pos hrp hp
  have hpos₂ := mul_pos hrp hm
  have hden : 0 < 16*d^2 := by positivity
  change 0 < r*(r*(1-(r/(4*d))^2)+(r/(4*d))*q) ∧
    0 < r*(r*(1-(-r/(4*d))^2)+(-r/(4*d))*q)
  constructor
  · apply (mul_pos_iff_of_pos_left hden).mp
    rw [heq₁]
    exact hpos₁
  · apply (mul_pos_iff_of_pos_left hden).mp
    rw [heq₂]
    exact hpos₂

/-- Construct two nodal-free conformal frames with different coassignments. -/
theorem rotation_witnesses (x y : Point2) (hx : 0 < norm2 x)
    (hr : dot2 x y * cross2 x y ≠ 0) :
    ∃ c s c' s', Generic x y c s ∧ Generic x y c' s' ∧
      SameSign (turnProd x c s) (turnProd y c s) ∧
      ¬SameSign (turnProd x c' s') (turnProd y c' s') := by
  let r := dot2 x y * cross2 x y
  let q := cross2 x y ^ 2 - dot2 x y ^ 2
  let d := 1+r^2+q^2
  let t := r/(4*d)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : t ≠ 0 := div_ne_zero hr (by positivity)
  have hs : 0 < r*(r*(1-t^2)+t*q) ∧
      0 < r*(r*(1-(-t)^2)+(-t)*q) := by
    simpa only [t, d, neg_div] using rational_tilt_sign r q hr
  have hx2 : 0 < norm2 x ^ 2 := sq_pos_of_pos hx
  have hf (a : ℝ) : frame (tiltC x a) (tiltS x a) := by
    unfold frame
    rw [tilt_norm]
    exact mul_pos (by positivity) hx
  have heq₁ :
      turnProd x (tiltC x t) (tiltS x t) *
        turnProd y (tiltC x t) (tiltS x t) =
        -(norm2 x ^ 2/(4*d)) * (r*(r*(1-t^2)+t*q)) := by
    rw [tilt_self, tilt_other]
    dsimp [t, r, q, d]
    ring
  have heq₂ :
      turnProd x (tiltC x (-t)) (tiltS x (-t)) *
        turnProd y (tiltC x (-t)) (tiltS x (-t)) =
        (norm2 x ^ 2/(4*d)) * (r*(r*(1-(-t)^2)+(-t)*q)) := by
    rw [tilt_self, tilt_other]
    dsimp [t, r, q, d]
    ring
  have hcoef : 0 < norm2 x ^ 2/(4*d) := div_pos hx2 (by positivity)
  have hneg : turnProd x (tiltC x t) (tiltS x t) *
      turnProd y (tiltC x t) (tiltS x t) < 0 := by
    rw [heq₁]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hcoef) hs.1
  have hpos : 0 < turnProd x (tiltC x (-t)) (tiltS x (-t)) *
      turnProd y (tiltC x (-t)) (tiltS x (-t)) := by
    rw [heq₂]
    exact mul_pos hcoef hs.2
  have gn : Generic x y (tiltC x t) (tiltS x t) :=
    ⟨hf t, left_ne_zero_of_mul (ne_of_lt hneg), right_ne_zero_of_mul (ne_of_lt hneg)⟩
  have gp : Generic x y (tiltC x (-t)) (tiltS x (-t)) :=
    ⟨hf (-t), left_ne_zero_of_mul (ne_of_gt hpos), right_ne_zero_of_mul (ne_of_gt hpos)⟩
  refine ⟨tiltC x (-t), tiltS x (-t), tiltC x t, tiltS x t, gp, gn,
    sameSign_of_mul_pos hpos, ?_⟩
  intro h
  have := (sameSign_iff_mul_pos gn.2.1 gn.2.2).mp h
  linarith

lemma generic_same_when_cross_zero (x y : Point2)
    (hx : 0 < norm2 x) (hy : 0 < norm2 y) (hcross : cross2 x y = 0)
    (c s : ℝ) (hg : Generic x y c s) :
    SameSign (turnProd x c s) (turnProd y c s) := by
  have hlag := lagrange x y
  have hdot : 0 < dot2 x y ^ 2 := by
    have h := mul_pos hx hy
    rw [hcross] at hlag
    nlinarith
  have hp := product_identity x y c s
  rw [hcross] at hp
  have heq : norm2 x ^ 2 *
      (turnProd x c s * turnProd y c s) =
      dot2 x y ^ 2 * turnProd x c s ^ 2 := by linear_combination (turnProd x c s) * hp
  have hright := mul_pos hdot (sq_pos_of_ne_zero hg.2.1)
  have hleft : 0 < norm2 x ^ 2 := sq_pos_of_pos hx
  apply sameSign_of_mul_pos
  apply (mul_pos_iff_of_pos_left hleft).mp
  rw [heq]
  exact hright

lemma generic_different_when_dot_zero (x y : Point2)
    (hx : 0 < norm2 x) (hy : 0 < norm2 y) (hdot : dot2 x y = 0)
    (c s : ℝ) (hg : Generic x y c s) :
    ¬SameSign (turnProd x c s) (turnProd y c s) := by
  have hlag := lagrange x y
  have hcross : 0 < cross2 x y ^ 2 := by
    have h := mul_pos hx hy
    rw [hdot] at hlag
    nlinarith
  have hp := product_identity x y c s
  rw [hdot] at hp
  have heq : norm2 x ^ 2 *
      (turnProd x c s * turnProd y c s) =
      -(cross2 x y ^ 2 * turnProd x c s ^ 2) := by linear_combination (turnProd x c s) * hp
  have hright := mul_pos hcross (sq_pos_of_ne_zero hg.2.1)
  have hleft : 0 < norm2 x ^ 2 := sq_pos_of_pos hx
  intro h
  have hprod := (sameSign_iff_mul_pos hg.2.1 hg.2.2).mp h
  have hpos := mul_pos hleft hprod
  linarith

/-- Exact nodal-free rank-two criterion, not merely a sign-flip warning. -/
theorem generic_stable_iff (x y : Point2) (hx : 0 < norm2 x)
    (hy : 0 < norm2 y) :
    GenericStable x y ↔ dot2 x y * cross2 x y = 0 := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨c,s,c',s',hg,hg',hyes,hno⟩ := rotation_witnesses x y hx hr
    exact hno ((h c s c' s' hg hg').mp hyes)
  · intro h c s c' s' hg hg'
    rcases mul_eq_zero.mp h with hd | hc
    · have h₁ := generic_different_when_dot_zero x y hx hy hd c s hg
      have h₂ := generic_different_when_dot_zero x y hx hy hd c' s' hg'
      exact iff_of_false h₁ h₂
    · have h₁ := generic_same_when_cross_zero x y hx hy hc c s hg
      have h₂ := generic_same_when_cross_zero x y hx hy hc c' s' hg'
      exact iff_of_true h₁ h₂

/-- Direct finite-data pairwise test; valid for every finite number of points. -/
theorem finite_partition_test {E : Type*} (X : E → Point2)
    (hX : ∀ e, 0 < norm2 (X e)) :
    (∀ e f, GenericStable (X e) (X f)) ↔
      ∀ e f, dot2 (X e) (X f) * cross2 (X e) (X f) = 0 := by
  constructor
  · intro h e f
    exact (generic_stable_iff (X e) (X f) (hX e) (hX f)).mp (h e f)
  · intro h e f
    exact (generic_stable_iff (X e) (X f) (hX e) (hX f)).mpr (h e f)


lemma cross_transport (x y z : Point2) :
    norm2 x * cross2 y z = dot2 x y * cross2 x z - cross2 x y * dot2 x z := by
  dsimp [norm2, dot2, cross2]
  ring

lemma dot_transport (x y z : Point2) :
    norm2 x * dot2 y z = dot2 x y * dot2 x z + cross2 x y * cross2 x z := by
  dsimp [norm2, dot2, cross2]
  ring

lemma two_lines_pair (x y z : Point2) (hx : 0 < norm2 x)
    (hy : dot2 x y * cross2 x y = 0)
    (hz : dot2 x z * cross2 x z = 0) :
    dot2 y z * cross2 y z = 0 := by
  have hc := cross_transport x y z
  have hd := dot_transport x y z
  have hn : norm2 x ≠ 0 := ne_of_gt hx
  rcases mul_eq_zero.mp hy with hy | hy <;>
    rcases mul_eq_zero.mp hz with hz | hz
  · have hzero : norm2 x * cross2 y z = 0 := by rw [hc, hy, hz]; ring
    have := (mul_eq_zero.mp hzero).resolve_left hn
    simp [this]
  · have hzero : norm2 x * dot2 y z = 0 := by rw [hd, hy, hz]; ring
    have := (mul_eq_zero.mp hzero).resolve_left hn
    simp [this]
  · have hzero : norm2 x * dot2 y z = 0 := by rw [hd, hy, hz]; ring
    have := (mul_eq_zero.mp hzero).resolve_left hn
    simp [this]
  · have hzero : norm2 x * cross2 y z = 0 := by rw [hc, hy, hz]; ring
    have := (mul_eq_zero.mp hzero).resolve_left hn
    simp [this]

/-- One nonzero reference row gives an exact linear-time two-line test. -/
theorem finite_two_lines_iff {E : Type*} (X : E → Point2) (r : E)
    (hX : ∀ e, 0 < norm2 (X e)) :
    (∀ e f, GenericStable (X e) (X f)) ↔
      ∀ e, dot2 (X r) (X e) * cross2 (X r) (X e) = 0 := by
  constructor
  · intro h e
    exact (generic_stable_iff (X r) (X e) (hX r) (hX e)).mp (h r e)
  · intro h e f
    apply (generic_stable_iff (X e) (X f) (hX e) (hX f)).mpr
    exact two_lines_pair (X r) (X e) (X f) (hX r) (h e) (h f)

end SpectralPartitions
