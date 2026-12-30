module

public import TransversalRooting.Defs

@[expose] public section

namespace TransversalRooting


private lemma pos_read (q : Slice) (b t y n x : ℝ)
    (hs : 0 < q.s) (hb : b < 1) (ht : 0 < t)
    (h : PositiveRow q b t y n x) :
    readSide q = if n < b*t*x^3 then (4, 0)
    else if b*t*x^3 < n then (5, 0)
    else (0, q.k / (b*x^3*(t+b^2*x^3*y))) := by
  obtain ⟨ha, he, hc, hd, hf⟩ := h
  have hy : (q.d - q.a) / (q.b - 1) = y := by
    rw [hd, ha, he, div_eq_iff (by linarith : b - 1 ≠ 0)]
    ring
  have hn : q.a - y = n := by rw [ha]; ring
  have ht' : q.c + n = t := by rw [hc]; ring
  have hx : (q.f + n) / t = x := by
    rw [hf, div_eq_iff ht.ne']
    ring
  simp only [readSide, ite_eq_right (ne_of_gt hs), ite_eq_right (not_lt_of_ge hs.le), hy, hn, ht', hx]
  rw [he]

private lemma power_lt_one (x : ℝ) (hx : 0 < x) (h : x < 1) (n : ℕ) (hn : n ≠ 0) :
    x^n < 1 := pow_lt_one₀ hx.le h hn

/-- Pendant root at B. The zero residual identifies this row and k recovers its depth. -/
theorem decode_B (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hz' : z < 1)
    (hs : q.s = b*(3*t*x*(1-x^2) + t*x^3*(1-z) + b^2*y*(1-z*x^6)))
    (h : PositiveRow q b t y (b*t*x^3) x)
    (hk : q.k = z*b*x^3*(t+b^2*x^3*y)) :
    0 < q.s ∧ readSide q = (0, z) := by
  have hs' : 0 < q.s := by
    have h1 := sub_pos.mpr (power_lt_one x hx hx' 2 (by decide))
    have h2 := sub_pos.mpr hz'
    have h3 : 0 < 1-z*x^6 :=
      sub_pos.mpr ((mul_lt_of_lt_one_right hz (power_lt_one x hx hx' 6 (by decide))).trans hz')
    rw [hs]
    positivity
  refine ⟨hs', ?_⟩
  rw [pos_read _ _ _ _ _ _ hs' hb' ht h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  congr 1
  rw [div_eq_iff (by positivity), hk]
  ring

/-- Pendant root at C. The contrast is negative and w/g recovers its depth. -/
theorem decode_C (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (ht : 0 < t) (hy : 0 < y) (hx : 0 < x) (hz' : z < 1)
    (hg : q.g = b*(t*x+b^2*y)) (hs : q.s = (z-1)*q.g) (hw : q.w = z*q.g) :
    q.s < 0 ∧ readSide q = (1, z) := by
  have hg' : 0 < q.g := by rw [hg]; positivity
  have hs' : q.s < 0 := by rw [hs]; exact mul_neg_of_neg_of_pos (by linarith) hg'
  refine ⟨hs', ?_⟩
  simp only [readSide, ite_eq_right hs'.ne, ite_eq_left hs']
  rw [hw, mul_div_cancel_right₀ _ hg'.ne']

/-- Cycle root between A and B. The residual is negative. -/
theorem decode_AB (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz' : z < 1)
    (hs : q.s = b*(3*t*x*(1-x^2) + b^2*y*(1-x^6)))
    (h : PositiveRow q b t y (b*t*x^3*((z+2)/3)) x) :
    0 < q.s ∧ readSide q = (4, 0) := by
  have hs' : 0 < q.s := by
    have h1 := sub_pos.mpr (power_lt_one x hx hx' 2 (by decide))
    have h2 := sub_pos.mpr (power_lt_one x hx hx' 6 (by decide))
    rw [hs]
    positivity
  have hr : b*t*x^3*((z+2)/3) < b*t*x^3 := by
    exact mul_lt_of_lt_one_right (by positivity) (by linarith)
  exact ⟨hs', by rw [pos_read _ _ _ _ _ _ hs' hb' ht h, ite_eq_left hr]⟩

/-- Cycle root between B and C. The residual is positive. -/
theorem decode_BC (q : Slice) (b t y x z : ℝ)
    (hb : 0 < b) (hb' : b < 1) (ht : 0 < t) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : 0 < z) (hz' : z < 1)
    (hs : q.s = b*(3*t*z*x*(1-x^2) + b^2*y*(1-x^6)))
    (h : PositiveRow q b t y (b*t*z*x^3) (z*x)) :
    0 < q.s ∧ readSide q = (5, 0) := by
  have hs' : 0 < q.s := by
    have h1 := sub_pos.mpr (power_lt_one x hx hx' 2 (by decide))
    have h2 := sub_pos.mpr (power_lt_one x hx hx' 6 (by decide))
    rw [hs]
    positivity
  have hr : b*t*(z*x)^3 < b*t*z*x^3 := by
    have hh := sub_pos.mpr (power_lt_one z hz hz' 2 (by decide))
    apply sub_pos.mp
    rw [show b*t*z*x^3 - b*t*(z*x)^3 = b*t*z*x^3*(1-z^2) by ring]
    positivity
  exact ⟨hs', by rw [pos_read _ _ _ _ _ _ hs' hb' ht h, ite_eq_right hr.not_gt, ite_eq_left hr]⟩

/-- A zero contrast in each orientation identifies the central cycle root. -/
theorem decode_CD (q r : Slice) (hq : q.s = 0) (hr : r.s = 0) :
    readBoth q r = (6, 0) := by
  simp [readBoth, hq, readSide, hr, reverseIndex]

/-- The decoder in either orientation, with reversal preserving the numerical output. -/
theorem decode_orientation (q r : Slice) (i : ℕ) (z : ℝ)
    (hq : q.s ≠ 0) (hr : r.s = 0) (hd : readSide q = (i, z)) :
    readBoth q r = (i, z) ∧ readBoth r q = (reverseIndex i, z) := by
  simp [readBoth, hq, hr, hd]

end TransversalRooting
