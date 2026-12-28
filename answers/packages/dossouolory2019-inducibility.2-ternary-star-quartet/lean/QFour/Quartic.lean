import QFour.Defs

/-! A homogeneous certificate for the centroid optimization.  The proof also
gives a quantitative gap, so the equality case does not require a separate
calculus or compactness argument.  This is a manually reviewed Lean draft;
no elaboration or kernel check has been run. -/

namespace QFour

private def gap (N x y z : ℝ) : ℝ :=
  36*N^2*(x^2+y^2+z^2)-324*N*x*y*z-
    33*(x^4+y^4+z^4)+114*(x^2*y^2+x^2*z^2+y^2*z^2)

private lemma hadamard_cap (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    |a+b-c-d|+|a+c-b-d|+|a+d-b-c| ≤ N := by
  rcases le_total 0 (a+b-c-d) with hx | hx <;>
    rcases le_total 0 (a+c-b-d) with hy | hy <;>
    rcases le_total 0 (a+d-b-c) with hz | hz
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz]
    linarith
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz]
    linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz]
    linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hz]
    linarith

private lemma fourth_abs (x : ℝ) : |x|^4=x^4 := by
  calc
    |x|^4 = (|x|^2)^2 := by ring
    _ = (x^2)^2 := by rw [sq_abs]
    _ = x^4 := by ring

private lemma gap_abs_le (N x y z : ℝ) (hN : 0 ≤ N) :
    gap N |x| |y| |z| ≤ gap N x y z := by
  have hp : x*y*z ≤ |x| * |y| * |z| := by
    simpa only [abs_mul] using (le_abs_self (x*y*z))
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 324*N by positivity)
  unfold gap
  simp only [sq_abs, fourth_abs]
  nlinarith only [hm]

private lemma gap_lower_bound (N x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcap : x+y+z ≤ N) :
    3*(x+y+z)^4 ≤ gap N x y z := by
  let t := x+y+z
  let s := x^2+y^2+z^2
  let q := x*y+x*z+y*z
  let r := x*y*z
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hNt : 0 ≤ N-t := sub_nonneg.mpr hcap
  have hN : 0 ≤ N := le_trans ht hcap
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs_minus_q : 0 ≤ s-q := by
    dsimp [s,q]
    nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  have htq : 0 ≤ t*q-9*r := by
    calc
      0 ≤ x*(y-z)^2+y*(z-x)^2+z*(x-y)^2 := by positivity
      _ = t*q-9*r := by dsimp [t,q,r]; ring
  have hts : 0 ≤ t*s-9*r := by
    calc
      0 ≤ t*(s-q)+(t*q-9*r) :=
        add_nonneg (mul_nonneg ht hs_minus_q) htq
      _ = t*s-9*r := by ring
  have hq : 0 ≤ q^2-3*t*r := by
    calc
      0 ≤ ((x*y-y*z)^2+(y*z-z*x)^2+(z*x-x*y)^2)/2 := by positivity
      _ = q^2-3*t*r := by dsimp [t,q,r]; ring
  have hid : gap N x y z =
      36*N*(N-t)*s+36*(N-t)*(t*s-9*r)+3*t^4+
        60*t*(t*q-9*r)+48*(q^2-3*t*r) := by
    dsimp [gap,t,s,q,r]
    ring
  have h₁ : 0 ≤ 36*N*(N-t)*s := by positivity
  have h₂ : 0 ≤ 36*(N-t)*(t*s-9*r) :=
    mul_nonneg (by positivity) hts
  have h₄ : 0 ≤ 60*t*(t*q-9*r) :=
    mul_nonneg (by positivity) htq
  have h₅ : 0 ≤ 48*(q^2-3*t*r) :=
    mul_nonneg (by norm_num) hq
  change 3*t^4 ≤ gap N x y z
  rw [hid]
  linarith only [h₁,h₂,h₄,h₅]

/-- A quantitative centroid inequality.  All masses may be zero. -/
theorem central_quartic_stability (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    B N a+B N b+B N c+B N d+a*b*c*d+
      3*(|a+b-c-d|+|a+c-b-d|+|a+d-b-c|)^4/9984 ≤
        59*N^4/9984 := by
  have hN : 0 ≤ N := by linarith
  have hcap := hadamard_cap N a b c d ha hb hc hd hs ha' hb' hc' hd'
  have hg := gap_lower_bound N |a+b-c-d| |a+c-b-d| |a+d-b-c|
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hcap
  have hm := gap_abs_le N (a+b-c-d) (a+c-b-d) (a+d-b-c) hN
  have hid : 59*N^4-9984*(B N a+B N b+B N c+B N d+a*b*c*d)=
      gap N (a+b-c-d) (a+c-b-d) (a+d-b-c) := by
    rw [← hs]
    unfold B gap
    ring
  have hbnd := le_trans hg hm
  rw [← hid] at hbnd
  linarith only [hbnd]

/-- The four-branch extremum on the centroid polytope. -/
theorem central_quartic (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    B N a+B N b+B N c+B N d+a*b*c*d ≤ 59*N^4/9984 := by
  have h := central_quartic_stability N a b c d ha hb hc hd hs ha' hb' hc' hd'
  have hp : 0 ≤ 3*(|a+b-c-d|+|a+c-b-d|+|a+d-b-c|)^4/9984 := by
    positivity
  linarith only [h,hp]

/-- Equality forces four equal branch masses, including the zero case. -/
theorem central_quartic_eq_iff (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    (B N a+B N b+B N c+B N d+a*b*c*d=59*N^4/9984) ↔
      a=N/4 ∧ b=N/4 ∧ c=N/4 ∧ d=N/4 := by
  constructor
  · intro heq
    have h := central_quartic_stability N a b c d ha hb hc hd hs ha' hb' hc' hd'
    let t := |a+b-c-d|+|a+c-b-d|+|a+d-b-c|
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht4 : t^4=0 := by
      apply le_antisymm
      · dsimp [t]
        linarith only [h,heq]
      · exact pow_nonneg ht 4
    have ht0 : t=0 := eq_zero_of_pow_eq_zero ht4
    have hx : a+b-c-d=0 := abs_eq_zero.mp (by
      have h₁ := abs_nonneg (a+b-c-d)
      have h₂ := abs_nonneg (a+c-b-d)
      have h₃ := abs_nonneg (a+d-b-c)
      dsimp [t] at ht0
      linarith only [ht0,h₁,h₂,h₃])
    have hy : a+c-b-d=0 := abs_eq_zero.mp (by
      have h₁ := abs_nonneg (a+b-c-d)
      have h₂ := abs_nonneg (a+c-b-d)
      have h₃ := abs_nonneg (a+d-b-c)
      dsimp [t] at ht0
      linarith only [ht0,h₁,h₂,h₃])
    have hz : a+d-b-c=0 := abs_eq_zero.mp (by
      have h₁ := abs_nonneg (a+b-c-d)
      have h₂ := abs_nonneg (a+c-b-d)
      have h₃ := abs_nonneg (a+d-b-c)
      dsimp [t] at ht0
      linarith only [ht0,h₁,h₂,h₃])
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hae,hbe,hce,hde⟩
    rw [hae,hbe,hce,hde]
    unfold B
    ring

end QFour
