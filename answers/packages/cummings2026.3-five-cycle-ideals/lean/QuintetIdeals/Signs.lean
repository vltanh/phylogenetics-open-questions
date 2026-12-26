module

public import QuintetIdeals.SignsDefs

@[expose] public noncomputable section

namespace QuintetIdeals

theorem real_factorization (s b t v y m K M Q : ℝ) (hs : s ≠ 0)
    (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y) :
    residuals s b t v y m K =
      (s^2*t^2*(M-m), s^6*t^6*(K+2*m-3*M-Q*M^3), (-s)^3*v^3*(K-m-Q*m^3)) := by
  have hY : Q*M^3*t^6 = y*b^3*v^6 := by
    calc
      _ = Q*(M*t^2)^3 := by ring
      _ = _ := by rw [hM,← hQ]; ring
  unfold residuals
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp
    apply (div_eq_iff hs).mpr
    linear_combination -(s^3) * hM
  · dsimp
    apply (div_eq_iff hs).mpr
    linear_combination (3*s^7*t^4) * hM + s^7 * hY
  dsimp
  apply (div_eq_iff hs).mpr
  linear_combination -(s^4*m^3) * hQ

private lemma positive_factor (Q m M : ℝ) (hQ : 0 < Q) :
    0 < 3 + Q*(m^2+m*M+M^2) := by
  have h : 0 ≤ m^2+m*M+M^2 := by nlinarith [sq_nonneg (m+M),sq_nonneg m,sq_nonneg M]
  positivity

theorem real_intersection (s b t v y m K M Q : ℝ) (hs : s ≠ 0)
    (ht : 0 < t) (hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y) :
    let z := residuals s b t v y m K
    ((z.1 = 0 ∧ z.2.1 = 0) ∨ (z.1 = 0 ∧ z.2.2 = 0) ∨ (z.2.1 = 0 ∧ z.2.2 = 0)) ↔
      m = M ∧ K = M + Q*M^3 := by
  dsimp only
  rw [real_factorization _ _ _ _ _ _ _ M Q hs hM hQ]
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
    pow_eq_zero_iff (by decide : 3 ≠ 0),pow_eq_zero_iff (by decide : 6 ≠ 0),
    hs,ht.ne',hv.ne',neg_eq_zero,false_or]
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩)
    · constructor <;> linarith
    · have : M = m := sub_eq_zero.mp h
      subst m
      exact ⟨rfl,by linarith⟩
    have hh : (m-M)*(3+Q*(m^2+m*M+M^2)) = 0 := by linear_combination h-h'
    have : m = M := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (positive_factor Q m M hq).ne')
    exact ⟨this,by linarith⟩
  rintro ⟨rfl,rfl⟩
  left
  constructor <;> ring

theorem signs0 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (hv : 0 < v) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : m = M) (hp : K < M + Q*M^3) :
    let z := residuals s b t v y m K
    z.1 = 0 ∧ z.2.1 < 0 ∧ z.2.2 < 0 := by
  dsimp only
  rw [real_factorization _ _ _ _ _ _ _ M Q hs.ne hM hQ]
  dsimp only
  have hn : 0 < -s := neg_pos.mpr hs
  have hs' : s ≠ 0 := hs.ne
  subst m
  refine ⟨by ring,mul_neg_of_pos_of_neg (by positivity) ?_,mul_neg_of_pos_of_neg (by positivity) ?_⟩
  all_goals linarith

theorem signs4 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : m < M) (hp : K = 3*M+Q*M^3-2*m) :
    let z := residuals s b t v y m K
    0 < z.1 ∧ z.2.1 = 0 ∧ 0 < z.2.2 := by
  dsimp only
  rw [real_factorization _ _ _ _ _ _ _ M Q hs.ne hM hQ]
  dsimp only
  have hn : 0 < -s := neg_pos.mpr hs
  have hs' : s ≠ 0 := hs.ne
  refine ⟨mul_pos (by positivity) (sub_pos.mpr hm),?_,mul_pos (by positivity) ?_⟩
  · rw [hp]
    ring
  have h := mul_pos (sub_pos.mpr hm) (positive_factor Q m M hq)
  rw [show K-m-Q*m^3 = (M-m)*(3+Q*(m^2+m*M+M^2)) by rw [hp]; ring]
  exact h

theorem signs5 (s b t v y m K M Q : ℝ) (hs : s < 0)
    (ht : 0 < t) (_hv : 0 < v) (hq : 0 < Q) (hM : M*t^2 = b*v^3) (hQ : Q*v^3 = y)
    (hm : M < m) (hp : K = m + Q*m^3) :
    let z := residuals s b t v y m K
    z.1 < 0 ∧ 0 < z.2.1 ∧ z.2.2 = 0 := by
  dsimp only
  rw [real_factorization _ _ _ _ _ _ _ M Q hs.ne hM hQ]
  dsimp only
  have hn : 0 < -s := neg_pos.mpr hs
  have hs' : s ≠ 0 := hs.ne
  refine ⟨mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hm),mul_pos (by positivity) ?_,?_⟩
  · rw [show K+2*m-3*M-Q*M^3 = (m-M)*(3+Q*(m^2+m*M+M^2)) by rw [hp]; ring]
    exact mul_pos (sub_pos.mpr hm) (positive_factor Q m M hq)
  rw [hp]
  ring

/-- Strict sign table at positive stochastic parameters. The BC row uses r<x. -/
theorem stochastic_table (b t y r x z : ℝ) (hb : 0 < b) (hb' : b < 1) (ht : 0 < t)
    (hy : 0 < y) (hr : 0 < r) (hx : r < x) (hz : z < 1) :
    let v := t*r
    let M := b*t*r^3
    let m₄ := M*(z+2)/3
    let m₅ := b*v*x^2
    let B := residuals (b-1) b t v y M (z*(M + y*b^3*r^6))
    let AB := residuals (b-1) b t v y m₄ (3*M + y*b^3*r^6 - 2*m₄)
    let BC := residuals (b-1) b t v y m₅ (m₅ + y*b^3*x^6)
    (B.1 = 0 ∧ B.2.1 < 0 ∧ B.2.2 < 0) ∧
    (0 < AB.1 ∧ AB.2.1 = 0 ∧ 0 < AB.2.2) ∧
    (BC.1 < 0 ∧ 0 < BC.2.1 ∧ BC.2.2 = 0) := by
  dsimp only
  let v := t*r
  let M := b*t*r^3
  let Q := y/v^3
  have hs := sub_neg.mpr hb'
  have hv : 0 < v := mul_pos ht hr
  have hq : 0 < Q := div_pos hy (pow_pos hv _)
  have hm : 0 < M := by unfold M; positivity
  have hM : M*t^2 = b*v^3 := by unfold M v; ring
  have hQ : Q*v^3 = y := div_mul_cancel₀ _ (pow_ne_zero _ hv.ne')
  have hY : Q*M^3 = y*b^3*r^6 := by
    rw [← hQ]
    unfold M v
    ring
  refine ⟨signs0 _ _ _ _ _ _ _ M Q hs ht hv hM hQ rfl ?_,
    signs4 _ _ _ _ _ _ _ M Q hs ht hv hq hM hQ ?_ ?_,
    signs5 _ _ _ _ _ _ _ M Q hs ht hv hq hM hQ ?_ ?_⟩
  · rw [hY]
    exact mul_lt_of_lt_one_left (by positivity) hz
  · change M*(z+2)/3 < M
    nlinarith
  · rw [hY]
  · change M < b*v*x^2
    rw [show M = b*v*r^2 by unfold M v; ring]
    exact mul_lt_mul_of_pos_left (by nlinarith) (mul_pos hb hv)
  rw [show Q*(b*(t*r)*x^2)^3 = y*b^3*x^6 by rw [← hQ]; unfold v; ring]

/-- Residuals of the affine and graph invariants distinguishing other root locations. -/
theorem exterior_signs (b v y x z ε : ℝ) (hb : 0 < b) (hv : 0 < v) (hy : 0 < y)
    (hx : 0 < x) (hx' : x < 1) (hz : z < 1) (he : 0 ≤ ε) :
    0 < b*(3*v*(1-x^2)+b^2*y*(1-x^6)) + ε ∧
    (z-1)*(b*v+b^3*y) < 0 ∧
    0 < (1-x^2)*b*(v+z^2*y) := by
  have h2 : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  have h6 : 0 < 1-x^6 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  exact ⟨by positivity,mul_neg_of_neg_of_pos (sub_neg.mpr hz) (by positivity),by positivity⟩

end QuintetIdeals
