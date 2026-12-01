module
public import QuartetFit.Defs
public noncomputable section
namespace QuartetFit
open Filter Topology

private def rotate (x : Data) : Data := ![-x 3,x 0,-x 1,x 2,-x 4,-x 5]
private def perm6 (f : Fin 6 → Fin 6) (h : Function.Bijective f) := Equiv.ofBijective f h

private theorem rotate_score (g : Gauge) (x : Data) : g.score (rotate x) = g.score x := by
  apply g.symm x _ (perm6 ![3,0,1,2,4,5] (by decide))
  intro i
  fin_cases i <;> simp [rotate, perm6]

theorem basic_contrast (g : Gauge) (x : Data) :
    width g * |A x - B x| ≤ 4 * g.score x := by
  have h : (A x-B x) • direction = x + rotate x + rotate (rotate x) + rotate (rotate (rotate x)) := by
    ext i
    fin_cases i <;> simp [direction, rotate, A, B, Matrix.vecHead, Matrix.vecTail] <;> ring
  have tri := g.triangle (x+rotate x+rotate (rotate x)) (rotate (rotate (rotate x)))
  rw [← h, g.scale] at tri
  have t₂ := g.triangle (x+rotate x) (rotate (rotate x))
  have t₁ := g.triangle x (rotate x)
  simp only [rotate_score] at tri t₂ t₁
  unfold width
  linarith

theorem width_pos (g : Gauge) : 0 < width g := by
  apply g.pos
  intro h
  have z := congrFun h 0
  norm_num [direction] at z

theorem cross_contrasts (g : Gauge) (x : Data) :
    width g * |C x-B x| ≤ 4*g.score x ∧ width g * |C x-A x| ≤ 4*g.score x := by
  let u : Data := ![x 4,x 5,x 2,x 3,x 0,x 1]
  let v : Data := ![x 4,x 5,x 0,x 1,x 2,x 3]
  have hu : g.score u = g.score x := by
    apply g.symm x _ (perm6 ![4,5,2,3,0,1] (by decide))
    intro i; fin_cases i <;> rfl
  have hv : g.score v = g.score x := by
    apply g.symm x _ (perm6 ![4,5,0,1,2,3] (by decide))
    intro i; fin_cases i <;> rfl
  constructor
  · simpa [hu,A,B,C,u] using (basic_contrast g u)
  · simpa [hv,A,B,C,v] using (basic_contrast g v)

theorem fit_realizes (x : Data) (hm : MetricInput x) (hab : A x ≤ B x) (hbc : B x ≤ C x) :
    InCone (fit x) := by
  have t₁ := hm (x 0) (x 2) (x 5) (by simp)
  have t₂ := hm (x 0) (x 4) (x 3) (by simp)
  have t₃ := hm (x 1) (x 2) (x 4) (by simp)
  have t₄ := hm (x 1) (x 5) (x 3) (by simp)
  obtain ⟨_,_,_⟩ := t₁
  obtain ⟨_,_,_⟩ := t₂
  obtain ⟨_,_,_⟩ := t₃
  obtain ⟨_,_,_⟩ := t₄
  refine ⟨(2*x 0+x 2+x 4-x 3-x 5)/4,(2*x 0+x 3+x 5-x 2-x 4)/4,
    (2*x 1+x 2+x 5-x 3-x 4)/4,(2*x 1+x 3+x 4-x 2-x 5)/4,
    (B x+C x-2*A x)/4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | linarith | (ext i; fin_cases i <;> simp [fit,paths,delta,A,B,C] <;> ring)

theorem fit_score (g : Gauge) (x : Data) (h : B x ≤ C x) :
    g.score (x-fit x) = width g * delta x := by
  let v : Data := ![0,0,-1,-1,1,1]
  have hv : g.score v = width g := by
    apply g.symm direction _ (perm6 ![4,5,2,3,0,1] (by decide))
    intro i; fin_cases i <;> norm_num [v, direction, perm6]
  have diff : x-fit x = (delta x) • v := by
    ext i; fin_cases i <;> simp [fit,v] <;> ring
  rw [diff,g.scale,hv,abs_of_nonneg (by unfold delta; linarith)]
  ring

theorem proj_bound (g : Gauge) (x y : Data) (hab : A x ≤ B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) : width g * delta x ≤ g.score (x-y) := by
  obtain ⟨h₁,h₂⟩ := cross_contrasts g (x-y)
  have hw := (width_pos g).le
  by_cases hc : C y ≤ B y
  · have hh : C x - B x ≤ |C (x-y) - B (x-y)| := by
      apply le_trans _ (le_abs_self _)
      simp [C,B] at hc ⊢; linarith
    unfold delta; nlinarith [mul_le_mul_of_nonneg_left hh hw]
  · have hcy : C y ≤ A y := by rcases ht with t|t|t <;> grind
    have hh : C x - B x ≤ |C (x-y) - A (x-y)| := by
      apply le_trans _ (le_abs_self _)
      simp [A,B,C] at hcy hab ⊢; linarith
    unfold delta; nlinarith [mul_le_mul_of_nonneg_left hh hw]

theorem strict_split (g : Gauge) (x y : Data) (hab : A x < B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) (hfit : g.score (x-y) ≤ g.score (x-fit x)) : A y < B y ∧ B y = C y := by
  by_contra bad
  have hy : C y ≤ A y := by rcases ht with t|t|t <;> grind
  have hh : C x - A x ≤ |C (x-y) - A (x-y)| := by
    apply le_trans _ (le_abs_self _)
    simp [A,C] at hy ⊢; linarith
  have h₂ := (cross_contrasts g (x-y)).2
  rw [fit_score g x hbc] at hfit
  unfold delta at hfit
  nlinarith [mul_le_mul_of_nonneg_left hh (width_pos g).le,
    mul_pos (width_pos g) (sub_pos.mpr hab)]

theorem recovers (g : Gauge) (x r : Data) (w : ℝ)
    (hB : B r - A r = 2*w) (hC : C r - A r = 2*w)
    (small : g.score (x-r) < width g*w/2) : A x < B x ∧ A x < C x := by
  have h₁ := basic_contrast g (x-r)
  have h₂ := (cross_contrasts g (x-r)).2
  have u : A (x-r)-B (x-r) = A x-B x+2*w := by simp [A,B] at hB ⊢; linarith
  have v : -(C (x-r)-A (x-r)) = A x-C x+2*w := by simp [A,C] at hC ⊢; linarith
  constructor
  · by_contra! h
    have := mul_le_mul_of_nonneg_left (le_abs_self (A (x-r)-B (x-r))) (width_pos g).le
    rw [u] at this h₁
    nlinarith [mul_nonneg (width_pos g).le (sub_nonneg.mpr h)]
  · by_contra! h
    have := mul_le_mul_of_nonneg_left (neg_le_abs (C (x-r)-A (x-r))) (width_pos g).le
    rw [v] at this
    nlinarith [mul_nonneg (width_pos g).le (sub_nonneg.mpr h)]

theorem radius_witness (g : Gauge) (w : ℝ) (hw : 0 < w) :
    let r := paths (2*w) (2*w) (2*w) (2*w) w
    let x := boundary w
    MetricInput x ∧ A x = B x ∧ B x < C x ∧ g.score (x-r) = width g*w/2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    simp [boundary] at h; rcases h with h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> constructor <;> (try constructor) <;> linarith
  · simp [A,B,boundary]
  · simp [B,C,boundary]; linarith
  · have hh : boundary w - paths (2*w) (2*w) (2*w) (2*w) w = (w/2) • direction := by
      ext i; fin_cases i <;> simp [boundary,paths,direction] <;> ring
    rw [hh,g.scale,abs_of_nonneg (by positivity)]
    unfold width; ring

theorem mismatch_region (l s t : ℝ) (hl : 0 < l) (hs : l < s) (ht : 0 < t) (ht' : t < 1) :
    let x := raw l s t
    A x < C x ∧ (B x < A x ↔ 2*l*s < t*(l^2+s^2)) ∧
    (A x = B x ↔ 2*l*s = t*(l^2+s^2)) := by
  simp [A,B,C,raw,mismatch]
  constructor
  · nlinarith [mul_pos (mul_pos hl (lt_trans hl hs)) (sub_pos.mpr ht')]
  · constructor <;> constructor <;> intro h <;> linarith

theorem empirical_margin (x y : Data) (γ : ℝ) (gapA : γ ≤ A x-B x) (gapC : γ ≤ C x-B x)
    (close : ∀ i, |y i-x i| < γ/4) : B y < A y ∧ B y < C y := by
  have h₀ := abs_lt.mp (close 0)
  have h₁ := abs_lt.mp (close 1)
  have h₂ := abs_lt.mp (close 2)
  have h₃ := abs_lt.mp (close 3)
  have h₄ := abs_lt.mp (close 4)
  have h₅ := abs_lt.mp (close 5)
  simp only [A,B,C] at gapA gapC ⊢
  constructor <;> linarith

theorem convergent_pairings (a b c : ℕ → ℝ) (x y z : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds x))
    (hb : Filter.Tendsto b Filter.atTop (nhds y))
    (hc : Filter.Tendsto c Filter.atTop (nhds z))
    (hxy : y < x) (hyz : y < z) :
    ∀ᶠ n in Filter.atTop, b n < a n ∧ b n < c n := by
  exact (hb.eventually_lt ha hxy).and (hb.eventually_lt hc hyz)

theorem corrected_path (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    -Real.log (1-2*mismatch (q*r)) = -Real.log q - Real.log r := by
  have h : 1-2*mismatch (q*r) = q*r := by unfold mismatch; ring
  rw [h, Real.log_mul hq.ne' hr.ne']; ring

theorem finite_example :
    let x := raw (1/4) (3/4) (3/4)
    A x = 104/128 ∧ B x = 98/128 ∧ C x = 110/128 := by
  norm_num [raw,A,B,C,mismatch]

end QuartetFit
