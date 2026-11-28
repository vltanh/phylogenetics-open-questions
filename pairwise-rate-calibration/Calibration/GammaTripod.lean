import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace RateCalibration.GammaTripod

private theorem power_secant (a b q : ℝ) (hab : a < b) (hq : 1 < q) :
    ∃ z ∈ Set.Ioo a b, q * z^(q-1) * (b-a) = b^q-a^q := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^q) (q*x^(q-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hq.le)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^q)
    (fun x => q*x^(q-1)) hab
    ((continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn)
    (fun x _ => hd x)
  exact ⟨z,hz,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he⟩

private theorem above_tangent (u v c q : ℝ) (hq : 1 < q) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (cross : (c ≤ v ∧ v < u) ∨ (u < v ∧ v ≤ c)) :
    q*c^(q-1)*(u-v) < u^q-v^q := by
  rcases cross with ⟨hv,h⟩ | ⟨h,hv⟩
  · obtain ⟨z,hz,he⟩ := power_secant v u q h hq
    have hs := Real.rpow_lt_rpow hc (hv.trans_lt hz.1) (sub_pos.mpr hq)
    rw [← he]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (by linarith)) (by linarith)
  · obtain ⟨z,hz,he⟩ := power_secant u v q h hq
    have hs := Real.rpow_lt_rpow (hu.trans hz.1.le) (hz.2.trans_le hv) (sub_pos.mpr hq)
    have hr := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs (show 0<q by linarith))
      (sub_pos.mpr h)
    linarith only [he,hr]

/-- Matching the average attenuation and crossing once in ordered categories
forces strict separation at every larger power, for any positive weights. -/
theorem weighted_power_gap {ι : Type*} [Fintype ι] (u v w : ι → ℝ) (c q : ℝ)
    (hq : 1 < q) (hc : 0 ≤ c) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 < w i)
    (cross : ∀ i, u i = v i ∨ (c ≤ v i ∧ v i < u i) ∨ (u i < v i ∧ v i ≤ c))
    (different : ∃ i, u i ≠ v i) (matched : ∑ i, w i*u i = ∑ i, w i*v i) :
    (∑ i, w i*(v i)^q) < ∑ i, w i*(u i)^q := by
  let d := q*c^(q-1)
  have strict (i) (hi : u i ≠ v i) : w i*(v i)^q + d*(w i*u i-w i*v i) < w i*(u i)^q := by
    have H := above_tangent (u i) (v i) c q hq hc (hu i) ((cross i).resolve_left hi)
    dsimp [d]
    nlinarith only [mul_lt_mul_of_pos_left H (hw i)]
  obtain ⟨j,hj⟩ := different
  have H : (∑ i, (w i*(v i)^q + d*(w i*u i-w i*v i))) < ∑ i, w i*(u i)^q := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : u i = v i
      · simp [h]
      · exact (strict i h).le
    · exact ⟨j,Finset.mem_univ _,strict j hj⟩
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, matched] using H

/-- The observable equality on a tripod picks at most one shape even when
some pair-mode exposures equal the triple exposure. -/
theorem unique_shape (A B C : ℝ → ℝ) (ha : StrictMono A) (hb : Monotone B)
    (hc : Monotone C) {x y : ℝ}
    (hx : A x+B x+C x=2) (hy : A y+B y+C y=2) : x=y := by
  have total : StrictMono (fun z => A z+B z+C z) := (ha.add_monotone hb).add_monotone hc
  exact total.injective (hx.trans hy.symm)

/-- The two measured mixed moments eliminate the three unknown arm lengths,
without requiring a clock or known decay ratios. -/
theorem mixed_balance (A B C h j k : ℝ) :
    j*(B+C)+k*(B+C)-h*(B+C) =
      (h*A+j*B+k*C-h*(A+B))+(h*A+k*B+j*C-h*(A+C)) := by ring

/-- Either of the two observable order tests follows from the shorter-arm
ratio bound; equality of the short arms only requires h ≤ j+k. -/
theorem mixed_order (A B C h j k : ℝ) (hb : C ≤ B)
    (hj : j ≤ h) (hk : 0 ≤ k) (ratio : (h-j)*B ≤ k*C) :
    h*(A+B) ≤ h*A+j*B+k*C ∧ h*(A+C) ≤ h*A+k*B+j*C := by
  constructor
  · linarith only [ratio]
  · have step := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hj)
    have step' := mul_le_mul_of_nonneg_left hb hk
    linarith only [step,step',ratio]

/-- One right-hand term in the mixed shape equation is nonincreasing. -/
theorem mixed_term_antitone (f g : ℝ → ℝ) (hf : Antitone f) (hg : Monotone g)
    (fpos : ∀ x, 0 ≤ f x) (gb : ∀ x, g x ≤ 1) :
    Antitone (fun x => f x * (1-g x)) := by
  intro a b hab
  exact mul_le_mul (hf hab) (sub_le_sub_left (hg hab) 1)
    (sub_nonneg.mpr (gb b)) (fpos a)

/-- The mixed shape equation admits at most one root when either side of
its monotone comparison is strict. -/
theorem mixed_root_unique (l r : ℝ → ℝ) (hl : Monotone l) (hr : Antitone r)
    (strict : StrictMono l ∨ StrictAnti r) {x y : ℝ} (hx : l x=r x) (hy : l y=r y) :
    x=y := by
  have sep (a b : ℝ) (h : a<b) : l a-r a < l b-r b := by
    rcases strict with left | right
    · linarith only [left h, hr h.le]
    · linarith only [hl h.le, right h]
  rcases lt_trichotomy x y with h | h | h
  · have := sep x y h
    linarith
  · exact h
  · have := sep y x h
    linarith

/-- The two permutations partition exactly three observable pair exposures. -/
theorem nonclock_balance (A B C h j k : ℝ) :
    (h*A+k*B+j*C)+(k*A+j*B+h*C)=h*(A+C)+k*(A+B)+j*(B+C) := by ring

/-- Universal ordering on the whole nonnegative arm cone, including one
zero arm, for a triangle of positive substitution decays. -/
theorem nonclock_order (A B C h j k : ℝ) (hA : B ≤ A) (hB : C ≤ B)
    (pB : 0 < B) (pC : 0 ≤ C) (pk : 0 < k) (kj : k ≤ j) (jh : j ≤ h)
    (triangle : h ≤ j+k) :
    let U := h*A+k*B+j*C
    let V := k*A+j*B+h*C
    let Z := j*(B+C)
    h*(A+C) ≤ U ∧ k*(A+B) ≤ V ∧ Z < U ∧ Z < V ∧
      (h*(A+C) < U ∨ k*(A+B) < V) := by
  dsimp
  have kB := mul_pos pk pB
  have kA := mul_pos pk (pB.trans_le hA)
  have h₁ := mul_nonneg (sub_nonneg.mpr hB) pk.le
  have h₂ := mul_nonneg (sub_nonneg.mpr triangle) pC
  have h₃ := mul_nonneg (sub_nonneg.mpr kj) pB.le
  have h₄ := mul_nonneg (pk.le.trans (kj.trans jh)) pC
  have h₅ := mul_nonneg (sub_nonneg.mpr hA) (pk.le.trans (kj.trans jh))
  have h₆ := mul_nonneg (sub_nonneg.mpr jh) pB.le
  have h₇ := mul_nonneg (sub_nonneg.mpr jh) pC
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  by_cases zero : C = 0
  · left
    subst C
    linarith
  · right
    have := mul_pos (pk.trans_le (kj.trans jh)) (lt_of_le_of_ne pC (Ne.symm zero))
    linarith

/-- A doubly stochastic matrix supported on mode pairs cannot avoid the decay
triangle when the trace lower bound holds. Squared coefficients of
multiplication by a sign-valued fastest mode supply this matrix. -/
theorem stochastic_triangle {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ι → ℝ) (r : ι → ℝ) (h : ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (rows : ∀ i, ∑ j, w i j = 1) (cols : ∀ j, ∑ i, w i j = 1)
    (trace_bound : (Fintype.card ι : ℝ)*h ≤ 2*∑ i, r i) :
    ∃ i j, 0 < w i j ∧ h ≤ r i+r j := by
  classical
  by_contra! no
  have H (i : ι) : (∑ j, w i j*(r i+r j)) < ∑ j, w i j*h := by
    have pos : ∃ j, 0 < w i j := by
      by_contra! n
      have z (j) : w i j = 0 := le_antisymm (n j) (hw i j)
      simpa [z] using rows i
    obtain ⟨j,hj⟩ := pos
    apply Finset.sum_lt_sum
    · intro a _
      by_cases ha : 0 < w i a
      · exact mul_le_mul_of_nonneg_left (no i a ha).le (hw i a)
      · simp [le_antisymm (le_of_not_gt ha) (hw i a)]
    · exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (no i j hj) hj⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have allH := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => (H i).le)
    ⟨i₀,Finset.mem_univ _,H i₀⟩
  have swap : (∑ i, ∑ j, w i j*r j) = ∑ j, ∑ i, w i j*r j := Finset.sum_comm
  simp only [mul_add, Finset.sum_add_distrib] at allH
  rw [swap] at allH
  simp_rw [← Finset.sum_mul, rows, cols, one_mul] at allH
  simp at allH
  linarith

/-- Varying the bridge while preserving the first two tripod exposures
yields an affine half-step in the third tripod equation. -/
theorem quartet_half_step (a C D e : ℝ) :
    a+e+(C-e)+(D-e)=(C+D-2*e)/2 + (a+(C+D)/2) := by ring

/-- A halving identity at a finite fixed point forces a continuous
derivative to be constant on the segment of iteration. -/
theorem halving_rigidity (F : ℝ → ℝ) (c x : ℝ) (hc : ContinuousAt F c)
    (step : ∀ n : ℕ, F (c+(x-c)*(1/2:ℝ)^(n+1)) = F (c+(x-c)*(1/2:ℝ)^n)) :
    F x = F c := by
  have eq (n : ℕ) : F (c+(x-c)*(1/2:ℝ)^n)=F x := by
    induction n with
    | zero => simp
    | succ n ih => exact (step n).trans ih
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)<1 by norm_num)
  have conv : Filter.Tendsto (fun n : ℕ => c+(x-c)*(1/2:ℝ)^n) Filter.atTop (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := x-c)).mul power)
  have result := hc.tendsto.comp conv
  have fun_eq : (F ∘ (fun n : ℕ => c+(x-c)*(1/2:ℝ)^n)) = fun _ => F x := funext eq
  rw [fun_eq] at result
  exact tendsto_nhds_unique tendsto_const_nhds result

/-- Two uses of one mode and one use of a second mode across three
edge-specific generators. The doubled-rate bound yields both comparisons. -/
theorem branch_specific_pivot (x y z a b : ℝ) (hx : x ≤ z) (hy : y ≤ z)
    (ha : a ≤ 2*x) (hb : b ≤ 2*y) (ap : 0 ≤ a) (bp : 0 ≤ b) :
    (y+z+a)+(x+z+b) = (y+z)+(x+z)+(a+b) ∧
    y+z ≤ y+z+a ∧ x+z ≤ x+z+b ∧ a+b ≤ y+z+a ∧ a+b ≤ x+z+b := by
  constructor
  · ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The inverse-ratio order alone identifies the shape from the five
observed correlations. H is a trial inverse evaluated on true exposures.
The premises record order in time and the strict order across shapes. -/
theorem five_readings_identify (H : ℝ → ℝ → ℝ)
    (pos : ∀ b t, 0 < t → 0 < H b t)
    (time : ∀ b, StrictMonoOn (H b) (Set.Ioi 0))
    (order : ∀ s t, 0 < s → s < t → StrictMono (fun b => H b s / H b t))
    (U V Y₁ Y₂ Z : ℝ) (hy₁ : 0 < Y₁) (hy₂ : 0 < Y₂) (hz : 0 < Z)
    (gu : Y₁ ≤ U) (gv : Y₂ ≤ V) (zu : Z ≤ U) (zv : Z ≤ V)
    (gap : Y₁ < U ∨ Y₂ < V) {a b : ℝ}
    (ha : H a U + H a V = H a Y₁ + H a Y₂ + H a Z)
    (hb : H b U + H b V = H b Y₁ + H b Y₂ + H b Z) : a=b := by
  let T := fun (x y c : ℝ) => (H c x / H c Z) * (1-H c y/H c x)
  have term (x y : ℝ) (hy : 0<y) (zx : Z≤x) (yx : y≤x) :
      Antitone (T x y) ∧ (y<x → StrictAnti (T x y)) := by
    have hx := lt_of_lt_of_le hz zx
    have anti : Antitone (fun c => H c x / H c Z) := by
      intro c d hcd
      rcases zx.eq_or_lt with eq | lt
      · subst x
        simp [(pos c Z hz).ne', (pos d Z hz).ne']
      have ho := (order Z x hz lt).monotone hcd
      rw [div_le_div_iff₀ (pos c x hx) (pos d x hx)] at ho
      rw [div_le_div_iff₀ (pos d Z hz) (pos c Z hz)]
      linarith only [ho]
    have top (c : ℝ) : H c y/H c x ≤ 1 :=
      (div_le_one (pos c x hx)).mpr ((time c).monotoneOn hy hx yx)
    have nonneg (c : ℝ) : 0 ≤ H c x/H c Z := (div_pos (pos c x hx) (pos c Z hz)).le
    constructor
    · by_cases h : y=x
      · subst y
        intro c d _
        simp [T, (pos c x hx).ne', (pos d x hx).ne']
      · exact mixed_term_antitone _ _ anti (order y x hy (lt_of_le_of_ne yx h)).monotone nonneg top
    · intro lt c d hcd
      dsimp [T]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (anti hcd.le) (sub_nonneg.mpr (top d)))
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left (order y x hy lt hcd) 1)
        (div_pos (pos c x hx) (pos c Z hz))
  obtain ⟨au,su⟩ := term U Y₁ hy₁ zu gu
  obtain ⟨av,sv⟩ := term V Y₂ hy₂ zv gv
  have decreasing : StrictAnti (fun c => T U Y₁ c + T V Y₂ c) := by
    intro c d cd
    rcases gap with g | g
    · exact add_lt_add_of_lt_of_le (su g cd) (av cd.le)
    · exact add_lt_add_of_le_of_lt (au cd.le) (sv g cd)
  have balance (c : ℝ) (hc : H c U+H c V=H c Y₁+H c Y₂+H c Z) :
      T U Y₁ c + T V Y₂ c = 1 := by
    dsimp [T]
    field_simp [(pos c U (lt_of_lt_of_le hz zu)).ne', (pos c V (lt_of_lt_of_le hz zv)).ne', (pos c Z hz).ne']
    linear_combination (H c U * H c V * H c Z) * hc
  exact decreasing.injective ((balance a ha).trans (balance b hb).symm)

end RateCalibration.GammaTripod
