module
public import Drift.Main

@[expose] public noncomputable section
namespace Drift
open Filter Topology

variable {A : Type} [Fintype A]

private theorem scaled_exp {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => (n : ℂ) * (Complex.exp (z n / Real.sqrt n) - 1 -
      z n / Real.sqrt n)) atTop (𝓝 (w ^ 2 / 2)) := by
  have htop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (n : ℂ) * (Complex.exp (z n / Real.sqrt n) - 1 -
      z n / Real.sqrt n) - z n ^ 2 / 2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := ((hz.norm.pow 3).div_atTop htop).mul ((hz.norm.div_atTop htop).rexp)
    rw [zero_mul] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : 0 < Real.sqrt n := by positivity
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hc : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hsq
    have hr' : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    let a := z n / (Real.sqrt n : ℂ)
    have aux : (n : ℂ) * a ^ 2 = z n ^ 2 := by
      unfold a
      rw [div_pow, ← hc, mul_div_cancel₀ _ (pow_ne_zero _ hr')]
    have he : (n : ℂ) * (Complex.exp a - 1 - a) - z n ^ 2 / 2 =
        n * (Complex.exp a - ∑ k ∈ Finset.range 3, a ^ k / k.factorial) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
      linear_combination aux / 2
    rw [he, norm_mul, Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_sum_le_norm_mul_exp a 3)
      (Nat.cast_nonneg _))
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    apply le_of_eq
    rw [← mul_assoc]
    congr 1
    field_simp
    ring_nf
    rw [hsq, mul_comm]
  simpa using h0.add ((hz.pow 2).div_const 2)

private theorem char_scale (p : Law A) (n : ℕ) (c : ℂ) (f : List A → ℂ) :
    charSample p n (fun xs => c * f xs) = c * charSample p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [charSample, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem char_linear (p : Law A) (n : ℕ) (c : ℂ) (b : A → ℝ) :
    charSample p n (fun xs => Complex.exp (c * (linearSum b xs : ℂ))) =
      (∑ i, (p.mass i : ℂ) * Complex.exp (c * b i)) ^ n := by
  induction n with
  | zero => simp [charSample, linearSum]
  | succ n ih =>
    simp only [charSample, linearSum, Complex.ofReal_add, mul_add, Complex.exp_add,
      char_scale, ih, pow_succ', Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem avg_lim {p : Law A} {r : ℕ → Law A} {f : ℕ → A → ℝ} {g : A → ℝ}
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i)))
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => avg (r n) (f n)) atTop (𝓝 (avg p g)) :=
  tendsto_finsetSum _ fun i _ => (hr i).mul (hf i)

private theorem effect_lim {p : Law A} {r : ℕ → Law A} (g : A → A → ℝ)
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i))) (i : A) :
    Tendsto (fun n => effect (r n) g i) atTop (𝓝 (effect p g i)) := by
  have h (j : A) := avg_lim (f := fun _ => g j) (g := g j) hr (fun _ => tendsto_const_nhds)
  exact (h i).sub (avg_lim (f := fun n j => avg (r n) (g j)) hr h)

private theorem linear_limit (p : Law A) (r : ℕ → Law A) (g : A → A → ℝ)
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i))) (u : ℝ) :
    Tendsto (fun n : ℕ => charSample (r n) n (fun xs =>
      Complex.exp (Complex.I * ((2 * u * linearSum (effect (r n) g) xs / Real.sqrt n : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp ((-additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  let c := Complex.I * (2 * (u : ℂ))
  let z (q : Law A) (i : A) := c * effect q g i
  let a (n : ℕ) (i : A) := z (r n) i / Real.sqrt n
  let d (n : ℕ) := ∑ i, ((r n).mass i : ℂ) * (Complex.exp (a n i) - 1 - a n i)
  have h : Tendsto (fun n : ℕ => (n : ℂ) * d n) atTop
      (𝓝 (∑ i, (p.mass i : ℂ) * (z p i ^ 2 / 2))) := by
    simp only [d, Finset.mul_sum]
    simp_rw [show ∀ n : ℕ, ∀ i, (n : ℂ) *
        ((r n).mass i * (Complex.exp (a n i) - 1 - a n i)) =
        (r n).mass i * ((n : ℂ) * (Complex.exp (a n i) - 1 - a n i)) from
        fun n i => mul_left_comm ..]
    apply tendsto_finsetSum
    intro i _
    exact (hr i).ofReal.mul (scaled_exp (z := fun n => z (r n) i)
      (tendsto_const_nhds.mul (effect_lim g hr i).ofReal))
  have he : (∑ i, (p.mass i : ℂ) * (z p i ^ 2 / 2)) =
      ((-additiveVariance p g * u^2 : ℝ) : ℂ) := by
    simp only [additiveVariance, avg, z, c]
    push_cast
    rw [neg_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [he] at h
  apply (Complex.tendsto_one_add_pow_exp_of_tendsto h).congr
  intro n
  have hc : ∑ i, ((r n).mass i : ℂ) * a n i = 0 := by
    simp only [a, z, ← mul_div_assoc, ← Finset.sum_div]
    simp_rw [mul_left_comm ((r n).mass _ : ℂ) c]
    rw [← Finset.mul_sum]
    have hq := congrArg Complex.ofReal (effect_centered (r n) g)
    simp only [avg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at hq
    rw [hq, mul_zero, zero_div]
  have hp : ∑ i, ((r n).mass i : ℂ) = 1 := by exact_mod_cast (r n).total
  dsimp only [d]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hc, hp, sub_zero, add_sub_cancel]
  have hj (x : ℝ) : Complex.I * ((2 * u * x / Real.sqrt n : ℝ) : ℂ) =
      c / Real.sqrt n * x := by unfold c; push_cast; ring
  simp_rw [hj, char_linear]
  simp only [a, z, div_mul_eq_mul_div]

private theorem char_distance (p : Law A) (m : ℕ) (f g : List A → ℝ) :
    ‖charSample p m (fun xs => Complex.exp (Complex.I * f xs)) -
      charSample p m (fun xs => Complex.exp (Complex.I * g xs))‖ ^ 2 ≤
      iid p m (fun xs => (f xs - g xs)^2) := by
  induction m generalizing f g with
  | zero =>
    let a := f [] - g []
    have he : Complex.exp (Complex.I * f []) - Complex.exp (Complex.I * g []) =
        (Complex.exp (Complex.I * a) - 1) * Complex.exp ((g [] : ℂ) * Complex.I) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      simp only [a, Complex.ofReal_sub, mul_sub, mul_comm (g [] : ℂ), sub_add_cancel]
    rw [charSample, charSample, iid, he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
  | succ n ih =>
    let d (i : A) := charSample p n (fun xs => Complex.exp (Complex.I * f (i :: xs))) -
        charSample p n (fun xs => Complex.exp (Complex.I * g (i :: xs)))
    let r := ‖∑ i, (p.mass i : ℂ) * d i‖
    have hl : r ≤ ∑ i, p.mass i * ‖d i‖ := by
      apply le_trans (norm_sum_le _ _)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg i)]
    have hr : 0 ≤ r := norm_nonneg _
    simp only [charSample, ← Finset.sum_sub_distrib, ← mul_sub, iid, avg]
    have h : 2 * r * (∑ i, p.mass i * ‖d i‖) - r^2 ≤
        ∑ i, p.mass i * iid p n (fun xs => (f (i :: xs) - g (i :: xs))^2) := by
      conv_lhs => rhs; rw [← one_mul (r ^ 2), ← p.total]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have he : ‖d i‖ ^ 2 ≤ iid p n (fun xs => (f (i :: xs) - g (i :: xs))^2) :=
        ih _ _
      apply le_trans _ (mul_le_mul_of_nonneg_left he (p.nonneg i))
      nlinarith only [mul_nonneg (p.nonneg i) (sq_nonneg (r - ‖d i‖))]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hl hr] :
      r^2 ≤ 2 * r * (∑ i, p.mass i * ‖d i‖) - r^2) h

/-- The squared error of the first-order projection, including its diagonal bias. -/
theorem projection_error (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (u : ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (u * Real.sqrt m * (offspring m g xs - mean p g) -
        2 * u * linearSum (effect p g) xs / Real.sqrt m)^2) =
      u^2 * ((diag p g)^2 + diagonalVariance p g / m +
        2 * (1 - 1 / (m : ℝ)) * dominanceVariance p g) / m := by
  let b := centeredDiag p g
  let d := dom p g
  have hb : avg p b = 0 := diagonal_centered p g
  have hd : ∀ i, avg p (d i) = 0 := dom_centered p g
  have ds : ∀ i j, d i j = d j i := dom_symm p g hs
  have h0 : (m : ℝ) ≠ 0 := by positivity
  have h1 : Real.sqrt m ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have eq := support p m (fun xs => (u * Real.sqrt m * (offspring m g xs - mean p g) -
        2 * u * linearSum (effect p g) xs / Real.sqrt m)^2)
      (fun xs => (u * Real.sqrt m / (m : ℝ)^2)^2 *
        (((m : ℝ) * diag p g)^2 + (2 * m * diag p g) * linearSum b xs +
        (4 * m * diag p g) * pairSum d xs + linearSum b xs * linearSum b xs +
        4 * (linearSum b xs * pairSum d xs) + 4 * (pairSum d xs)^2)) (by
          intro xs hxs
          have h : u * Real.sqrt m * (offspring m g xs - mean p g) -
              2 * u * linearSum (effect p g) xs / Real.sqrt m =
              u * Real.sqrt m / (m : ℝ)^2 *
                (m * diag p g + linearSum b xs + 2 * pairSum d xs) := by
            unfold offspring
            rw [decomposition, hxs]
            dsimp only [b, d]
            field_simp
            rw [hsq]
            ring
          rw [h]
          ring)
  rw [eq]
  simp only [iid_scale, iid_add, iid_const, linear_first, hb, pair_first p m d hd,
    linear_second p m b b hb hb, linear_pair p m b d hb hd ds, pair_second p m d hd ds,
    mul_zero, add_zero]
  simp only [← sq]
  rw [div_pow, mul_pow, hsq]
  unfold diagonalVariance dominanceVariance
  dsimp only [b, d]
  field_simp
  ring

/-- One-generation fluctuations around the starting mean on a single branch. -/
theorem branch_limit (p : Law A) (r : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i))) (u : ℝ) :
    Tendsto (fun n : ℕ => charSample (r n) n (fun xs => Complex.exp (Complex.I *
      ((u * Real.sqrt n * (offspring n g xs - mean (r n) g) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp ((-additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  have hμ : Tendsto (fun n => mean (r n) g) atTop (𝓝 (mean p g)) :=
    avg_lim (f := fun n i => avg (r n) (g i)) hr fun i =>
      avg_lim (f := fun _ => g i) hr (fun _ => tendsto_const_nhds)
  have hd (i j : A) : Tendsto (fun n => dom (r n) g i j) atTop (𝓝 (dom p g i j)) :=
    (((tendsto_const_nhds (x := g i j)).sub hμ).sub (effect_lim g hr i)).sub (effect_lim g hr j)
  have hD : Tendsto (fun n => diag (r n) g) atTop (𝓝 (diag p g)) :=
    avg_lim (f := fun n i => dom (r n) g i i) hr (fun i => hd i i)
  have hV : Tendsto (fun n => diagonalVariance (r n) g) atTop (𝓝 (diagonalVariance p g)) :=
    avg_lim (f := fun n i => (centeredDiag (r n) g i)^2) hr
      (fun i => ((hd i i).sub hD).pow 2)
  have hW : Tendsto (fun n => dominanceVariance (r n) g) atTop (𝓝 (dominanceVariance p g)) :=
    avg_lim (f := fun n i => avg (r n) (fun j => (dom (r n) g i j)^2)) hr fun i =>
      avg_lim (f := fun n j => (dom (r n) g i j)^2) hr (fun j => (hd i j).pow 2)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim := ((tendsto_const_nhds (x := u^2)).mul (((hD.pow 2).add (hV.div_atTop ht)).add
    (((tendsto_const_nhds (x := 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht))).mul hW))).div_atTop ht
  let f (n : ℕ) (xs : List A) := u * Real.sqrt n * (offspring n g xs - mean (r n) g)
  let b (n : ℕ) (xs : List A) := 2 * u * linearSum (effect (r n) g) xs / Real.sqrt n
  let φ (k : ℕ → List A → ℝ) (n : ℕ) :=
    charSample (r n) n (fun xs => Complex.exp (Complex.I * k n xs))
  have h0 : Tendsto (fun n => φ f n - φ b n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hv := hlim.sqrt
    rw [Real.sqrt_zero] at hv
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hx := char_distance (r m) m (f m) (b m)
    dsimp only [f, b] at hx
    rw [projection_error (r m) g hs u m hm] at hx
    exact Real.le_sqrt_of_sq_le hx
  have h := h0.add (show Tendsto (φ b) atTop
      (𝓝 (Complex.exp ((-additiveVariance p g * u^2 : ℝ) : ℂ))) from linear_limit p r g hr u)
  simpa only [sub_add_cancel, zero_add] using h

/-- Independent founding laws can converge to different limits. -/
theorem contrast_limit (p q : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Tendsto (fun n => (left n).mass i) atTop (𝓝 (p.mass i)))
    (hr : ∀ i, Tendsto (fun n => (right n).mass i) atTop (𝓝 (q.mass i)))
    (u : ℝ) :
    Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      atTop (𝓝 (Complex.exp ((-(additiveVariance p g + additiveVariance q g) * u^2 : ℝ) : ℂ))) := by
  have h := (branch_limit p left g hs hl u).mul (branch_limit q right g hs hr (-u))
  rw [← Complex.exp_add, ← Complex.ofReal_add, show -additiveVariance p g * u^2 +
      -additiveVariance q g * (-u)^2 = -(additiveVariance p g + additiveVariance q g) * u^2
      by ring] at h
  apply h.congr
  intro m
  have he (x y : ℝ) : Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) * ((x-y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-u * Real.sqrt m * y : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((u * Real.sqrt m * x : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ha (x : ℝ) : charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((x - (offspring m g ys - mean (right m) g) : ℝ) : ℂ))) =
      charSample (right m) m (fun ys => Complex.exp (Complex.I *
        ((-u * Real.sqrt m * (offspring m g ys - mean (right m) g) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((u * Real.sqrt m * x : ℝ) : ℂ)) := by
    simp_rw [he, mul_comm _ (Complex.exp (Complex.I * ((u * Real.sqrt m * x : ℝ) : ℂ)))]
    rw [char_scale]
  simp_rw [ha, char_scale]
  rw [mul_comm]

/-- The centered contrast of independent one-generation descendants has Gaussian
characteristic-function limit of variance 4 V_A on the sqrt(m) scale. -/
theorem gaussian_contrast (p : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Filter.Tendsto (fun n => (left n).mass i) Filter.atTop (nhds (p.mass i)))
    (hr : ∀ i, Filter.Tendsto (fun n => (right n).mass i) Filter.atTop (nhds (p.mass i)))
    (u : ℝ) :
    Filter.Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      Filter.atTop (nhds (Complex.exp ((-2 * additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  simpa only [← two_mul, neg_mul] using contrast_limit p p left right g hs hl hr u

end Drift
