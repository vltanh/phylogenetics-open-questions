import InformationBudget.Defs

open scoped BigOperators
open Filter

namespace InformationBudget
noncomputable section

theorem common_group_shift {L E G : Type*} [DecidableEq E] [AddCommGroup G]
    (paths : L → Finset E) (root shift : G) (increments : E → G) (e : E) (l : L) :
    tips paths root (addNoise increments e shift) l =
      tips paths root increments l + (if e ∈ paths l then shift else 0) := by
  have point (f : E) : addNoise increments e shift f =
      increments f + (if f = e then shift else 0) := by
    by_cases hf : f = e <;> simp [addNoise, hf]
  simp_rw [tips, point, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  abel

theorem information_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    (k : X → Y → ℝ) (p g : Mass X)
    (hk : stochastic k) (hp : positiveMass p) (hkp : positiveMass (channel k p)) :
    fisher (channel k p) (channel k g) ≤ fisher p g := by
  have point (y : Y) : (channel k g y)^2 / channel k p y ≤
      ∑ x, k x y * ((g x)^2 / p x) := by
    apply (div_le_iff₀ (hkp.2 y)).mpr
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _
      exact mul_nonneg (hk.1 x y) (div_nonneg (sq_nonneg _) (hp.2 x).le)
    · intro x _
      exact mul_nonneg (hk.1 x y) (hp.2 x).le
    · intro x _
      field_simp [(hp.2 x).ne']
      nlinarith
  unfold fisher
  calc
    _ ≤ ∑ y, ∑ x, k x y * ((g x)^2 / p x) := Finset.sum_le_sum (fun y _ => point y)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hk.2, one_mul]

theorem equal_edge_budget {E : Type*} [Fintype E] (n : ℕ) (c gamma : ℝ)
    (bound : E → ℝ) (hq : 0 < Fintype.card E) (hb : ∀ e, 0 < bound e) :
    (∑ e, Real.sqrt (bound e) * scale c n (Fintype.card E) gamma (bound e)) =
      c * Real.rpow (n : ℝ) (-gamma) := by
  have qne : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have term (e : E) :
      Real.sqrt (bound e) * scale c n (Fintype.card E) gamma (bound e) =
      c * Real.rpow (n : ℝ) (-gamma) / (Fintype.card E : ℝ) := by
    unfold scale
    field_simp [qne, (Real.sqrt_pos.2 (hb e)).ne']
  simp_rw [term, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [qne]

theorem separated_odds (logOdds : ℕ → ℝ) (penalty gap gamma : ℝ)
    (hg : 0 < gap) (hgamma : gamma < 1)
    (h : ∀ᶠ n in atTop, logOdds n ≤
           penalty * Real.rpow (n : ℝ) gamma - gap * (n : ℝ)) :
    Tendsto (fun n => Real.exp (logOdds n)) atTop (nhds 0) := by
  have casts : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have rat : Tendsto (fun n : ℕ => penalty * (n : ℝ) ^ (-(1 - gamma))) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hgamma)).comp casts).const_mul penalty
  have small : ∀ᶠ n : ℕ in atTop, penalty * (n : ℝ) ^ (-(1 - gamma)) < gap / 2 :=
    rat.eventually (gt_mem_nhds (by positivity))
  have comp : Tendsto (fun n : ℕ => (gap / 2) * -(n : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp casts).const_mul_atBot (by positivity)
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot_mono' _ _ comp
  filter_upwards [h, small, eventually_ge_atTop (1 : ℕ)] with n hn hs hpos
  have xn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have power : (n : ℝ) ^ (-(1 - gamma)) * (n : ℝ) = (n : ℝ) ^ gamma := by
    calc
      _ = (n : ℝ) ^ (-(1 - gamma)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add xn]; congr 1; ring
  have multiplied := mul_le_mul_of_nonneg_right hs.le xn.le
  rw [mul_assoc, power] at multiplied
  calc
    _ ≤ penalty * (n : ℝ) ^ gamma - gap * (n : ℝ) := hn
    _ ≤ (gap / 2) * (n : ℝ) - gap * (n : ℝ) := sub_le_sub_right multiplied _
    _ = _ := by ring

private theorem affinity_mul_sum {X : Type*} [Fintype X] (n : ℕ) (f : X → ℝ) :
    (∑ z : Fin n → X, ∏ i, f (z i)) = (∑ x, f x)^n := by
  rw [← Fintype.prod_sum (f := fun (_ : Fin n) x => f x)]
  simp

private theorem iid_probability {X : Type*} [Fintype X] (n : ℕ) (p : Mass X)
    (hp : probability p) : probability (iid n p) := by
  constructor
  · intro z
    exact Finset.prod_nonneg (fun i _ => hp.1 (z i))
  · simpa [iid, hp.2] using affinity_mul_sum n p

private theorem tv_le_rootDistance {X : Type*} [Fintype X] (p q : Mass X)
    (hp : probability p) (hq : probability q) : tv p q ≤ rootDistance p q := by
  let d (x : X) := |Real.sqrt (p x) - Real.sqrt (q x)|
  let s (x : X) := Real.sqrt (p x) + Real.sqrt (q x)
  have fact (x : X) : |p x - q x| = d x * s x := by
    have eq : p x - q x = (Real.sqrt (p x) - Real.sqrt (q x)) * s x := by
      dsimp [s]
      nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
    have spos : 0 ≤ s x := by dsimp [s]; positivity
    rw [eq, abs_mul, abs_of_nonneg spos]
  have hsum : (∑ x, (s x)^2) ≤ 4 := by
    calc
      _ ≤ ∑ x, (2 * p x + 2 * q x) := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [s]
        nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x),
          sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))]
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]; norm_num
  have hd : 0 ≤ ∑ x, (d x)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have sq := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d s).trans
    (mul_le_mul_of_nonneg_left hsum hd)
  have htv : 0 ≤ (∑ x, d x * s x) / 2 := by dsimp [d, s]; positivity
  unfold tv rootDistance
  simp_rw [fact, ← sq_abs (Real.sqrt (p _) - Real.sqrt (q _))]
  exact (Real.le_sqrt htv hd).mpr (by nlinarith [sq])

private theorem rootDistance_square {X : Type*} [Fintype X] (p q : Mass X)
    (hp : probability p) (hq : probability q) :
    (rootDistance p q)^2 = 2 * (1 - ∑ x, Real.sqrt (p x) * Real.sqrt (q x)) := by
  unfold rootDistance
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have term (x : X) :
      (Real.sqrt (p x) - Real.sqrt (q x))^2 = p x + q x - 2 * (Real.sqrt (p x) * Real.sqrt (q x)) := by
    nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
  simp_rw [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

theorem iid_tv_bound {X : Type*} [Fintype X] (n : ℕ)
    (p q : Mass X) (hp : probability p) (hq : probability q) :
    tv (iid n p) (iid n q) ≤ Real.sqrt n * rootDistance p q := by
  have hp' := iid_probability n p hp
  have hq' := iid_probability n q hq
  refine (tv_le_rootDistance _ _ hp' hq').trans ?_
  let a := ∑ x, Real.sqrt (p x) * Real.sqrt (q x)
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => by positivity)
  have ha' : a ≤ 1 := by
    have hd : 0 ≤ (rootDistance p q)^2 := sq_nonneg _
    rw [rootDistance_square p q hp hq] at hd
    linarith
  have sqrt_iid (r : Mass X) (hr : probability r) (z : Fin n → X) :
      Real.sqrt (iid n r z) = ∏ i, Real.sqrt (r (z i)) :=
    Real.sqrt_prod _ (fun i _ => hr.1 (z i))
  have aff : (∑ z, Real.sqrt (iid n p z) * Real.sqrt (iid n q z)) = a ^ n := by
    simp_rw [sqrt_iid p hp, sqrt_iid q hq, ← Finset.prod_mul_distrib]
    exact affinity_mul_sum (X := X) n (fun x => Real.sqrt (p x) * Real.sqrt (q x))
  have powers : ∀ j : ℕ, 1 - a ^ j ≤ (j : ℝ) * (1 - a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have extra := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := j) ha ha') (sub_nonneg.mpr ha')
      simp only [pow_succ, Nat.cast_succ] at *
      nlinarith only [ih, extra]
  have compare : (rootDistance (iid n p) (iid n q))^2 ≤
      (Real.sqrt n * rootDistance p q)^2 := by
    rw [rootDistance_square _ _ hp' hq', aff, mul_pow, Real.sq_sqrt (by positivity),
      rootDistance_square p q hp hq]
    exact by nlinarith only [powers n]
  exact (sq_le_sq₀ (by unfold rootDistance; positivity) (by unfold rootDistance; positivity)).mp compare

theorem null_posterior_bound {T X : Type*} [Fintype T] [Fintype X]
    (w : Mass T) (m : T → Mass X) (common : Mass X)
    (hw : probability w) (hm : ∀ t, probability (m t))
    (hc : probability common) (hz : ∀ x, 0 < mix w m x) :
    (∑ x, common x * tv (posterior w m x) w) ≤
      3 * ∑ t, w t * tv (m t) common := by
  have bound (x : X) : common x * tv (posterior w m x) w ≤
      ∑ t, w t * |m t x - common x| := by
    let d (t : T) := w t * |m t x - common x|
    let s := mix w m x
    let b := posterior w m x
    have hmass (t : T) : b t * s = w t * m t x :=
      div_mul_cancel₀ _ (hz x).ne'
    have hb (t : T) : 0 ≤ b t := div_nonneg (mul_nonneg (hw.1 t) ((hm t).1 x)) (hz x).le
    have hb1 : (∑ t, b t) = 1 := by
      change (∑ t, (w t * m t x) / s) = 1
      rw [← Finset.sum_div]
      exact div_self (hz x).ne'
    have diff : |common x - s| ≤ ∑ t, d t := by
      have residual : s - common x = ∑ t, w t * (m t x - common x) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
        rfl
      rw [abs_sub_comm, residual]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun t _ => by
        rw [abs_mul, abs_of_nonneg (hw.1 t)]))
    have contribution (t : T) :
        common x * |b t - w t| ≤ d t + b t * |common x - s| := by
      have eq : common x * (b t - w t) =
          w t * (m t x - common x) + b t * (common x - s) := by
        linear_combination hmass t
      calc
        _ = |common x * (b t - w t)| := by rw [abs_mul, abs_of_nonneg (hc.1 x)]
        _ ≤ _ := by
          rw [eq]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hw.1 t), abs_of_nonneg (hb t)]
    unfold tv
    rw [← mul_div_assoc, Finset.mul_sum]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    change (∑ t, common x * |b t - w t|) ≤ (∑ t, d t) * 2
    calc
      _ ≤ ∑ t, (d t + b t * |common x - s|) := Finset.sum_le_sum (fun t _ => contribution t)
      _ = (∑ t, d t) + |common x - s| := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hb1, one_mul]
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ x, ∑ t, w t * |m t x - common x| := Finset.sum_le_sum (fun x _ => bound x)
    _ = 2 * ∑ t, w t * tv (m t) common := by
      rw [Finset.sum_comm]
      unfold tv
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have norm : 0 ≤ ∑ t, w t * tv (m t) common := Finset.sum_nonneg (fun t _ =>
        mul_nonneg (hw.1 t) (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)))
      linarith

private theorem mix_probability {A X : Type*} [Fintype A] [Fintype X]
    (w : Mass A) (m : A → Mass X) (hw : probability w) (hm : ∀ a, probability (m a)) :
    probability (mix w m) := by
  constructor
  · intro x
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw.1 a) ((hm a).1 x))
  · unfold mix
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hm _).2, mul_one]
    exact hw.2

private theorem mix_pos {A X : Type*} [Fintype A]
    (w : Mass A) (m : A → Mass X) (hw : probability w) (hm : ∀ a x, 0 < m a x)
    (x : X) : 0 < mix w m x := by
  have positive_sum : ∑ a, w a ≠ 0 := by rw [hw.2]; norm_num
  obtain ⟨a, ha, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero positive_sum
  apply Finset.sum_pos' (fun a _ => mul_nonneg (hw.1 a) (hm a x).le)
  exact ⟨a, ha, mul_pos (lt_of_le_of_ne (hw.1 a) nz.symm) (hm a x)⟩

private theorem mixture_tv {A X : Type*} [Fintype A] [Fintype X]
    (w : Mass A) (m : A → Mass X) (q : Mass X) (hw : probability w) :
    tv (mix w m) q ≤ ∑ a, w a * tv (m a) q := by
  have point (x : X) : |mix w m x - q x| ≤ ∑ a, w a * |m a x - q x| := by
    have em : mix w m x - q x = ∑ a, w a * (m a x - q x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
      rfl
    rw [em]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
    rw [abs_mul, abs_of_nonneg (hw.1 a)]
  unfold tv
  calc
    _ ≤ (∑ x, ∑ a, w a * |m a x - q x|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => point x)) (by norm_num)
    _ = _ := by rw [Finset.sum_comm, Finset.sum_div]; simp_rw [← Finset.mul_sum, mul_div_assoc]

private theorem posterior_probability {T X : Type*} [Fintype T]
    (w : Mass T) (m : T → Mass X) (x : X)
    (hw : ∀ t, 0 ≤ w t) (hm : ∀ t, 0 ≤ m t x) (hx : 0 < mix w m x) :
    probability (posterior w m x) := by
  constructor
  · intro t
    exact div_nonneg (mul_nonneg (hw t) (hm t)) hx.le
  · unfold posterior
    rw [← Finset.sum_div]
    exact div_self hx.ne'

private theorem tv_at_most_one {X : Type*} [Fintype X] (p q : Mass X)
    (hp : probability p) (hq : probability q) : tv p q ≤ 1 := by
  unfold tv
  have tr : (∑ x, |p x - q x|) ≤ ∑ x, (p x + q x) := by
    apply Finset.sum_le_sum
    intro x _
    exact abs_le.mpr ⟨by linarith [hp.1 x], by linarith [hq.1 x]⟩
  rw [Finset.sum_add_distrib, hp.2, hq.2] at tr
  linarith

theorem finite_parameter_calibration {T A X : Type*}
    [Fintype T] [Fintype A] [Fintype X] (n : ℕ)
    (w : Mass T) (prior : T → Mass A) (p : T → A → Mass X)
    (common : Mass X) (cost : T → A → ℝ) (budget : ℝ)
    (hw : probability w) (hc : positiveMass common)
    (ha : ∀ t, probability (prior t)) (hp : ∀ t a, positiveMass (p t a))
    (hedge : ∀ t a, rootDistance (p t a) common ≤ cost t a / 2)
    (hbudget : ∀ t, ∑ a, prior t a * cost t a ≤ budget) :
    let predictive := fun t => mix (prior t) (fun a => iid n (p t a))
    (∑ xs, iid n common xs * tv (posterior w predictive xs) w) ≤
      min 1 (3 * Real.sqrt n * budget / 2) := by
  let predictive (t : T) := mix (prior t) (fun a => iid n (p t a))
  let q := iid n common
  have hq := iid_probability n common hc.1
  have masses (t : T) : probability (predictive t) :=
    mix_probability (prior t) _ (ha t) (fun a => iid_probability n _ (hp t a).1)
  have pp (t : T) (xs : Fin n → X) : 0 < predictive t xs :=
    mix_pos (prior t) _ (ha t) (fun a z => Finset.prod_pos (fun i _ => (hp t a).2 (z i))) xs
  have positive (xs : Fin n → X) : 0 < mix w predictive xs := mix_pos w predictive hw pp xs
  have norm (t : T) : tv (predictive t) q ≤ Real.sqrt n * budget / 2 := by
    refine (mixture_tv (prior t) _ q (ha t)).trans ?_
    calc
      _ ≤ ∑ a, prior t a * (Real.sqrt n * (cost t a / 2)) := by
        apply Finset.sum_le_sum
        intro a _
        refine mul_le_mul_of_nonneg_left ?_ ((ha t).1 a)
        exact (iid_tv_bound n _ common (hp t a).1 hc.1).trans
          (mul_le_mul_of_nonneg_left (hedge t a) (Real.sqrt_nonneg _))
      _ = (Real.sqrt n / 2) * ∑ a, prior t a * cost t a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ _ := by
        calc
          _ ≤ (Real.sqrt n / 2) * budget :=
            mul_le_mul_of_nonneg_left (hbudget t) (by positivity)
          _ = _ := by ring
  change (∑ xs, q xs * tv (posterior w predictive xs) w) ≤ _
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ xs, q xs * 1 := Finset.sum_le_sum (fun xs _ =>
        mul_le_mul_of_nonneg_left
          (tv_at_most_one _ w (posterior_probability w predictive xs hw.1
            (fun t => (masses t).1 xs) (positive xs)) hw) (hq.1 xs))
      _ = 1 := by simpa only [mul_one] using (show (∑ xs, q xs) = 1 from hq.2)
  · refine (null_posterior_bound w predictive q hw masses hq positive).trans ?_
    have inner : (∑ t, w t * tv (predictive t) q) ≤ Real.sqrt n * budget / 2 := by
      calc
        _ ≤ ∑ t, w t * (Real.sqrt n * budget / 2) :=
          Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (norm t) (hw.1 t))
        _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]
    linarith

theorem one_path_root_distance {X : Type*} [Fintype X]
    (path gradient : ℝ → Mass X) (L : ℝ)
    (hl : 0 ≤ L)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, positiveMass (path t))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      HasDerivWithinAt (fun s => path s x) (gradient t x) (Set.Icc 0 1) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, fisher (path t) (gradient t) ≤ 4 * L^2) :
    rootDistance (path 1) (path 0) ≤ L := by
  let e := (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap
  let roots (t : ℝ) (x : X) := Real.sqrt (path t x)
  let slope (t : ℝ) (x : X) := gradient t x / (2 * Real.sqrt (path t x))
  have deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => e (roots s)) (e (slope t)) (Set.Icc 0 1) t := by
    have component (x : X) :
        HasDerivWithinAt (fun s => roots s x) (slope t x) (Set.Icc 0 1) t :=
      (hd t ht x).sqrt ((hp t ht).2 x).ne'
    exact e.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mpr component)
  have bound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖e (slope t)‖ ≤ L := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    rw [EuclideanSpace.norm_eq]
    change √(∑ x, ‖slope t x‖ ^ 2) ≤ L
    simp only [Real.norm_eq_abs, sq_abs]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hl, ?_⟩
    calc
      _ = fisher (path t) (gradient t) / 4 := by
        unfold fisher
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [slope]
        rw [div_pow, mul_pow, Real.sq_sqrt ((hp t ht').2 x).le]
        ring
      _ ≤ L ^ 2 := by linarith only [hb t ht']
  have distance := norm_image_sub_le_of_norm_deriv_le_segment_01' deriv bound
  rw [EuclideanSpace.norm_eq] at distance
  change √(∑ x, ‖roots 1 x - roots 0 x‖ ^ 2) ≤ L at distance
  simpa [rootDistance, roots, Real.norm_eq_abs, sq_abs] using distance

end
end InformationBudget
