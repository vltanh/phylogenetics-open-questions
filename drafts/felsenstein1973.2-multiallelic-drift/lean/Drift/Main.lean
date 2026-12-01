module
public import Drift.Defs

public noncomputable section
namespace Drift
open scoped BigOperators
variable {A : Type} [Fintype A]

@[simp] theorem avg_const (p : Law A) (c : ℝ) : avg p (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, p.total]
@[simp] theorem avg_add (p : Law A) (f h : A → ℝ) :
    avg p (fun i => f i + h i) = avg p f + avg p h := by simp [avg, mul_add, Finset.sum_add_distrib]
@[simp] theorem avg_sub (p : Law A) (f h : A → ℝ) :
    avg p (fun i => f i - h i) = avg p f - avg p h := by simp [avg, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem avg_scale (p : Law A) (c : ℝ) (f : A → ℝ) :
    avg p (fun i => c * f i) = c * avg p f := by
  simp only [avg, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
theorem avg_swap (p : Law A) (f : A → A → ℝ) :
    avg p (fun i => avg p (f i)) = avg p (fun j => avg p (fun i => f i j)) := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj; ring

@[simp] theorem iid_const (p : Law A) (n : ℕ) (c : ℝ) :
    iid p n (fun _ => c) = c := by induction n <;> simp [iid, *]
@[simp] theorem iid_add (p : Law A) (n : ℕ) (f h : List A → ℝ) :
    iid p n (fun xs => f xs + h xs) = iid p n f + iid p n h := by
  induction n generalizing f h <;> simp [iid, *]
@[simp] theorem iid_scale (p : Law A) (n : ℕ) (c : ℝ) (f : List A → ℝ) :
    iid p n (fun xs => c * f xs) = c * iid p n f := by
  induction n generalizing f <;> simp [iid, *]
theorem support (p : Law A) (n : ℕ) (f h : List A → ℝ)
    (he : ∀ xs, xs.length = n → f xs = h xs) : iid p n f = iid p n h := by
  induction n generalizing f h with
  | zero => exact he [] rfl
  | succ n ih =>
    unfold iid; congr 1; funext i; apply ih; intro xs hxs; apply he; simp [hxs]

theorem linear_first (p : Law A) (n : ℕ) (b : A → ℝ) :
    iid p n (linearSum b) = n * avg p b := by
  induction n with
  | zero => simp [iid, linearSum]
  | succ n ih => simp [iid, linearSum, ih]; ring

theorem linear_second (p : Law A) (n : ℕ) (b c : A → ℝ)
    (hb : avg p b = 0) (hc : avg p c = 0) :
    iid p n (fun xs => linearSum b xs * linearSum c xs) =
      n * avg p (fun i => b i * c i) := by
  induction n with
  | zero => simp [iid, linearSum]
  | succ n ih =>
    simp only [iid, linearSum]
    simp_rw [show ∀ (x y z w : ℝ), (x+y)*(z+w)=x*z+x*w+z*y+y*w by intros; ring]
    simp [linear_first, hb, hc, ih]; ring

theorem pair_first (p : Law A) (n : ℕ) (d : A → A → ℝ) (hd : ∀ i, avg p (d i) = 0) :
    iid p n (pairSum d) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iid, pairSum, linear_first, hd, ih]

theorem linear_pair (p : Law A) (n : ℕ) (b : A → ℝ) (d : A → A → ℝ)
    (hb : avg p b = 0) (hd : ∀ i, avg p (d i) = 0) (hs : ∀ i j, d i j = d j i) :
    iid p n (fun xs => linearSum b xs * pairSum d xs) = 0 := by
  induction n with
  | zero => simp [iid, linearSum, pairSum]
  | succ n ih =>
    have hh : avg p (fun i => avg p (fun j => b j * d i j)) = 0 := by
      rw [avg_swap]; simp_rw [show ∀ j, avg p (fun i => b j * d i j) = 0 by
        intro j; rw [avg_scale]; simp_rw [hs _ j]; simp [hd]]
      simp
    simp only [iid, linearSum, pairSum]
    simp_rw [show ∀ (x y z w : ℝ), (x+y)*(z+w)=x*z+x*w+y*z+y*w by intros; ring]
    simp [linear_first, pair_first, linear_second, hb, hd, ih, hh]

theorem pair_second (p : Law A) (n : ℕ) (d : A → A → ℝ)
    (hd : ∀ i, avg p (d i) = 0) (hs : ∀ i j, d i j = d j i) :
    iid p n (fun xs => (pairSum d xs)^2) =
      (n : ℝ) * (n - 1 : ℝ) / 2 * avg p (fun i => avg p (fun j => (d i j)^2)) := by
  induction n with
  | zero => simp [iid, pairSum]
  | succ n ih =>
    simp only [iid, pairSum]
    simp_rw [show ∀ x y : ℝ, (x+y)^2=x*x+2*(x*y)+y^2 by intros; ring]
    have ell (i : A) := linear_second p n (d i) (d i) (hd i) (hd i)
    simp only [← sq] at ell
    simp [linear_pair, hd, hs, ← sq, ih, ell]; ring

@[simp] theorem effect_centered (p : Law A) (g : A → A → ℝ) : avg p (effect p g) = 0 := by
  change avg p (fun i => avg p (g i) - mean p g) = 0
  simp [mean]
@[simp] theorem dom_centered (p : Law A) (g : A → A → ℝ) (i : A) :
    avg p (dom p g i) = 0 := by
  change avg p (fun j => g i j - mean p g - effect p g i - effect p g j) = 0
  simp [effect, mean]
theorem dom_symm (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i) :
    ∀ i j, dom p g i j = dom p g j i := by intro i j; unfold dom; rw [hs i j]; ring
@[simp] theorem diagonal_centered (p : Law A) (g : A → A → ℝ) :
    avg p (centeredDiag p g) = 0 := by
  change avg p (fun i => dom p g i i - diag p g) = 0
  simp [diag]

theorem bias_component (p : Law A) (g : A → A → ℝ) : diag p g = homo p g - mean p g := by
  simp [diag, dom, homo]

omit [Fintype A] in
theorem linear_form (f : A → ℝ) (g : A → ℝ) (c k : ℝ) (xs : List A) :
    linearSum (fun i => c + k * f i + g i) xs =
      xs.length * c + k * linearSum f xs + linearSum g xs := by
  induction xs with
  | nil => simp [linearSum]
  | cons i xs ih => simp [linearSum, ih]; ring

theorem decomposition (p : Law A) (g : A → A → ℝ) (xs : List A) :
    linearSum (fun i => g i i) xs + 2 * pairSum g xs =
      xs.length^2 * mean p g + 2 * xs.length * linearSum (effect p g) xs +
      xs.length * diag p g + linearSum (centeredDiag p g) xs + 2 * pairSum (dom p g) xs := by
  induction xs with
  | nil => simp [linearSum, pairSum]
  | cons i xs ih =>
    have row : linearSum (g i) xs = xs.length * (mean p g + effect p g i) +
        linearSum (effect p g) xs + linearSum (dom p g i) xs := by
      have eq : g i = fun j => (mean p g + effect p g i) + 1 * effect p g j + dom p g i j := by
        funext j; unfold dom; ring
      conv_lhs => rw [eq]
      simpa using linear_form (effect p g) (dom p g i) (mean p g + effect p g i) 1 xs
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, linearSum, pairSum]
    rw [row]; unfold centeredDiag at *; unfold dom at *; linarith only [ih]

theorem sample_centered (p : Law A) (g : A → A → ℝ) {m : ℕ} (hm : 0 < m)
    (xs : List A) (hx : xs.length = m) :
    offspring m g xs - mean p g - diag p g / m =
      ((m : ℝ)^2)⁻¹ * (linearSum (fun i => 2 * m * effect p g i + centeredDiag p g i) xs +
      2 * pairSum (dom p g) xs) := by
  have h := linear_form (effect p g) (centeredDiag p g) 0 (2 * m) xs
  simp only [zero_add, mul_zero] at h
  rw [h]; unfold offspring; rw [decomposition, hx]
  have h0 : (m : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem exact_mean (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p g + diag p g / m := by
  have hs := support p m (offspring m g) (fun xs => mean p g + diag p g / m +
      ((m : ℝ)^2)⁻¹ * (linearSum (fun i => 2 * m * effect p g i + centeredDiag p g i) xs +
      2 * pairSum (dom p g) xs)) (by
        intro xs hx; linarith only [sample_centered p g hm xs hx])
  rw [hs]; simp [linear_first, pair_first, dom_centered]

theorem exact_variance (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (offspring m g xs - iid p m (offspring m g))^2) =
      2 * additiveVariance p g / m + 4 * covariance p g / (m : ℝ)^2 +
      diagonalVariance p g / (m : ℝ)^3 +
      2 * (m - 1 : ℝ) * dominanceVariance p g / (m : ℝ)^3 := by
  let b := fun i => 2 * m * effect p g i + centeredDiag p g i
  have hb : avg p b = 0 := by simp [b]
  have b2 : avg p (fun i => b i * b i) =
      (2*m)^2 * (additiveVariance p g / 2) +
      4 * m * covariance p g + diagonalVariance p g := by
    have e : ∀ i, b i*b i = (2*m)^2 * (effect p g i)^2 +
        (4*m) * (effect p g i * centeredDiag p g i) + (centeredDiag p g i)^2 := by
      intro i; dsimp [b]; ring
    simp [e, additiveVariance, covariance, diagonalVariance]
  let d := dom p g
  have hd : ∀ i, avg p (d i) = 0 := dom_centered p g
  have ds : ∀ i j, d i j = d j i := dom_symm p g hs
  have eq := support p m (fun xs => (offspring m g xs - iid p m (offspring m g))^2)
      (fun xs => (((m : ℝ)^2)⁻¹)^2 *
        (linearSum b xs * linearSum b xs + 4 * (linearSum b xs * pairSum d xs) +
        4 * (pairSum d xs)^2)) (by
          intro xs hxs; rw [exact_mean p g m hm, ← sub_sub, sample_centered p g hm xs hxs]
          dsimp only [b, d]; ring)
  rw [eq]; simp only [iid_scale, iid_add, linear_second p m b b hb hb,
    linear_pair p m b d hb hd ds, pair_second p m d hd ds, b2, mul_zero, add_zero]
  change _ = _ + _ + _ + 2 * _ * (avg p (fun i => avg p (fun j => d i j ^ 2))) / _
  have h0 : (m : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem two_point_avg [DecidableEq A] (i j : A) (f : A → ℝ) :
    avg (twoPoint i j) f = (f i + f j) / 2 := by
  simp only [avg, twoPoint]
  simp_rw [show ∀ a b c : ℝ, (a+b)/2*c = (a*c+b*c)/2 by intros; ring]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem zero_drift_iff (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i) :
    (∀ p : Law A, diag p g = 0) ↔ ∀ i j, 2 * g i j = g i i + g j j := by
  classical
  constructor
  · intro h i j
    have e := h (twoPoint i j)
    rw [bias_component, homo, mean] at e
    simp only [two_point_avg] at e
    rw [hs j i] at e; linarith
  · intro h p
    rw [bias_component, mean, homo]
    have he : ∀ i j, g i j = ((1/2 : ℝ) * g i i + (1/2 : ℝ) * g j j) := by
      intro i j; linarith [h i j]
    have row : ∀ i, avg p (g i) = (1/2 : ℝ)*g i i + (1/2 : ℝ)*avg p (fun j => g j j) := by
      intro i; change avg p (fun j => g i j) = _
      conv_lhs => enter [2, j]; rw [he i j]
      simp
    simp [row]; ring

theorem finite_horizon (p : Law A) (g : A → A → ℝ) (m t : ℕ) :
    mean p (ancestral m g t) = homo p g + (1 - 1/(m : ℝ))^t * (mean p g - homo p g) := by
  have hii : ∀ n i, ancestral m g n i i = g i i := by
    intro n; induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; simp [ancestral, ih]; ring
  have form : ∀ n i j, ancestral m g n i j =
      (1 - 1/(m : ℝ))^n * g i j + (1-(1 - 1/(m : ℝ))^n) * ((g i i + g j j)/2) := by
    intro n; induction n with
    | zero => intros; simp [ancestral]
    | succ n ih => intro i j; simp only [ancestral, hii, ih, pow_succ]; ring
  unfold mean
  change avg p (fun i => avg p (fun j => ancestral m g t i j)) = _
  simp_rw [form, show ∀ x y : ℝ, (x+y)/2=(1/2)*x+(1/2)*y by intros; ring]
  simp [homo]; ring

theorem coalescence_step (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p (ancestral m g 1) := by
  rw [exact_mean p g m hm, finite_horizon, bias_component]
  ring

theorem heritability_limit (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (V h2 : ℝ) (ha : h2 * V = additiveVariance p g) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ)/2) * iid p n
      (fun xs => (offspring n g xs - iid p n (offspring n g))^2))
      Filter.atTop (nhds (h2 * V)) := by
  let key (x : ℝ) := additiveVariance p g + 2 * covariance p g * x +
      diagonalVariance p g / 2 * x^2 + dominanceVariance p g * (x - x^2)
  have hk : Continuous key := by dsimp [key]; fun_prop
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he := (hk.tendsto 0).comp hn
  have ee : ∀ᶠ n : ℕ in Filter.atTop, key (n : ℝ)⁻¹ =
      ((n : ℝ)/2) * iid p n (fun xs => (offspring n g xs - iid p n (offspring n g))^2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n h
    rw [exact_variance p g hs n h]
    have h0 : (n : ℝ) ≠ 0 := by positivity
    dsimp [key]; field_simp; ring
  rw [ha]; simpa [key, Function.comp_def] using he.congr' ee

theorem avg_bound (p : Law A) (f : A → ℝ) (K : ℝ) (hf : ∀ i, |f i| ≤ K) :
    |avg p f| ≤ K := by
  calc
    |avg p f| ≤ ∑ i, |p.mass i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p.mass i * K := by
      apply Finset.sum_le_sum; intro i hi; rw [abs_mul, abs_of_nonneg (p.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)
    _ = K := avg_const p K

theorem avg_change (p q : Law A) (f : A → ℝ) (K : ℝ) (hf : ∀ i, |f i| ≤ K) :
    |avg p f - avg q f| ≤ K * ∑ i, |p.mass i - q.mass i| := by
  simp only [avg, ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro i hi; rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

theorem near_frequency (p q : Law A) (g : A → A → ℝ) (K : ℝ)
    (hg : ∀ i j, |g i j| ≤ K) :
    |diag p g - diag q g| ≤ 3*K * ∑ i, |p.mass i - q.mass i| := by
  let dist := ∑ i, |p.mass i - q.mass i|
  have aa : |homo p g - homo q g| ≤ K*dist := avg_change p q _ _ (fun i => hg i i)
  let mixed := avg q fun i => avg p (g i)
  have x : |mean p g - mixed| ≤ K*dist := avg_change p q _ _ (fun i => avg_bound p _ _ (hg i))
  have y : |mixed - mean q g| ≤ K*dist := by
    change |avg q (fun i => avg p (g i)) - avg q (fun i => avg q (g i))| ≤ _
    rw [← avg_sub]; exact avg_bound q _ _ (fun i => avg_change p q _ _ (hg i))
  rw [bias_component, bias_component]
  calc
    _ = |(homo p g - homo q g) - ((mean p g - mixed) + (mixed - mean q g))| := by congr 1; ring
    _ ≤ |homo p g - homo q g| + (|mean p g - mixed| + |mixed - mean q g|) :=
      by
        rw [sub_eq_add_neg (homo p g - homo q g)]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [abs_add_le (mean p g - mixed) (mixed - mean q g)])
    _ ≤ _ := by dsimp only [dist] at *; linarith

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
  sorry

end Drift
