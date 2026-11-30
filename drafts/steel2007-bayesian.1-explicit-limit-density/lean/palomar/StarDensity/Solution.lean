import Mathlib

namespace StarDensityChallenge
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

def scalarSum (g : ℝ ≃o ℝ) (a b c t : ℝ) : ℝ :=
  g.symm (t + a) + g.symm (t + b) + g.symm (t + c)

def lower (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - max a (max b c)
def upper (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - min a (min b c)

def prob1 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₁ x / (f₁ x + f₂ y + f₃ (-x-y))
def prob2 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₂ y / (f₁ x + f₂ y + f₃ (-x-y))

def j11 (A B C a c : ℝ) : ℝ :=
  (A*a*(A+B+C) - A*(A*a-C*c)) / (A+B+C)^2
def j12 (A B C b c : ℝ) : ℝ :=
  (-A*(B*b-C*c)) / (A+B+C)^2
def j21 (A B C a c : ℝ) : ℝ :=
  (-B*(A*a-C*c)) / (A+B+C)^2
def j22 (A B C b c : ℝ) : ℝ :=
  (B*b*(A+B+C) - B*(B*b-C*c)) / (A+B+C)^2

def jacobian (A B C a b c : ℝ) : ℝ :=
  j11 A B C a c * j22 A B C b c - j12 A B C b c * j21 A B C a c

def logOddsDet (a b c : ℝ) : ℝ := (a+c)*(b+c)-c*c

def densityExpression (p q r a b c gaussian : ℝ) : ℝ :=
  gaussian / (p*q*r*(a*b+a*c+b*c))

/-- Unnormalized half-line Gaussian Laplace kernel. Its common scale cancels. -/
def kernel (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (z*u-u^2/2)
def kernelPrime (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (z*u-u^2/2)
def kernelLog (z : ℝ) : ℝ := Real.log (kernel z)
def kernelSlope (z : ℝ) : ℝ := kernelPrime z / kernel z

theorem scalarSum_strictMono (g : ℝ ≃o ℝ) (a b c : ℝ) :
    StrictMono (scalarSum g a b c) := by
  intro x y hxy
  have h₁ := g.symm.strictMono (add_lt_add_left hxy a)
  have h₂ := g.symm.strictMono (add_lt_add_left hxy b)
  have h₃ := g.symm.strictMono (add_lt_add_left hxy c)
  exact add_lt_add (add_lt_add h₁ h₂) h₃

theorem scalarSum_continuous (g : ℝ ≃o ℝ) (a b c : ℝ) :
    Continuous (scalarSum g a b c) := by
  exact ((g.symm.continuous.comp (continuous_id.add continuous_const)).add
    (g.symm.continuous.comp (continuous_id.add continuous_const))).add
    (g.symm.continuous.comp (continuous_id.add continuous_const))

theorem scalarSum_lower (g : ℝ ≃o ℝ) (a b c : ℝ) :
    scalarSum g a b c (lower g a b c) ≤ 0 := by
  have ha : a ≤ max a (max b c) := le_max_left _ _
  have hb : b ≤ max a (max b c) := (le_max_left b c).trans (le_max_right _ _)
  have hc : c ≤ max a (max b c) := (le_max_right b c).trans (le_max_right _ _)
  have h₁ : g.symm (lower g a b c + a) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + a ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  have h₂ : g.symm (lower g a b c + b) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + b ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  have h₃ : g.symm (lower g a b c + c) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + c ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  dsimp [scalarSum]
  linarith

theorem scalarSum_upper (g : ℝ ≃o ℝ) (a b c : ℝ) :
    0 ≤ scalarSum g a b c (upper g a b c) := by
  have ha : min a (min b c) ≤ a := min_le_left _ _
  have hb : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left b c)
  have hc : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right b c)
  have h₁ : 0 ≤ g.symm (upper g a b c + a) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + a by dsimp [upper]; linarith)
    simpa using h
  have h₂ : 0 ≤ g.symm (upper g a b c + b) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + b by dsimp [upper]; linarith)
    simpa using h
  have h₃ : 0 ≤ g.symm (upper g a b c + c) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + c by dsimp [upper]; linarith)
    simpa using h
  dsimp [scalarSum]
  linarith

theorem scalar_root_existsUnique (g : ℝ ≃o ℝ) (a b c : ℝ) :
    ∃! t : ℝ, scalarSum g a b c t = 0 := by
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (scalarSum_continuous g a b c)
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    (scalarSum_lower g a b c) (scalarSum_upper g a b c)
  refine ⟨t, ht, ?_⟩
  intro s hs
  exact (scalarSum_strictMono g a b c).injective (hs.trans ht.symm)

theorem scalar_root_bracket (g : ℝ ≃o ℝ) (a b c t : ℝ)
    (ht : scalarSum g a b c t = 0) :
    lower g a b c ≤ t ∧ t ≤ upper g a b c := by
  constructor
  · by_contra! h
    have hmono := scalarSum_strictMono g a b c h
    have hlo := scalarSum_lower g a b c
    linarith
  · by_contra! h
    have hmono := scalarSum_strictMono g a b c h
    have hhi := scalarSum_upper g a b c
    linarith

theorem decoded_mass (g : ℝ ≃o ℝ) (p w t : ℝ) (hp : 0 < p) (hw : 0 < w) :
    w * Real.exp (g (g.symm (t + Real.log p - Real.log w))) = Real.exp t * p := by
  rw [g.apply_symm_apply, Real.exp_sub, Real.exp_add, Real.exp_log hp, Real.exp_log hw]
  field_simp [ne_of_gt hw]

theorem decoded_normalization (g : ℝ ≃o ℝ) (p q r u v w t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hs : p+q+r=1) :
    let A := u * Real.exp (g (g.symm (t + Real.log p - Real.log u)))
    let B := v * Real.exp (g (g.symm (t + Real.log q - Real.log v)))
    let C := w * Real.exp (g (g.symm (t + Real.log r - Real.log w)))
    A/(A+B+C)=p ∧ B/(A+B+C)=q ∧ C/(A+B+C)=r := by
  dsimp
  rw [decoded_mass g p u t hp hu, decoded_mass g q v t hq hv,
    decoded_mass g r w t hr hw]
  have he : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  have hsum : Real.exp t*p+Real.exp t*q+Real.exp t*r=Real.exp t := by
    calc
      _ = Real.exp t * (p+q+r) := by ring
      _ = Real.exp t := by rw [hs]; ring
  rw [hsum]
  constructor
  · field_simp
  constructor <;> field_simp

theorem decoded_plane (g : ℝ ≃o ℝ) (a b c t : ℝ)
    (ht : scalarSum g a b c t = 0) :
    g.symm (t+c) = -g.symm (t+a)-g.symm (t+b) := by
  dsimp [scalarSum] at ht
  linarith

theorem equal_logodds_plane_unique (g : ℝ ≃o ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : g x₁-g x₃=g y₁-g y₃) (h₂ : g x₂-g x₃=g y₂-g y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  have hshift₁ : g x₁-g y₁=g x₃-g y₃ := by linarith
  have hshift₂ : g x₂-g y₂=g x₃-g y₃ := by linarith
  have h₃ : g x₃=g y₃ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hx₃ : x₃<y₃ := (g.strictMono.lt_iff_lt).mp h
      have hx₁ : x₁<y₁ := (g.strictMono.lt_iff_lt).mp (by linarith)
      have hx₂ : x₂<y₂ := (g.strictMono.lt_iff_lt).mp (by linarith)
      linarith
    · have hx₃ : y₃<x₃ := (g.strictMono.lt_iff_lt).mp h
      have hx₁ : y₁<x₁ := (g.strictMono.lt_iff_lt).mp (by linarith)
      have hx₂ : y₂<x₂ := (g.strictMono.lt_iff_lt).mp (by linarith)
      linarith
  exact ⟨g.injective (by linarith), g.injective (by linarith), g.injective h₃⟩

theorem prob1_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ t y)
      (j11 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  have hn : HasDerivAt (fun t : ℝ => -t-y) (-1) x := by
    simpa using (hasDerivAt_id' x).neg.sub_const y
  have hc : HasDerivAt (fun t => f₃ (-t-y)) (-(f₃ (-x-y)*c)) x := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp x hn
  have hd := (h₁.fun_add (hasDerivAt_const x (f₂ y))).fun_add hc
  simpa only [prob1, j11, add_zero, sub_eq_add_neg] using h₁.fun_div hd hs

theorem prob1_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ x t)
      (j12 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  have hn : HasDerivAt (fun t : ℝ => -x-t) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub (-x)
  have hc : HasDerivAt (fun t => f₃ (-x-t)) (-(f₃ (-x-y)*c)) y := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp y hn
  have hd := ((hasDerivAt_const y (f₁ x)).fun_add h₂).fun_add hc
  simpa only [prob1, j12, zero_add, zero_mul, sub_eq_add_neg, neg_mul] using
    (hasDerivAt_const y (f₁ x)).fun_div hd hs

theorem prob2_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ t y)
      (j21 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  have hn : HasDerivAt (fun t : ℝ => -t-y) (-1) x := by
    simpa using (hasDerivAt_id' x).neg.sub_const y
  have hc : HasDerivAt (fun t => f₃ (-t-y)) (-(f₃ (-x-y)*c)) x := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp x hn
  have hd := (h₁.fun_add (hasDerivAt_const x (f₂ y))).fun_add hc
  simpa only [prob2, j21, add_zero, zero_add, zero_mul, sub_eq_add_neg, neg_mul] using
    (hasDerivAt_const x (f₂ y)).fun_div hd hs

theorem prob2_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ x t)
      (j22 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  have hn : HasDerivAt (fun t : ℝ => -x-t) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub (-x)
  have hc : HasDerivAt (fun t => f₃ (-x-t)) (-(f₃ (-x-y)*c)) y := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp y hn
  have hd := ((hasDerivAt_const y (f₁ x)).fun_add h₂).fun_add hc
  simpa only [prob2, j22, zero_add, sub_eq_add_neg] using h₂.fun_div hd hs

theorem jacobian_identity (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c = A*B*C*(a*b+a*c+b*c)/(A+B+C)^3 := by
  dsimp [jacobian,j11,j12,j21,j22]
  field_simp [hs]
  <;> ring

theorem jacobian_simplex (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c =
      (A/(A+B+C))*(B/(A+B+C))*(C/(A+B+C))*(a*b+a*c+b*c) := by
  rw [jacobian_identity A B C a b c hs]
  field_simp [hs]
  <;> ring

theorem logOddsDet_identity (a b c : ℝ) :
    logOddsDet a b c = a*b+a*c+b*c := by
  dsimp [logOddsDet]
  ring

theorem jacobian_positive (A B C a b c : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < jacobian A B C a b c := by
  have hs : 0 < A+B+C := by positivity
  rw [jacobian_identity A B C a b c (ne_of_gt hs)]
  positivity

theorem inverse_matrix_identity (a b c : ℝ) (hd : a*b+a*c+b*c ≠ 0) :
    ((a+c)*((b+c)/(a*b+a*c+b*c)) + c*(-c/(a*b+a*c+b*c))=1) ∧
    ((a+c)*(-c/(a*b+a*c+b*c)) + c*((a+c)/(a*b+a*c+b*c))=0) := by
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  · convert div_self hd using 1 <;> ring
  · rw [show (a+c)*(-c)+c*(a+c) = 0 by ring, zero_div]

theorem density_positive (p q r a b c gaussian : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hg : 0<gaussian) :
    0 < densityExpression p q r a b c gaussian := by
  dsimp [densityExpression]
  positivity

theorem gaussian_plane_identity (x y : ℝ) :
    x^2+y^2+(-x-y)^2 = 2*(x^2+x*y+y^2) := by ring

theorem center_jacobian (A m : ℝ) (hA : A ≠ 0) :
    jacobian A A A m m m = m^2/9 := by
  have hs : A+A+A ≠ 0 := by intro h; apply hA; linarith
  rw [jacobian_identity A A A m m m hs]
  field_simp [hA, hs]
  <;> ring

open MeasureTheory Filter Set Real
open scoped Topology

theorem kernel_integrable (z : ℝ) :
    Integrable (fun u : ℝ => Real.exp (z*u-u^2/2)) := by
  have hb : Integrable (fun u : ℝ => Real.exp (z^2) * Real.exp (-(1/4 : ℝ)*u^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ)<1/4)).const_mul _
  refine hb.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (z-u/2)]

theorem kernel_derivative_data (z : ℝ) :
    IntegrableOn (fun u : ℝ => u * Real.exp (z*u-u^2/2)) (Ioi 0) ∧
    HasDerivAt kernel (kernelPrime z) z := by
  let M : ℝ := |z|+1
  let bound : ℝ → ℝ := fun u => Real.exp (M^2) * (|u| * Real.exp (-(1/4 : ℝ)*u^2))
  have hb : Integrable bound := by
    convert ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ)<1/4)).norm).const_mul
      (Real.exp (M^2)) using 1
    funext u
    simp [bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd : ∀ x u : ℝ,
      HasDerivAt (fun t => Real.exp (t*u-u^2/2)) (u*Real.exp (x*u-u^2/2)) x := by
    intro x u
    simpa [mul_comm] using (((hasDerivAt_id' x).mul_const u).sub_const (u^2/2)).exp
  have hbound : ∀ u x : ℝ, x ∈ Ioo (z-1) (z+1) →
      ‖u*Real.exp (x*u-u^2/2)‖ ≤ bound u := by
    intro u x hx
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hl : -M ≤ x := by dsimp [M]; linarith [neg_abs_le z, hx.1]
    have hu : x ≤ M := by dsimp [M]; linarith [le_abs_self z, hx.2]
    have hs : x^2 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0≤M+x)]
    have he : x*u-u^2/2 ≤ M^2+(-(1/4 : ℝ)*u^2) := by
      nlinarith [sq_nonneg (x-u/2)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |u| * Real.exp (M^2+(-(1/4 : ℝ)*u^2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (abs_nonneg _)
      _ = bound u := by rw [Real.exp_add]; dsimp [bound]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x u : ℝ => Real.exp (x*u-u^2/2))
    (F' := fun x u : ℝ => u*Real.exp (x*u-u^2/2))
    (s := Ioo (z-1) (z+1)) (bound := bound)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x =>
      (show Continuous (fun u : ℝ => Real.exp (x*u-u^2/2)) by fun_prop).aestronglyMeasurable)
    (kernel_integrable z).integrableOn
    (show AEStronglyMeasurable (fun u : ℝ => u*Real.exp (z*u-u^2/2))
      (volume.restrict (Ioi (0 : ℝ))) from
      (show Continuous (fun u : ℝ => u*Real.exp (z*u-u^2/2)) by fun_prop).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u x hx => hbound u x hx) hb.integrableOn
    (Filter.Eventually.of_forall fun u x _ => hd x u)
  exact h

theorem kernel_pos (z : ℝ) : 0 < kernel z := by
  have hs : Function.support (fun u : ℝ => Real.exp (z*u-u^2/2)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro u _
    exact (Real.exp_pos _).ne'
  rw [kernel, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
  · exact (kernel_integrable z).integrableOn

theorem kernelPrime_pos (z : ℝ) : 0 < kernelPrime z := by
  have hs : Function.support (fun u : ℝ => u*Real.exp (z*u-u^2/2)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro u hu
    exact mul_ne_zero (ne_of_gt hu) (Real.exp_pos _).ne'
  rw [kernelPrime, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [hs, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (mul_pos hu (Real.exp_pos _)).le
  · exact (kernel_derivative_data z).1

theorem kernel_hasDerivAt (z : ℝ) : HasDerivAt kernel (kernelPrime z) z :=
  (kernel_derivative_data z).2

theorem kernel_strictMono : StrictMono kernel :=
  strictMono_of_hasDerivAt_pos kernel_hasDerivAt kernelPrime_pos

theorem kernel_continuous : Continuous kernel :=
  continuous_iff_continuousAt.mpr fun z => (kernel_hasDerivAt z).continuousAt

theorem kernel_negative_bound (z : ℝ) (hz : z < 0) : kernel z ≤ -1/z := by
  calc
    kernel z ≤ ∫ u in Ioi (0 : ℝ), Real.exp (z*u) := by
      apply setIntegral_mono_on (kernel_integrable z).integrableOn
        (integrableOn_exp_mul_Ioi hz 0) measurableSet_Ioi
      intro u _
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg u]
    _ = -1/z := by rw [integral_exp_mul_Ioi hz]; simp

theorem kernel_positive_bound (z : ℝ) (hz : 0 ≤ z) : Real.exp (z-2) ≤ kernel z := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := by
    intro u hu
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hu.1
  calc
    Real.exp (z-2) = ∫ u in Icc (1 : ℝ) 2, Real.exp (z-2) := by
      simp [Measure.real, show (2 : ℝ) - 1 = 1 by norm_num]
    _ ≤ ∫ u in Icc (1 : ℝ) 2, Real.exp (z*u-u^2/2) := by
      apply setIntegral_mono_on (μ := volume)
        (show IntegrableOn (fun _ : ℝ => Real.exp (z-2)) (Icc 1 2) from
          continuous_const.integrableOn_Icc)
        (kernel_integrable z).integrableOn measurableSet_Icc
      intro u hu
      apply Real.exp_le_exp.mpr
      have hsq : u^2 ≤ 4 := by nlinarith [hu.1, hu.2]
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hu.1)]
    _ ≤ kernel z := by
      exact setIntegral_mono_set (kernel_integrable z).integrableOn
        (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)

theorem kernelLog_strictMono : StrictMono kernelLog := by
  intro x y h
  exact Real.log_lt_log (kernel_pos x) (kernel_strictMono h)

theorem kernelLog_surjective : Function.Surjective kernelLog := by
  intro y
  let L : ℝ := -2 / Real.exp y
  let U : ℝ := |y|+3
  have he : 0 < Real.exp y := Real.exp_pos _
  have hL : L < 0 := by
    dsimp [L]
    exact div_neg_of_neg_of_pos (by norm_num) he
  have hlo : kernel L ≤ Real.exp y := by
    have h := kernel_negative_bound L hL
    have hval : -1/L=Real.exp y/2 := by dsimp [L]; field_simp [ne_of_gt he] <;> ring
    rw [hval] at h
    linarith
  have hhi : Real.exp y ≤ kernel U := by
    have h := kernel_positive_bound U (by dsimp [U]; positivity)
    have hu : y ≤ U-2 := by dsimp [U]; linarith [le_abs_self y]
    exact (Real.exp_le_exp.mpr hu).trans h
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ kernel_continuous
    (continuous_const : Continuous (fun _ : ℝ => Real.exp y)) hlo hhi
  refine ⟨x, ?_⟩
  dsimp [kernelLog]
  rw [hx, Real.log_exp]

theorem kernel_log_iso_exists : ∃ g : ℝ ≃o ℝ, ∀ z, g z = kernelLog z := by
  let g : ℝ ≃o ℝ := OrderIso.ofBijective kernelLog
    ⟨kernelLog_strictMono.injective, kernelLog_surjective⟩
    (fun _ _ => kernelLog_strictMono.le_iff_le)
  exact ⟨g, fun _ => rfl⟩

theorem actual_kernel_inverse :
    ∃ g : ℝ ≃o ℝ, (∀ z, g z = kernelLog z) ∧
      ∀ a b c : ℝ, ∃! t : ℝ, scalarSum g a b c t = 0 := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  exact ⟨g, hg, scalar_root_existsUnique g⟩

theorem kernelSlope_pos (z : ℝ) : 0 < kernelSlope z :=
  div_pos (kernelPrime_pos z) (kernel_pos z)

theorem kernel_hasDerivAt_slope (z : ℝ) :
    HasDerivAt kernel (kernel z * kernelSlope z) z := by
  convert kernel_hasDerivAt z using 1
  dsimp [kernelSlope]
  field_simp [ne_of_gt (kernel_pos z)]

theorem weighted_kernel_hasDerivAt (z w : ℝ) :
    HasDerivAt (fun x => w*kernel x) ((w*kernel z)*kernelSlope z) z := by
  convert (kernel_hasDerivAt_slope z).const_mul w using 1 <;> ring

theorem actual_kernel_jacobian_positive (x y u v w : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    0 < jacobian (u*kernel x) (v*kernel y) (w*kernel (-x-y))
      (kernelSlope x) (kernelSlope y) (kernelSlope (-x-y)) := by
  exact jacobian_positive _ _ _ _ _ _
    (mul_pos hu (kernel_pos _)) (mul_pos hv (kernel_pos _))
    (mul_pos hw (kernel_pos _)) (kernelSlope_pos _) (kernelSlope_pos _)
    (kernelSlope_pos _)


theorem actual_posterior_inverse_exists (p q r u v w : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : p+q+r=1) :
    ∃ x y z : ℝ, x+y+z=0 ∧
      (u*kernel x)/(u*kernel x+v*kernel y+w*kernel z)=p ∧
      (v*kernel y)/(u*kernel x+v*kernel y+w*kernel z)=q ∧
      (w*kernel z)/(u*kernel x+v*kernel y+w*kernel z)=r := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  let a := Real.log p-Real.log u
  let b := Real.log q-Real.log v
  let c := Real.log r-Real.log w
  obtain ⟨t, ht, _⟩ := scalar_root_existsUnique g a b c
  refine ⟨g.symm (t+a), g.symm (t+b), g.symm (t+c), ?_, ?_⟩
  · exact ht
  · have hkg : ∀ z : ℝ, Real.exp (g z)=kernel z := by
      intro z
      rw [hg]
      exact Real.exp_log (kernel_pos z)
    have h := decoded_normalization g p q r u v w t hp hq hr hu hv hw hs
    simpa only [hkg, a, b, c, sub_eq_add_neg, add_assoc] using h

theorem actual_kernel_ratio_injective (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : kernel x₁/kernel x₃=kernel y₁/kernel y₃)
    (h₂ : kernel x₂/kernel x₃=kernel y₂/kernel y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  obtain ⟨g, hg⟩ := kernel_log_iso_exists
  have hlog₁ : kernelLog x₁-kernelLog x₃=kernelLog y₁-kernelLog y₃ := by
    have h := congrArg Real.log h₁
    simpa only [kernelLog, Real.log_div (ne_of_gt (kernel_pos x₁)) (ne_of_gt (kernel_pos x₃)),
      Real.log_div (ne_of_gt (kernel_pos y₁)) (ne_of_gt (kernel_pos y₃))] using h
  have hlog₂ : kernelLog x₂-kernelLog x₃=kernelLog y₂-kernelLog y₃ := by
    have h := congrArg Real.log h₂
    simpa only [kernelLog, Real.log_div (ne_of_gt (kernel_pos x₂)) (ne_of_gt (kernel_pos x₃)),
      Real.log_div (ne_of_gt (kernel_pos y₂)) (ne_of_gt (kernel_pos y₃))] using h
  apply equal_logodds_plane_unique g x₁ x₂ x₃ y₁ y₂ y₃ hx hy
  · simpa only [hg] using hlog₁
  · simpa only [hg] using hlog₂

end
end StarDensityChallenge
