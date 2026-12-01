import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Quartet identifiability for a continuous gamma rate with an invariant class.
Lengths in this development absorb the gamma scale. -/
namespace F81
open Set

private def DerivOnRay (f d : ℝ → ℝ) : Prop := ∀ x, 0 ≤ x → HasDerivAt f (d x) x
private def Up (d : ℝ → ℝ) : Prop := ∀ x y, 0 ≤ x → x < y → 0 ≤ d x → 0 < d y
private def Valley (f : ℝ → ℝ) : Prop :=
  ∀ x y z, 0 ≤ x → x < y → y < z → f x ≤ f y → f y < f z

private theorem slope {f d : ℝ → ℝ} (hd : DerivOnRay f d) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : ∃ u ∈ Ioo a b, d u = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f d hab
    (fun x hx => (hd x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ha.trans hx.1.le))

private theorem valley_of_up {f d : ℝ → ℝ} (hd : DerivOnRay f d) (hu : Up d) : Valley f := by
  intro x y z hx hxy hyz h
  obtain ⟨u, hu', eu⟩ := slope hd hx hxy
  obtain ⟨v, hv', ev⟩ := slope hd (hx.trans hxy.le) hyz
  have hdu : 0 ≤ d u := eu ▸ div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy.le)
  have hdv := hu u v (hx.trans hu'.1.le) (hu'.2.trans hv'.1) hdu
  rw [ev] at hdv
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hyz)).mp hdv)

/-- Move both endpoints of a secant to the right. Strictly advancing the left
endpoint suffices, even if the right endpoints coincide. -/
private theorem move {g : ℝ → ℝ} (hg : Valley g) {x y u v : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hxu : x < u) (hyv : y ≤ v) (huv : u < v)
    (h : g x ≤ g y) : g u < g v := by
  rcases lt_trichotomy u y with huy | rfl | hyu
  · have hgy : g u < g y := by
      by_contra! hh
      exact (not_lt_of_ge hh) (hg x u y hx hxu huy (h.trans hh))
    rcases hyv.eq_or_lt with rfl | hyv
    · exact hgy
    · exact hgy.trans (hg x y v hx hxy hyv h)
  · exact hg x u v hx hxu huv h
  · exact hg y u v (hx.trans hxy.le) hyu huv (hg x y u hx hxy hyu h).le

private def inc (f : ℝ → ℝ) (h x : ℝ) := f (x+h) - f x

private theorem inc_valley {f d : ℝ → ℝ} (hd : DerivOnRay f d) (hv : Valley d)
    {h : ℝ} (hh : 0 < h) : Valley (inc f h) := by
  apply valley_of_up (d := inc d h)
  · intro x hx
    have hs := (hd (x+h) (by linarith)).comp x ((hasDerivAt_id x).add_const h)
    simpa [inc, Function.comp_def] using hs.sub (hd x hx)
  · intro x y hx hxy hdx
    apply sub_pos.mpr
    exact move hv hx (by linarith : x < x+h) hxy (by linarith : x+h ≤ y+h)
      (by linarith) (sub_nonneg.mp hdx)

private theorem rectangles {f d : ℝ → ℝ} (hd : DerivOnRay f d) (hv : Valley d)
    {a A c C e : ℝ} (ha : 0 < a) (hA : a < A) (hc : 0 < c) (hC : c < C) (he : 0 ≤ e)
    (base : f (A+C) + f 0 = f A + f C) :
    f (e+A+C) + f (e+a+c) > f (e+A+c) + f (e+a+C) := by
  have h₁ := inc_valley hd hv (hc.trans hC)
  have eq : inc f C 0 ≤ inc f C A := by simp [inc]; linarith
  have h₂ := move h₁ (x := 0) (y := A) (u := a) (v := A) le_rfl (ha.trans hA) ha le_rfl hA eq
  have h₃ := inc_valley hd hv (sub_pos.mpr hA)
  have h₄ : inc f (A-a) a ≤ inc f (A-a) (a+C) := by
    simp only [inc, zero_add] at h₂ ⊢
    rw [show a + (A-a) = A by ring, show a+C+(A-a)=A+C by ring]; linarith
  have h₅ := move h₃ ha.le (show a < a+C by linarith) (show a < e+a+c by linarith)
    (show a+C ≤ e+a+C by linarith) (show e+a+c < e+a+C by linarith) h₄
  simp only [inc] at h₅
  rw [show e+a+c+(A-a)=e+A+c by ring, show e+a+C+(A-a)=e+A+C by ring] at h₅
  linarith

private noncomputable def width (a d t : ℝ) := d + (1+t) ^ (-a)
private noncomputable def warp (a b d t : ℝ) := (width a d t) ^ (-b)
private noncomputable def speed (a b d t : ℝ) :=
  a*b * (width a d t)^(-b-1) * (1+t)^(-a-1)
private noncomputable def score (a b d t : ℝ) :=
  (a+1)*d + (1-a*b)*(1+t)^(-a)
private noncomputable def bend (a b d t : ℝ) :=
  (speed a b d t / ((1+t)*width a d t)) * score a b d t

private theorem width_pos {a d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : 0 < width a d t := by
  unfold width; positivity

private theorem width_deriv {a d t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (width a d) ((-a)*(1+t)^(-a-1)) t := by
  have hu := (hasDerivAt_id t).const_add (1:ℝ)
  have hs := (hu.rpow_const (p := -a) (Or.inl (show (1:ℝ)+t ≠ 0 by linarith))).const_add d
  unfold width
  simpa only [id_eq, one_mul] using hs

private theorem warp_deriv {a b d : ℝ} (hd : 0 ≤ d) : DerivOnRay (warp a b d) (speed a b d) := by
  intro t ht
  have hw := (width_deriv (a := a) (d := d) ht).rpow_const (p := -b)
    (Or.inl (width_pos hd ht).ne')
  convert hw using 1
  unfold speed; ring

private theorem neg_speed_deriv {a b d : ℝ} (hd : 0 ≤ d) :
    DerivOnRay (fun t => -speed a b d t) (bend a b d) := by
  intro t ht
  have hu : 0 < 1+t := by linarith
  have hw := width_pos (a := a) hd ht
  have h₁ := ((width_deriv (a := a) (d := d) ht).rpow_const (p := -b-1) (Or.inl hw.ne')).const_mul (a*b)
  have h₂ := ((hasDerivAt_id t).const_add (1:ℝ)).rpow_const (p := -a-1) (Or.inl hu.ne')
  have hh := (h₁.mul h₂).neg
  convert hh using 1
  dsimp only [id_eq]
  unfold bend speed score
  rw [Real.rpow_sub_one hw.ne' (-b-1), Real.rpow_sub_one hu.ne' (-a-1)]
  rw [Real.rpow_sub_one hu.ne' (-a)]
  field_simp [hu.ne', hw.ne']
  unfold width
  ring

private theorem bend_up {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hn : ¬ (d = 0 ∧ a*b = 1)) : Up (bend a b d) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < speed a b d t / ((1+t)*width a d t) := by
    have := width_pos (a := a) hd ht
    unfold speed; positivity
  intro x y hx hxy h
  have hy := hx.trans hxy.le
  have sx := (mul_nonneg_iff_of_pos_left (hp x hx)).mp h
  apply mul_pos (hp y hy)
  unfold score at *
  rcases lt_trichotomy (a*b) 1 with hab | hab | hab
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
  · have hd' : 0 < d := lt_of_le_of_ne hd (fun h => hn ⟨h.symm, hab⟩)
    rw [hab, sub_self, zero_mul, add_zero]; positivity
  · have hp' := Real.rpow_lt_rpow_of_neg (show 0 < 1+x by linarith)
      (show 1+x < 1+y by linarith) (show -a < 0 by linarith)
    have := mul_lt_mul_of_neg_left hp' (show 1-a*b < 0 by linarith)
    linarith

/-- Two rectangle identities force equality of the invariant fractions and shapes
in the normalized inverse transform. The ordering of the two fractions gives d ≥ 0. -/
theorem warp_rigidity {α b d a A c C e : ℝ} (hα : 0 < α) (hb : 0 < b) (hd : 0 ≤ d)
    (ha : 0 < a) (hA : a < A) (hc : 0 < c) (hC : c < C) (he : 0 ≤ e)
    (base : warp α b d (A+C) + warp α b d 0 = warp α b d A + warp α b d C)
    (top : warp α b d (e+A+C) + warp α b d (e+a+c) =
      warp α b d (e+A+c) + warp α b d (e+a+C)) : d = 0 ∧ α*b = 1 := by
  by_contra hn
  have hv := valley_of_up (neg_speed_deriv (a := α) (b := b) hd) (bend_up hα hb hd hn)
  have hh : DerivOnRay (fun t => -warp α b d t) (fun t => -speed α b d t) :=
    fun t ht => (warp_deriv hd t ht).neg
  have hh' := rectangles hh hv ha hA hc hC he (by linarith)
  linarith

/-- Length units absorb the scale of the gamma law. -/
noncomputable def survival (p α t : ℝ) := p + (1-p)*(1+t)^(-α)

structure Rates where
  p : ℝ
  shape : ℝ
  mass_nonneg : 0 ≤ p
  mass_lt_one : p < 1
  shape_pos : 0 < shape

/-- Pendant lengths are positive. Zero internal length represents the star. -/
structure Geometry where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  e_nonneg : 0 ≤ e

inductive Reading | empty | left | right | both | cross | leftTriple | rightTriple | allFour
  deriving DecidableEq, Fintype

open Reading

def span (g : Geometry) : Reading → ℝ
  | empty => 0
  | left => g.a+g.b
  | right => g.c+g.d
  | both => (g.a+g.b)+(g.c+g.d)
  | cross => g.e+g.a+g.c
  | leftTriple => g.e+(g.a+g.b)+g.c
  | rightTriple => g.e+g.a+(g.c+g.d)
  | allFour => g.e+(g.a+g.b)+(g.c+g.d)

private theorem span_nn (g : Geometry) (i : Reading) : 0 ≤ span g i := by
  have := g.a_pos; have := g.b_pos; have := g.c_pos; have := g.d_pos; have := g.e_nonneg
  cases i <;> dsimp [span] <;> linarith

noncomputable def readings (r : Rates) (g : Geometry) (i : Reading) := survival r.p r.shape (span g i)

private theorem warp_match (r s : Rates) {x y : ℝ} (hy : 0 ≤ y)
    (eq : survival r.p r.shape x = survival s.p s.shape y) :
    warp r.shape (1/s.shape) ((r.p-s.p)/(1-r.p)) x =
    ((1-s.p)/(1-r.p))^(-(1/s.shape)) * (1+y) := by
  have hr := sub_pos.mpr r.mass_lt_one
  have hs := sub_pos.mpr s.mass_lt_one
  have hβ := s.shape_pos.ne'
  have hu : 0 < 1+y := by linarith
  have he : width r.shape ((r.p-s.p)/(1-r.p)) x =
      ((1-s.p)/(1-r.p)) * (1+y)^(-s.shape) := by
    unfold width; field_simp [hr.ne']; unfold survival at eq; linarith
  unfold warp
  rw [he, Real.mul_rpow (div_nonneg hs.le hr.le) (Real.rpow_nonneg hu.le _),
    ← Real.rpow_mul hu.le, show (-s.shape)*(-(1/s.shape)) = 1 by field_simp, Real.rpow_one]

private theorem ordered_rates (r s : Rates) (g k : Geometry) (horder : s.p ≤ r.p)
    (h : readings r g = readings s k) : r.p = s.p ∧ r.shape = s.shape := by
  let D := (r.p-s.p)/(1-r.p)
  let B := 1/s.shape
  let K := ((1-s.p)/(1-r.p))^(-B)
  have he (i : Reading) : warp r.shape B D (span g i) = K*(1+span k i) :=
    warp_match r s (span_nn k i) (congrFun h i)
  have hb := he both; have hl := he left; have hr := he right; have h0 := he empty
  have h4 := he allFour; have h2 := he cross; have h3 := he leftTriple; have h3' := he rightTriple
  simp only [span] at hb hl hr h0 h4 h2 h3 h3'
  have hw := warp_rigidity (α := r.shape) (b := B) (d := D) r.shape_pos
    (one_div_pos.mpr s.shape_pos) (div_nonneg (sub_nonneg.mpr horder) (sub_pos.mpr r.mass_lt_one).le)
    g.a_pos (show g.a < g.a+g.b by linarith [g.b_pos]) g.c_pos
    (show g.c < g.c+g.d by linarith [g.d_pos]) g.e_nonneg (by linarith) (by linarith)
  obtain ⟨hd, hα⟩ := hw
  have hn := (sub_pos.mpr r.mass_lt_one).ne'
  dsimp [D] at hd
  dsimp [B] at hα
  field_simp [hn] at hd
  field_simp [s.shape_pos.ne'] at hα
  exact ⟨by linarith, by linarith⟩

/-- On a known split the seven nonconstant survivals identify both rate parameters
and all five lengths, including the zero internal length of a star. -/
theorem readings_injective (r s : Rates) (g k : Geometry) (h : readings r g = readings s k) :
    r = s ∧ g = k := by
  have ⟨hp, hα⟩ : r.p = s.p ∧ r.shape = s.shape := by
    rcases le_total s.p r.p with hh | hh
    · exact ordered_rates r s g k hh h
    · obtain ⟨hp,hα⟩ := ordered_rates s r k g hh h.symm; exact ⟨hp.symm,hα.symm⟩
  have he (i : Reading) : span g i = span k i := by
    have hi := congrFun h i
    change survival r.p r.shape (span g i) = survival s.p s.shape (span k i) at hi
    unfold survival at hi
    rw [← hp, ← hα] at hi
    have hp' := (sub_pos.mpr r.mass_lt_one).ne'
    have hpow := mul_left_cancel₀ hp' (add_left_cancel hi)
    have hu := (Real.rpow_left_inj (show 0 ≤ 1+span g i by linarith [span_nn g i])
      (show 0 ≤ 1+span k i by linarith [span_nn k i]) (neg_ne_zero.mpr r.shape_pos.ne')).mp hpow
    linarith
  have hl := he left; have hr := he right; have h₂ := he cross
  have h₃ := he leftTriple; have h₃' := he rightTriple
  simp only [span] at hl hr h₂ h₃ h₃'
  constructor
  · cases r; cases s; congr
  · cases g; cases k; congr <;> dsimp at * <;> linarith

end F81

namespace F81

/-- Tangent to length recovered by a perturbation of the rate parameters.
The coefficients absorb the two nonzero factors from implicit differentiation. -/
noncomputable def lengthTangent (α h k x : ℝ) :=
  h * ((1+x)^(α+1) - (1+x)) + k * ((1+x)*Real.log (1+x))

private noncomputable def tangentSpeed (α h k x : ℝ) :=
  h*((α+1)*(1+x)^α - 1) + k*(Real.log (1+x)+1)

private theorem tangent_deriv (α h k : ℝ) :
    DerivOnRay (lengthTangent α h k) (tangentSpeed α h k) := by
  intro x hx
  have hu : 0 < 1+x := by linarith
  have u : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hh := ((((u.rpow_const (p := α+1) (Or.inl hu.ne')).sub u).const_mul h).add
    ((u.mul (u.log hu.ne')).const_mul k))
  convert hh using 1
  simp only [tangentSpeed, add_sub_cancel_right, one_mul]
  field_simp [hu.ne']

private noncomputable def tangentBend (α h k x : ℝ) :=
  (h*α*(α+1)*(1+x)^α + k)/(1+x)

private theorem speed_deriv (α h k : ℝ) :
    DerivOnRay (tangentSpeed α h k) (tangentBend α h k) := by
  intro x hx
  have hu : 0 < 1+x := by linarith
  have u : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hh := (((((u.rpow_const (p := α) (Or.inl hu.ne')).const_mul (α+1)).sub_const 1).const_mul h).add
    (((u.log hu.ne').add_const 1).const_mul k))
  convert hh using 1
  simp only [tangentBend, one_mul, Real.rpow_sub_one hu.ne' α]
  field_simp [hu.ne']; ring

private theorem signed_tangent {α h k a A c C e : ℝ} (hα : 0 < α)
    (hsign : 0 < h ∨ (h = 0 ∧ 0 < k)) (ha : 0 < a) (hA : a < A)
    (hc : 0 < c) (hC : c < C) (he : 0 ≤ e)
    (base : lengthTangent α h k (A+C) + lengthTangent α h k 0 =
      lengthTangent α h k A + lengthTangent α h k C) :
    lengthTangent α h k (e+A+C) + lengthTangent α h k (e+a+c) >
      lengthTangent α h k (e+A+c) + lengthTangent α h k (e+a+C) := by
  apply rectangles (tangent_deriv α h k) _ ha hA hc hC he base
  apply valley_of_up (speed_deriv α h k)
  intro x y hx hxy hb
  have ux : 0 < 1+x := by linarith
  have uy : 0 < 1+y := by linarith
  unfold tangentBend at *
  apply div_pos _ uy
  rcases hsign with hh | ⟨rfl,hk⟩
  · have hb' := (le_div_iff₀ ux).mp hb
    have H := Real.rpow_lt_rpow ux.le (show 1+x < 1+y by linarith) hα
    have := mul_lt_mul_of_pos_left H (show 0 < h*α*(α+1) by positivity)
    linarith
  · simpa using hk

/-- The two linearized quartet rectangle equations have trivial kernel at
all admissible parameters, including p = 0 and stars. -/
theorem tangent_rigidity {α h k a A c C e : ℝ} (hα : 0 < α) (ha : 0 < a) (hA : a < A)
    (hc : 0 < c) (hC : c < C) (he : 0 ≤ e)
    (base : lengthTangent α h k (A+C) + lengthTangent α h k 0 =
      lengthTangent α h k A + lengthTangent α h k C)
    (top : lengthTangent α h k (e+A+C) + lengthTangent α h k (e+a+c) =
      lengthTangent α h k (e+A+c) + lengthTangent α h k (e+a+C)) : h = 0 ∧ k = 0 := by
  by_contra! hn
  have sign : (0 < h ∨ h = 0 ∧ 0 < k) ∨ (0 < -h ∨ -h = 0 ∧ 0 < -k) := by
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · exact Or.inr (Or.inl (by linarith))
    · rcases lt_or_gt_of_ne (hn rfl) with hk | hk
      · exact Or.inr (Or.inr ⟨by simp, by linarith⟩)
      · exact Or.inl (Or.inr ⟨rfl,hk⟩)
    · exact Or.inl (Or.inl hh)
  rcases sign with hpos | hneg
  · linarith [signed_tangent hα hpos ha hA hc hC he base]
  · have neg (x : ℝ) : lengthTangent α (-h) (-k) x = -lengthTangent α h k x := by
      unfold lengthTangent; ring
    have hb : lengthTangent α (-h) (-k) (A+C) + lengthTangent α (-h) (-k) 0 =
        lengthTangent α (-h) (-k) A + lengthTangent α (-h) (-k) C := by simp only [neg]; linarith
    have ht := signed_tangent hα hneg ha hA hc hC he hb
    simp only [neg] at ht; linarith

/-- Zero variation of the five independent spans forces all edge velocities to vanish. -/
theorem edge_tangent_rigidity {a b c d e : ℝ} (hl : a+b=0) (hr : c+d=0)
    (hx : e+a+c=0) (h₁ : e+(a+b)+c=0) (h₂ : e+a+(c+d)=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
end F81

namespace F81

private theorem velocity_from_row {p α x P H v : ℝ} (hp : p < 1) (ha : 0 < α) (hx : 0 ≤ x)
    (row : (1-(1+x)^(-α))*P - (1-p)*(1+x)^(-α)*Real.log (1+x)*H -
      (1-p)*α*(1+x)^(-α)/(1+x)*v = 0) :
    v = lengthTangent α (P/(α*(1-p))) (-H/α) x := by
  have hu : 0 < 1+x := by linarith
  have hw := (Real.rpow_pos_of_pos hu α).ne'
  have hp' := (sub_pos.mpr hp).ne'
  rw [Real.rpow_neg hu.le] at row
  unfold lengthTangent
  rw [Real.rpow_add_one hu.ne']
  field_simp [hw, hu.ne', hp', ha.ne'] at row
  have hrow : (((1+x)^α-1)*P-(1-p)*Real.log (1+x)*H)*(1+x) - (1-p)*α*v = 0 := by
    apply mul_left_cancel₀ hw
    linear_combination row
  field_simp [hp', ha.ne']
  linear_combination -α*hrow

/-- The explicit 7 by 7 sensitivity matrix of the observable map has trivial
kernel. Each row uses the corresponding linear variation of its span. -/
theorem jacobian_kernel {p α : ℝ} (hp : p < 1) (hα : 0 < α) (g : Geometry)
    (P H a b c d e : ℝ)
    (rows : ∀ i : Reading, let x := span g i
      let v := match i with
        | .empty => 0 | .left => a+b | .right => c+d | .both => (a+b)+(c+d)
        | .cross => e+a+c | .leftTriple => e+(a+b)+c | .rightTriple => e+a+(c+d)
        | .allFour => e+(a+b)+(c+d)
      (1-(1+x)^(-α))*P - (1-p)*(1+x)^(-α)*Real.log (1+x)*H -
        (1-p)*α*(1+x)^(-α)/(1+x)*v = 0) :
    P=0 ∧ H=0 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  let h := P/(α*(1-p)); let k := -H/α
  have eqn (i : Reading) := velocity_from_row hp hα (span_nn g i) (rows i)
  have z := eqn .empty; have left := eqn .left; have right := eqn .right
  have both := eqn .both; have cross := eqn .cross; have tr₁ := eqn .leftTriple
  have tr₂ := eqn .rightTriple; have four := eqn .allFour
  simp only [span] at z left right both cross tr₁ tr₂ four
  obtain ⟨h0,k0⟩ := tangent_rigidity (h := h) (k := k) hα g.a_pos
    (show g.a < g.a+g.b by linarith [g.b_pos]) g.c_pos
    (show g.c < g.c+g.d by linarith [g.d_pos]) g.e_nonneg
    (by dsimp [h,k]; linarith) (by dsimp [h,k]; linarith)
  have hp' := (sub_pos.mpr hp).ne'
  dsimp [h] at h0; dsimp [k] at k0
  field_simp [hα.ne', hp'] at h0 k0
  have HP : P = 0 := by linarith
  have HH : H = 0 := by linarith
  simp [lengthTangent, HP, HH] at left right cross tr₁ tr₂
  exact ⟨HP,HH,edge_tangent_rigidity left right cross tr₁ tr₂⟩
end F81

namespace F81

/-- Additivity cannot hold when one positive side increases strictly and the other weakly
when the derivative has the one-turn property. -/
private theorem expanding_rectangles {f d : ℝ → ℝ} (hd : DerivOnRay f d) (hv : Valley d)
    {x X y Y : ℝ} (hx : 0 < x) (hX : x < X) (hy : 0 < y) (hY : y ≤ Y)
    (base : f (x+y) + f 0 = f x + f y) :
    f (X+Y) + f 0 > f X + f Y := by
  have eq : inc f y 0 ≤ inc f y x := by simp [inc]; linarith
  have step := inc_valley hd hv hy 0 x X le_rfl hx hX eq
  have eq' : inc f X 0 < inc f X y := by
    simp only [inc, zero_add] at step eq ⊢
    rw [add_comm y X]
    linarith
  rcases hY.eq_or_lt with rfl | hY
  · simp only [inc, zero_add] at eq'
    rw [add_comm X y]
    linarith
  · have last := inc_valley hd hv (hx.trans hX) 0 y Y le_rfl hy hY eq'.le
    simp only [inc, zero_add] at last eq'
    rw [add_comm X Y]
    linarith

/-- Three Laplace readings at the two sides of a rectangle and their sum. -/
noncomputable def spectralTriple (r : Rates) (x y : ℝ) : ℝ × ℝ × ℝ :=
  (survival r.p r.shape x, survival r.p r.shape y, survival r.p r.shape (x+y))

private theorem spectral_ordered (r s : Rates) {x y X Y u v U V : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x < X) (hY : y ≤ Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hU : 0 ≤ U) (hV : 0 ≤ V) (hp : s.p ≤ r.p)
    (h : spectralTriple r x y = spectralTriple s u v)
    (H : spectralTriple r X Y = spectralTriple s U V) :
    r.p = s.p ∧ r.shape = s.shape := by
  let D := (r.p-s.p)/(1-r.p)
  let B := 1/s.shape
  let K := ((1-s.p)/(1-r.p))^(-B)
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr r.mass_lt_one).le
  have obs {a b : ℝ} (hb : 0 ≤ b) (he : survival r.p r.shape a = survival s.p s.shape b) :
      warp r.shape B D a = K*(1+b) := warp_match r s hb he
  have zero := obs (b := 0) (a := 0) le_rfl (by simp [survival])
  have rect {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hh : spectralTriple r a b = spectralTriple s c d) :
      warp r.shape B D (a+b) + warp r.shape B D 0 =
        warp r.shape B D a + warp r.shape B D b := by
    have h₁ := obs hc (congrArg Prod.fst hh)
    have h₂ := obs hd (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hh)
    have h₃ := obs (add_nonneg hc hd) (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hh)
    simp_all only [add_zero, mul_one]
    linarith
  have main : D = 0 ∧ r.shape*B = 1 := by
    by_contra hn
    have valley := valley_of_up (neg_speed_deriv (a := r.shape) (b := B) hD)
      (bend_up r.shape_pos (one_div_pos.mpr s.shape_pos) hD hn)
    have deriv : DerivOnRay (fun t => -warp r.shape B D t) (fun t => -speed r.shape B D t) :=
      fun t ht => (warp_deriv hD t ht).neg
    have small := rect hu hv h
    have big := rect hU hV H
    have impossible := expanding_rectangles deriv valley hx hX hy hY (by linarith)
    linarith
  rcases main with ⟨hd,hb⟩
  dsimp [D] at hd
  dsimp [B] at hb
  have hmass := (div_eq_zero_iff.mp hd).resolve_right (sub_pos.mpr r.mass_lt_one).ne'
  exact ⟨sub_eq_zero.mp hmass, by field_simp [s.shape_pos.ne'] at hb; linarith⟩

/-- Two spectral modes with strictly ordered positive widths identify the invariant
fraction and gamma shape, even when their widths in the competing model are unknown. -/
theorem spectral_rates (r s : Rates) {x y X Y u v U V : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x < X) (hY : y ≤ Y)
    (hu : 0 < u) (hv : 0 < v) (hU : u < U) (hV : v ≤ V)
    (h : spectralTriple r x y = spectralTriple s u v)
    (H : spectralTriple r X Y = spectralTriple s U V) :
    r.p = s.p ∧ r.shape = s.shape := by
  rcases le_total s.p r.p with hp | hp
  · exact spectral_ordered r s hx hy hX hY hu.le hv.le (hu.trans hU).le (hv.le.trans hV) hp h H
  · have back := spectral_ordered s r hu hv hU hV hx.le hy.le (hx.trans hX).le
      (hy.le.trans hY) hp h.symm H.symm
    exact ⟨back.1.symm,back.2.symm⟩

end F81
