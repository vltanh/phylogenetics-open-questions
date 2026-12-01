module
public import YuleRates.Defs
public noncomputable section
namespace YuleRates
open Filter Set

theorem change_variables (r s d : ℝ) :
    singletonFlow r s d - singletonFlow r d s = biasFlow r (s-d) (1-s-d) ∧
    -(singletonFlow r s d + singletonFlow r d s) = tieFlow (s-d) (1-s-d) := by
  constructor <;> simp [singletonFlow, biasFlow, tieFlow] <;> ring

theorem subcritical_constants (r : ℝ) (hr : 0 < r) (hc : r < 1/6) :
    0 < base r ∧ (base r)^2=(1-2*r)*(1-6*r) ∧ base r < 1-2*r ∧
    2*base r < damping r := by
  have h1 : 0 < 1-2*r := by linarith
  have h2 : 0 < 1-6*r := by linarith
  have hb : 0 < base r := Real.sqrt_pos.2 (mul_pos h1 h2)
  have he : (base r)^2=(1-2*r)*(1-6*r) := Real.sq_sqrt (mul_nonneg h1.le h2.le)
  have disc : (2-6*r)^2 - 4*(base r)^2 = 4*r*(2-3*r) := by rw [he]; ring
  have dp : 0 < 4*r*(2-3*r) := by have : 0 < 2-3*r := by linarith; positivity
  refine ⟨hb, he, ?_, ?_⟩
  · by_contra! hn
    have opp := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hb.le h1.le)
    nlinarith [mul_pos h1 hr]
  · unfold damping
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 2*base r-(2-6*r) by linarith)
      (show 0 ≤ 2*base r+(2-6*r) by linarith)]

theorem shifted_field (r b y z : ℝ) (hb : b^2=(1-2*r)*(1-6*r)) :
    biasFlow r (b+y) (2*r-z) = -z*(b+y) ∧
    -tieFlow (b+y) (2*r-z) = b*y-damping r*z+y^2/2-3*z^2/2 := by
  constructor <;> simp only [biasFlow, tieFlow, damping] <;> nlinarith

theorem inward_faces (a b z y : ℝ) (ab : 2*b<a) (hb : 0<b)
    (hz : 0<z) (hy : 0<y) :
    0 < b*y+y^2/2 ∧
    -z*(b+z)-(b*z-a*z+z^2/2-3*z^2/2) = (a-2*b)*z ∧ 0 < (a-2*b)*z := by
  exact ⟨by positivity, by ring, mul_pos (by linarith) hz⟩

theorem tie_acceleration (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun s => tieFlow (x s) (e s))
      ((3*e u-2)*tieFlow (x u) (e u) + (x u)^2*(2*r-e u)) u := by
  have hx := h.dx u hu
  have he := h.de u hu
  have H := (((((hasDerivAt_const u (1:ℝ)).sub (he.const_mul 4)).add
    ((he.pow 2).const_mul 3)).sub (hx.pow 2)).div_const 2)
  convert H using 1 <;> simp [tieFlow, biasFlow] <;> ring

theorem invariant_region (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    0 < x u ∧ e u < 1/3 ∧ e u < 2*r ∧
    (r < 1/6 → 0 < 2*r-e u ∧ 2*r-e u < x u-base r) := by
  -- The initial bias has the strictly positive integrating-factor solution.
  -- At the first possible contact with 1/3 the tie derivative is negative.
  -- Below threshold, shifted_field and inward_faces preclude first contact
  -- with either open face; ODE uniqueness excludes the equilibrium vertex.
  sorry

theorem positive_tie_derivative (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (u : ℝ) (hu : 0 < u) : 0 < tieFlow (x u) (e u) := by
  -- Integrate tie_acceleration with initial value 0. The forcing is positive
  -- everywhere on [0,u] by invariant_region.
  sorry

theorem accuracy_monotone (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    StrictAntiOn (fun u => accuracy (x u)) (Ici 0) ∧ StrictMonoOn e (Ici 0) := by
  have hp (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun s => accuracy (x s)) (biasFlow r (x u) (e u)/2) u := by
    simpa [accuracy] using (((hasDerivAt_const u (1:ℝ)).add (h.dx u hu)).div_const 2)
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun u hu => (hp u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hp u hu.le).deriv]
      have bounds := invariant_region r hr x e h u hu.le
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [bounds.2.2.1]) bounds.1)
        (by norm_num)
  · apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun u hu => (h.de u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      simpa [(h.de u hu.le).deriv] using positive_tie_derivative r hr x e h u hu

theorem uniform_subcritical (r : ℝ) (hr : 0<r) (hc : r<1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) (u : ℝ) (hu : 0 ≤ u) :
    1-3*r < accuracy (base r) ∧ accuracy (base r) < accuracy (x u) := by
  have bs := subcritical_constants r hr hc
  have s := (invariant_region r hr x e h u hu).2.2.2 hc
  have hpos : 0 < 1-6*r := by linarith
  have lower : 1-6*r < base r := by
    by_contra! hn
    have opp := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hpos.le bs.1.le)
    nlinarith [bs.2.1, mul_pos hr hpos]
  unfold accuracy
  constructor <;> linarith [s.1, s.2]

theorem zero_stationary : Trajectory 0 (fun _ => 1) (fun _ => 0) := by
  constructor
  · rfl
  · rfl
  · intro u hu; norm_num
  · intro u hu; simpa [biasFlow] using hasDerivAt_const u (1:ℝ)
  · intro u hu; simpa [tieFlow] using hasDerivAt_const u (0:ℝ)

theorem perron_ratio (a b y z : ℝ) (hy : y ≠ 0) :
    ((b*y-a*z+y^2/2-3*z^2/2)*y - z*(-z*(b+y)))/y^2 =
      b-a*(z/y)+b*(z/y)^2+y/2*(1-(z/y)^2) := by
  field_simp
  ring

theorem subcritical_rate (r : ℝ) (hr : 0<r) (hc : r<1/6) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    ∃ C : ℝ, 0 < C ∧ converges (fun u => (x u-base r)*Real.exp (slow r*u)) C ∧
      converges (fun u => (2*r-e u)*Real.exp (slow r*u)) (slow r / base r*C) := by
  -- q=z/y has a uniformly positive damping coefficient around the smaller
  -- quadratic root. Its deviation is integrable, hence so is (log y + σu)'.
  sorry

theorem critical_algebra (x v : ℝ) (hx : x ≠ 0) :
    let R := 1/x^2
    let w := v*R
    let dx := -v*x
    let dv := -v-3*v^2/2+x^2/2
    let dR := -2*dx/x^3
    let dw := dv*R+v*dR
    dR=2*w ∧ dw=1/2-(1-v/2)*w ∧ dR+2*dw=1+dR^2/(4*R) := by
  dsimp only
  constructor
  · field_simp; ring
  · constructor <;> field_simp <;> ring

theorem critical_rate (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    (∃ C : ℝ, converges (fun u => 1/(x u)^2-u-Real.log u/4) C) ∧
    converges (fun u => Real.sqrt u*(accuracy (x u)-1/2)) (1/2) ∧
    converges (fun u => u*(1/3-e u)) (1/2) := by
  -- Damping gives w→1/2, then R/u→1. The second use of the same bound gives
  -- w-1/2=O(1/u). The derivative of R+2w-u-log(u)/4 is integrable.
  sorry

theorem above_field (r x v : ℝ) :
    biasFlow r x (1/3-v) = -(delta r+v)*x ∧
    -tieFlow x (1/3-v) = -v-3*v^2/2+x^2/2 := by
  constructor <;> simp [biasFlow, delta, tieFlow] <;> ring

theorem above_rate (r : ℝ) (hr : 1/6<r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ A : ℝ, 0<A ∧ converges (fun u => Real.exp (delta r*u)*x u) A ∧
    (2*delta r < 1 → converges (fun u => Real.exp (2*delta r*u)*(1/3-e u))
      (A^2/(2*(1-2*delta r)))) ∧
    (2*delta r = 1 → converges (fun u => Real.exp u*(1/3-e u)/u) (A^2/2)) ∧
    (1 < 2*delta r → ∃ B : ℝ, 0<B ∧ converges (fun u => Real.exp u*(1/3-e u)) B) := by
  -- First integrate v to obtain A. Integrating v'+(1+3v/2)v=x²/2 then
  -- separates the growing, resonant and summable forcing integrals.
  sorry

end YuleRates
