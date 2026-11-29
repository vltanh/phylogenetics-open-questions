import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Algebra of the two-state hidden clock and its additional observable moments. -/
namespace RateCalibration.Switching

/-- The characteristic equation recovers the activity multiplier at either atom. -/
theorem active_multiplier (a k z r : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) (hz : z ≠ a)
    (root : z^2 - (k + k/a*r)*z + k*r = 0) :
    a/k * (z*(z-k)/(z-a)) = r := by
  field_simp [ha] at root
  field_simp [hk, sub_ne_zero.mpr hz]
  linarith only [root]

/-- Two different positive rate categories identify the off-to-on switch and
the total switch rate, with no use of the spectral weights. -/
theorem recover_switches (a k c₁ c₂ l₁ h₁ l₂ h₂ : ℝ) (ha : a ≠ 0) (hc : c₁ ≠ c₂)
    (t₁ : l₁+h₁=k+c₁) (t₂ : l₂+h₂=k+c₂)
    (p₁ : l₁*h₁=a*c₁) (p₂ : l₂*h₂=a*c₂) :
    (l₂*h₂-l₁*h₁)/((l₂+h₂)-(l₁+h₁))=a ∧ (l₁+h₁)-l₁*h₁/a=k := by
  rw [t₁, t₂, p₁, p₂]
  constructor
  · rw [div_eq_iff (by intro h; apply hc; linarith)]
    ring
  · field_simp

/-- For one active rate and mean-one normalization the determinant equals the
total switching rate. The trace then gives the active killing intensity. -/
theorem one_rate_inverse (a k c l h : ℝ) (hmean : a*c=k) (ht : l+h=k+c)
    (hp : l*h=a*c) (hc : c ≠ 0) : l*h=k ∧ l*h/(l+h-l*h)=a := by
  rw [hp, hmean, ht]
  constructor
  · rfl
  · rw [show k+c-k=c by ring, div_eq_iff hc]
    linarith

/-- A quartet residual with a positive exponential bridge coefficient has at
most one zero, independently of the static comparator. -/
theorem unique_bridge (A B k target x y : ℝ) (hB : 0 < B) (hk : 0 < k)
    (hx : A+B*Real.exp (-k*x)=target) (hy : A+B*Real.exp (-k*y)=target) : x=y := by
  have eq : B*Real.exp (-k*x)=B*Real.exp (-k*y) := by linarith
  have exp_eq := mul_left_cancel₀ (ne_of_gt hB) eq
  have arg_eq := Real.exp_injective exp_eq
  nlinarith

/-- The cubic coefficient discriminates two substitution modes. -/
theorem unequal_mode_cubic (m c g : ℝ) (hc : c ≠ 0) (hg : g ≠ 0) (hunit : g ≠ 1) :
    g^3*m + g^2*c ≠ g^3*(m+c) := by
  intro h
  have zero : g^2*c*(1-g)=0 := by linarith only [h]
  rcases mul_eq_zero.mp zero with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact (pow_ne_zero 2 hg) h
    · exact hc h
  · exact hunit (by linarith)
/-- The four-leaf contraction through a stationary two-state bridge. Here e
is exp(-kt), and the left/right quantities are conditional arm products. -/
theorem bridge_covariance (p e l₀ l₁ r₀ r₁ : ℝ) :
    (1-p)*l₀*((1-p+p*e)*r₀+p*(1-e)*r₁) +
      p*l₁*((1-p)*(1-e)*r₀+(p+(1-p)*e)*r₁) =
    ((1-p)*l₀+p*l₁)*((1-p)*r₀+p*r₁) + e*p*(1-p)*(l₀-l₁)*(r₀-r₁) := by ring

/-- The moments of two normalized decay curves determine the Poisson reset
intensity even when the underlying instantaneous rate distribution is unknown. -/
theorem recover_reset (v m k g first second : ℝ)
    (hv : v ≠ 0) (hg : g ≠ 0) (h1 : g ≠ 1)
    (hf : first=m+k*v) (hs : second=m+k/g*v) :
    g*(first-second)/((g-1)*v)=k := by
  rw [hf, hs, div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h1) hv)]
  field_simp
  ring

/-- Rank-one resolvent correction for the instantaneous rate law. -/
theorem undo_reset_resolvent (G B k : ℝ) (heq : G=B+k*B*G) (hn : 1+k*G ≠ 0) :
    G/(1+k*G)=B := by
  rw [div_eq_iff hn]
  linarith only [heq]

/-- A single gamma rate curve identifies the static shape through its second
moment and the reset intensity through the third. -/
theorem gamma_reset_moments (shape k m₂ m₃ : ℝ) (hs : 0 < shape)
    (h₂ : m₂=1+1/shape)
    (h₃ : m₃=(1+1/shape)*(1+2/shape)+k/shape) :
    1/(m₂-1)=shape ∧ (m₃-m₂*(2*m₂-1))/(m₂-1)=k := by
  rw [h₂,h₃]
  field_simp
  ring

/-- With a mixture of permanently static and switching sites, the third and
fourth moments give f*k and f*k². Their ratio separates intensity and fraction. -/
theorem mixed_reset_inverse (v skew raw₃ raw₄ obs₃ obs₄ f k : ℝ)
    (hv : v ≠ 0) (hf : f ≠ 0) (hk : k ≠ 0)
    (h₃ : obs₃=raw₃+f*k*v) (h₄ : obs₄=raw₄+2*f*k*skew+f*k^2*v) :
    let a := (obs₃-raw₃)/v
    let b := (obs₄-raw₄-2*a*skew)/v
    b/a=k ∧ a^2/b=f := by
  dsimp
  have A : (obs₃-raw₃)/v=f*k := by rw [div_eq_iff hv, h₃]; ring
  rw [A]
  have B : (obs₄-raw₄-2*(f*k)*skew)/v=f*k^2 := by rw [div_eq_iff hv, h₄]; ring
  rw [B]
  constructor <;> field_simp <;> ring

/-- The integral majorant obtained by subtracting two redraw renewal equations
forces equality on every compact time interval. -/
theorem renewal_majorant_unique (d : ℝ → ℝ) (hd : Continuous d) (T C : ℝ)
    (bound : ∀ t ∈ Set.Icc 0 T,
       |d t| ≤ C * ∫ x in (0 : ℝ)..t, |d x|) :
    ∀ t ∈ Set.Icc 0 T, d t=0 := by
  let prim := fun t : ℝ => ∫ x in (0 : ℝ)..t, |d x|
  have der (t : ℝ) : HasDerivAt prim |d t| t :=
    intervalIntegral.integral_hasDerivAt_right (hd.abs.intervalIntegrable _ _)
      hd.abs.aestronglyMeasurable.stronglyMeasurableAtFilter hd.abs.continuousAt
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ prim t :=
    intervalIntegral.integral_nonneg_of_forall ht (fun x => abs_nonneg (d x))
  have G := norm_le_gronwallBound_of_norm_deriv_right_le (f := prim) (f' := fun x => |d x|)
    (a := 0) (b := T) (δ := 0) (ε := 0) (K := C)
    (continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)).continuousOn
    (fun x _ => (der x).hasDerivWithinAt) (by simp [prim])
    (by
      intro x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg (pos x hx.1)] using
        bound x ⟨hx.1, hx.2.le⟩)
  intro t ht
  have upper := G t ht
  rw [gronwallBound_ε0_δ0] at upper
  have zero : prim t=0 := norm_le_zero_iff.mp upper
  have val := bound t ht
  change |d t| ≤ C * prim t at val
  simpa [zero] using val

section Tripod
variable {ι : Type*} [Fintype ι]

/-- The reversible killed path table symmetrizes the three-tip discrepancy.
U and V are survivor functions of the two outer arms. -/
theorem tripod_energy (J : ι → ι → ℝ) (U V : ι → ℝ) (sym : ∀ i j, J i j=J j i) :
    2 * (∑ i, ∑ j, J i j * (U i * V i - U i * V j)) =
    ∑ i, ∑ j, J i j * ((U i - U j)*(V i - V j)) := by
  let K := fun i j => J i j * (U i * V i - U i * V j)
  have swap : (∑ i, ∑ j, K i j) = ∑ i, ∑ j, K j i := Finset.sum_comm
  change 2 * (∑ i, ∑ j, K i j) = _
  rw [two_mul, show (∑ i, ∑ j, K i j) + (∑ i, ∑ j, K i j) = (∑ i, ∑ j, K i j) + (∑ i, ∑ j, K j i) from congrArg ((∑ i, ∑ j, K i j) + ·) swap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [K]
  rw [← sym i j]
  ring

/-- Strict separation requires one positive off-diagonal contribution in a
nonnegative reversible energy. -/
theorem tripod_strict (J : ι → ι → ℝ) (U V : ι → ℝ) (sym : ∀ i j, J i j=J j i)
    (pos : ∀ i j, 0 ≤ J i j * ((U i - U j)*(V i - V j)))
    (i j : ι) (strict : 0 < J i j * ((U i - U j)*(V i - V j))) :
    0 < ∑ a, ∑ b, J a b * (U a * V a - U a * V b) := by
  have term : 0 < ∑ a, ∑ b, J a b * ((U a-U b)*(V a-V b)) := by
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => pos a b)
    exact ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => pos i b) ⟨j, Finset.mem_univ _, strict⟩⟩
  linarith [tripod_energy J U V sym]
end Tripod

section FiniteReset
variable {ι : Type*} [Fintype ι]

/-- Averaging over the stationary speed distribution. -/
def average (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

/-- D + c(I-Π) on functions of the site's current rate class. -/
def killed (w r : ι → ℝ) (c : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  r i * f i + c*(f i - average w f)

/-- Inner products of H 1 and H² 1 give the second, third, and fourth
observable moments, simultaneously for any finite number of speed classes. -/
theorem reset_moment_forms (w r : ι → ℝ) (c : ℝ)
    (hw : ∑ i, w i=1) (hr : average w r=1) :
    let g := killed w r c (fun _ => 1)
    let h := killed w r c g
    let m := fun n : ℕ => average w (fun i => r i ^ n)
    average w (fun i => g i * g i) = m 2 ∧
    average w (fun i => g i * h i) = m 3+c*(m 2-1) ∧
    average w (fun i => h i * h i) =
      m 4+2*c*(m 3-m 2)+c^2*(m 2-1) := by
  have g : killed w r c (fun _ => 1) = r := by
    funext i
    simp [killed, average, hw]
  have h (i : ι) : killed w r c r i = r i^2+c*(r i-1) := by
    rw [killed, hr]; ring
  dsimp only
  rw [g]
  simp_rw [h]
  have H₁ (i : ι) : w i*(r i*(r i^2+c*(r i-1))) =
      w i*r i^3+c*(w i*r i^2)-c*(w i*r i) := by ring
  have H₂ (i : ι) : w i*((r i^2+c*(r i-1))*(r i^2+c*(r i-1))) =
      w i*r i^4+2*c*(w i*r i^3)-2*c*(w i*r i^2)+c^2*(w i*r i^2)-
        2*c^2*(w i*r i)+c^2*w i := by ring
  unfold average at hr ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [← sq]
  · simp_rw [H₁]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr]
    ring
  · simp_rw [H₂]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hr, hw]
    ring
end FiniteReset
end RateCalibration.Switching
