module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Tactic

@[expose] public section
namespace LandmarkPlacement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def height (z : E) : ℝ := Real.sqrt (1 + ‖z‖^2)

/-- Hyperbolic cosine of distance in the unit hyperboloid's spatial chart. -/
noncomputable def signal (a z : E) : ℝ := height a * height z - inner ℝ a z

omit [InnerProductSpace ℝ E] in
theorem height_sq (z : E) : height z ^ 2 = 1 + ‖z‖^2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem signal_zero (z : E) : signal 0 z = height z := by simp [signal,height]

/-- Hyperbolic chord identity, including the exact temporal correction. -/
theorem chord_identity (z q : E) :
    2 * (signal z q - 1) = ‖z-q‖^2 - (height z-height q)^2 := by
  rw [norm_sub_sq_real]
  unfold signal
  nlinarith [height_sq z,height_sq q]

theorem signal_error_le (z q : E) : 2 * (signal z q - 1) ≤ ‖z-q‖^2 := by
  rw [chord_identity]
  exact sub_le_self _ (sq_nonneg _)

/-- The spatial chart gives a nonlinear global bound for hyperbolic distances. -/
theorem distance_bound {z q : E} {r b : ℝ} (hr : 0 ≤ r)
    (metric : Real.cosh r = signal z q) (spatial : ‖z-q‖ ≤ b) :
    r ≤ 2 * Real.arsinh (b/2) := by
  have hb : 0 ≤ b := (norm_nonneg _).trans spatial
  have hn := signal_error_le z q
  have hs := Real.cosh_sq_sub_sinh_sq (Real.arsinh (b/2))
  rw [Real.sinh_arsinh] at hs
  have hcos : Real.cosh r ≤ Real.cosh (2 * Real.arsinh (b/2)) := by
    rw [metric,Real.cosh_two_mul,Real.sinh_arsinh]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (z-q)] : -b ≤ ‖z-q‖) spatial]
  have ht := Real.arsinh_nonneg_iff.mpr (by linarith : 0 ≤ b/2)
  simpa [abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ 2 * Real.arsinh (b/2))]
    using Real.cosh_le_cosh.mp hcos

variable {ι : Type*} [Fintype ι]

/-- A fixed panel of spatial coordinates after placing the first anchor at the origin. -/
noncomputable def rows (A : ι → E) (z : E) : ι → ℝ := fun i => inner ℝ (A i) z

noncomputable def reconstruct (A : ι → E) (R : (ι → ℝ) →L[ℝ] E)
    (c₀ : ℝ) (c : ι → ℝ) : E := R (fun i => c₀ * height (A i) - c i)

omit [Fintype ι] in
theorem reconstruct_exact (A : ι → E) (R : (ι → ℝ) →L[ℝ] E)
    (inv : ∀ z, R (rows A z) = z) (z : E) :
    reconstruct A R (signal 0 z) (fun i => signal (A i) z) = z := by
  unfold reconstruct
  rw [signal_zero]
  calc
    R (fun i => height z * height (A i) - signal (A i) z) = R (rows A z) := by
      congr 1; funext i; simp [signal,rows]; ring
    _ = z := inv z

omit [Fintype ι] in
theorem spatial_error (A : ι → E) (R : (ι → ℝ) →L[ℝ] E)
    (inv : ∀ z, R (rows A z) = z) (z : E) (c₀ : ℝ) (c : ι → ℝ) :
    reconstruct A R c₀ c - z =
      R (fun i => (c₀-height z)*height (A i) - (c i-signal (A i) z)) := by
  calc
    _ = R (fun i => c₀ * height (A i) - c i) - R (rows A z) := by
      rw [inv]; rfl
    _ = _ := by
      rw [← map_sub]
      congr 1
      funext i
      simp [Pi.sub_apply,rows,signal]
      ring

theorem certified_error (A : ι → E) (R : (ι → ℝ) →L[ℝ] E)
    (inv : ∀ z, R (rows A z) = z) (z : E) (c₀ : ℝ) (c : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (residual : ∀ i,
      |(c₀-height z)*height (A i) - (c i-signal (A i) z)| ≤ r) :
    ‖reconstruct A R c₀ c - z‖ ≤ ‖R‖ * r := by
  rw [spatial_error A R inv]
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hr).mpr (by simpa only [Real.norm_eq_abs] using residual)) (norm_nonneg _))

omit [Fintype ι] in
/-- Opposite offsets orthogonal to the panel give identical anchor readings. -/
theorem invisible_direction (A : ι → E) {v : E} (perp : ∀ i, inner ℝ (A i) v = 0) :
    signal (0:E) v = signal 0 (-v) ∧ ∀ i, signal (A i) v = signal (A i) (-v) := by
  have h : height (-v) = height v := by simp [height]
  simp [signal,h,inner_neg_right,perp]

/-- On a tree's anchor hull, distances to two hull points differ by ±δ at
suitable anchors. Including an unknown pendant or off-hull height therefore
gives an exact sup-norm isometry (all coordinates are indexed by anchors). -/
theorem tree_profile_isometry [Nonempty ι] (f g : ι → ℝ) (h k δ : ℝ)
    (upper : ∀ i, |f i - g i| ≤ δ)
    (positive : ∃ i, f i - g i = δ) (negative : ∃ i, f i - g i = -δ) :
    ‖(fun i => h + f i) - (fun i => k + g i)‖ = |h-k| + δ := by
  let diff : ι → ℝ := (fun i => h + f i) - (fun i => k + g i)
  have coord (i) : diff i = (h-k) + (f i-g i) := by dsimp [diff]; ring
  obtain ⟨p,hp⟩ := positive
  obtain ⟨m,hm⟩ := negative
  have hd : 0 ≤ δ := (abs_nonneg _).trans (upper p)
  change ‖diff‖ = _
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) hd)).mpr
    intro i
    rw [Real.norm_eq_abs,coord]
    exact (abs_add_le ..).trans (by linarith [upper i])
  · by_cases sign : 0 ≤ h-k
    · have bound := norm_le_pi_norm diff p
      rw [Real.norm_eq_abs,coord,hp,abs_of_nonneg (by linarith)] at bound
      simpa [abs_of_nonneg sign] using bound
    · have bound := norm_le_pi_norm diff m
      rw [Real.norm_eq_abs,coord,hm,abs_of_nonpos (by linarith)] at bound
      rw [abs_of_nonpos (by linarith : h-k ≤ 0)]
      linarith

end LandmarkPlacement
