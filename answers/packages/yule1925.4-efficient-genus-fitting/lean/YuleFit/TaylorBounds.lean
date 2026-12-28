module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit

/-- The bounded third derivative gives the manuscript's uniform cubic Taylor remainder.
The proof iterates the mean-value bound on the same compact interval. -/
lemma taylor_two_remainder (f f₁ f₂ f₃ : ℝ → ℝ)
    (d₀ : ∀ z ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f₁ z) z)
    (d₁ : ∀ z ∈ Set.Icc (0:ℝ) 1, HasDerivAt f₁ (f₂ z) z)
    (d₂ : ∀ z ∈ Set.Icc (0:ℝ) 1, HasDerivAt f₂ (f₃ z) z)
    (c₃ : ContinuousOn f₃ (Set.Icc (0:ℝ) 1)) :
    ∃ C : ℝ, 0≤C ∧ ∀ z ∈ Set.Icc (0:ℝ) 1,
      ‖f z-(f 0+f₁ 0*z+f₂ 0*z^2/2)‖ ≤ C*z^3 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c₃
  have hC0 : 0≤C := (norm_nonneg (f₃ 0)).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  have second (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : ‖f₂ z-f₂ 0‖≤C*z := by
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (d₂ u hu).hasDerivWithinAt)
      (fun u hu => hC u ⟨hu.1,hu.2.le⟩) z hz
  let G := fun z => f₁ z-f₁ 0-f₂ 0*z
  have gderiv (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt G (f₂ z-f₂ 0) z := by
    simpa only [G,Pi.sub_def,Pi.mul_def,id_eq,mul_one,sub_zero] using
      ((d₁ z hz).sub_const (f₁ 0)).sub ((hasDerivAt_id z).const_mul (f₂ 0))
  have first (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : ‖G z‖≤C*z^2 := by
    have M := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u (hu : u ∈ Set.Icc (0:ℝ) z) =>
        (gderiv u ⟨hu.1,hu.2.trans hz.2⟩).hasDerivWithinAt)
      (C := C*z)
      (fun u (hu : u ∈ Set.Ico (0:ℝ) z) =>
        (second u ⟨hu.1,hu.2.le.trans hz.2⟩).trans (mul_le_mul_of_nonneg_left hu.2.le hC0))
      z ⟨hz.1,le_rfl⟩
    simpa only [G,sub_self,mul_zero,sub_zero,norm_zero,mul_assoc,← pow_two] using M
  let F := fun z => f z-f 0-f₁ 0*z-f₂ 0*z^2/2
  have fderiv (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (G z) z := by
    have deriv := (((d₀ z hz).sub_const (f 0)).sub ((hasDerivAt_id z).const_mul (f₁ 0))).sub
      ((((hasDerivAt_id z).pow 2).const_mul (f₂ 0)).div_const 2)
    convert deriv using 1
    · simp only [F,Pi.sub_def,Pi.mul_def,Pi.pow_def,Pi.div_def,id_eq]
    · dsimp [G]
      ring
  refine ⟨C,hC0,fun z hz => ?_⟩
  have M := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (hu : u ∈ Set.Icc (0:ℝ) z) =>
      (fderiv u ⟨hu.1,hu.2.trans hz.2⟩).hasDerivWithinAt)
    (C := C*z^2)
    (fun u (hu : u ∈ Set.Ico (0:ℝ) z) =>
      (first u ⟨hu.1,hu.2.le.trans hz.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2.le 2) hC0))
    z ⟨hz.1,le_rfl⟩
  have eq : f z-(f 0+f₁ 0*z+f₂ 0*z^2/2)=F z := by dsimp [F]; ring
  rw [eq]
  simpa only [F,sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,
    sub_zero,mul_assoc,← pow_succ] using M


lemma cubic_taylor_of_contDiffAt (f : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 3 f z) :
    ∃ C : ℝ, 0≤C ∧ ∀ z ∈ Set.Icc (0:ℝ) 1,
      ‖f z-(f 0+deriv f 0*z+deriv (deriv f) 0*z^2/2)‖≤C*z^3 := by
  apply taylor_two_remainder f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f)))
  · intro z hz
    exact ((hf z hz).differentiableAt (by norm_num)).hasDerivAt
  · intro z hz
    have h : ContDiffAt ℝ 2 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  · intro z hz
    have h : ContDiffAt ℝ 2 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    have h' : ContDiffAt ℝ 1 (deriv (deriv f)) z := h.derivWithin (by norm_num)
    exact (h'.differentiableAt (by norm_num)).hasDerivAt
  · apply continuousOn_of_forall_continuousAt
    intro z hz
    have h : ContDiffAt ℝ 2 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    have h' : ContDiffAt ℝ 1 (deriv (deriv f)) z := h.derivWithin (by norm_num)
    have h'' : ContDiffAt ℝ 0 (deriv (deriv (deriv f))) z := h'.derivWithin (by norm_num)
    exact h''.continuousAt

end YuleFit
