module

public import RateMoment.Discontinuity

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology


/-- `lem:open` At a nonconstant rate the observed transform pair at the collision is interior. -/
theorem strict_transform_pair {μ : Measure ℝ} (hμ : admissible 0 μ) (hn : constantRate μ = 0) :
    lawLaplace μ 4 ^ 2 < lawLaplace μ 8 ∧ lawLaplace μ 8 < lawLaplace μ 4 := by
  refine ⟨?_,law_laplace_strict hμ (by norm_num) (by norm_num) (by norm_num)⟩
  by_contra! h
  let := hμ.1
  have hi := integrable_transform hμ (by norm_num : (0 : ℝ) ≤ 8)
  have he (x : ℝ) : Real.exp (-8*x) = Real.exp (-4*x)^2 := by
    rw [show (-8:ℝ)*x = -4*x + -4*x by ring, Real.exp_add,sq]
  simp only [he] at hi
  simp only [lawLaplace,he] at h
  have hc := constant_of_second_moment (integrable_transform hμ (by norm_num : (0:ℝ) ≤ 4)) hi h
  have h8 : lawLaplace μ (2*4) = lawLaplace μ 4 ^ 2 := by
    rw [show (2:ℝ)*4 = 8 by norm_num]
    simp only [lawLaplace,he]
    calc
      _ = ∫ _ : ℝ, lawLaplace μ 4 ^ 2 ∂μ :=
        integral_congr_ae (hc.mono fun _ h => congrArg (fun t => t^2) h)
      _ = _ := by simp [lawLaplace]
  have hd := (point_mass_iff hμ (by norm_num : (0:ℝ) < 4)).mp h8
  simp [constantRate,hd] at hn

theorem contrast_atom {z : ℝ} (h : z ∈ Ioo (0 : ℝ) 1) :
    ∃ μ ∈ lawClass 0 true none, lawLaplace μ 4 = z ∧ lawLaplace μ 8 = z^2 := by
  let r := -Real.log z / 4
  have hp : 0 < r := div_pos (neg_pos.mpr (Real.log_neg h.1 h.2)) (by norm_num)
  have hd := dirac_lawClass 0 true hp
  have h4 : lawLaplace (Measure.dirac r) 4 = z := by
    rw [lawLaplace,integral_dirac,show -4*r = Real.log z by unfold r; ring,Real.exp_log h.1]
  refine ⟨_,hd,h4,?_⟩
  rw [← h4,show (8:ℝ) = 2*4 by norm_num]
  exact (point_mass_iff hd.1 (by norm_num : (0:ℝ) < 4)).mpr ⟨r,hp,rfl⟩

theorem wedge_mix {z w : ℝ} (hl : z^2 < w) (hu : w < z) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      (1-a)*x+a*y = z ∧ (1-a)*x^2+a*y^2 = w := by
  have hz := hl.trans hu
  have hz1 : z < 1 := by nlinarith [sq_nonneg (z-1)]
  let x := (z-w)/(2*(1-z))
  have hpos : 0 < 2*(1-z) := by linarith
  have hx : 0 < x := div_pos (sub_pos.mpr hu) hpos
  have hzx : x < z := (div_lt_iff₀ hpos).mpr (by nlinarith)
  have he : x*(2*(1-z)) = z-w := div_mul_cancel₀ _ hpos.ne'
  let y := (w-x*z)/(z-x)
  have hdiff := sub_pos.mpr hzx
  have hzy : z < y := (lt_div_iff₀ hdiff).mpr (by nlinarith)
  have hy : y < 1 := (div_lt_iff₀ hdiff).mpr (by nlinarith)
  have he' : y*(z-x) = w-x*z := div_mul_cancel₀ _ hdiff.ne'
  let a := (z-x)/(y-x)
  have hp := sub_pos.mpr (hzx.trans hzy)
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hdiff hp,(div_lt_one hp).mpr (by linarith)⟩
  have haa : a*(y-x) = z-x := div_mul_cancel₀ _ hp.ne'
  refine ⟨x,⟨hx,hzx.trans hz1⟩,y,⟨hx.trans (hzx.trans hzy),hy⟩,a,ha,?_,?_⟩
  · linarith
  · linear_combination (x+y)*haa + he'

/-- `lem:open` Every interior transform pair is attained by a finite positive law. -/
theorem realize_transform_pair {z w : ℝ} (hl : z^2 < w) (hu : w < z) :
    ∃ μ ∈ lawClass 0 true none, lawLaplace μ 4 = z ∧ lawLaplace μ 8 = w := by
  obtain ⟨x,hx,y,hy,a,ha,hz,hw⟩ := wedge_mix hl hu
  obtain ⟨μ,hm,hm4,hm8⟩ := contrast_atom hx
  obtain ⟨ν,hn,hn4,hn8⟩ := contrast_atom hy
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  refine ⟨_,lawMix_mem hm hn ha',?_,?_⟩
  · rw [lawLaplace_mix hm.1 hn.1 ha' (by norm_num : (0:ℝ) ≤ 4),hm4,hn4,hz]
  · rw [lawLaplace_mix hm.1 hn.1 ha' (by norm_num : (0:ℝ) ≤ 8),hm8,hn8,hw]

end RateMoment
