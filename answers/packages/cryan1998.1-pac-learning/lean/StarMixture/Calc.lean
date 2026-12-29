module
public import StarMixture.Defs
@[expose] public noncomputable section
namespace StarMixture
open Set

theorem phi_deriv (t : ℝ) (h : 0 < t) : HasDerivAt phi (slope t) t := by
  have a := hasDerivAt_id' t
  have g := (a.const_mul 2).mul (Real.hasDerivAt_log h.ne')
  have k := hasDerivAt_const t (27 : ℝ)
  have b := k.div (a.add_const 2) (by dsimp; positivity)
  convert (((g.sub (a.const_mul 5)).add_const 14).sub b) using 1
  · rfl
  unfold slope
  simp
  field_simp
  ring

theorem slope_deriv (t : ℝ) (h : 0 < t) :
    HasDerivAt slope (2*(t-1)^2*(t+8)/(t*(t+2)^3)) t := by
  have a := hasDerivAt_id' t
  have g := ((Real.hasDerivAt_log h.ne').const_mul 2).sub_const 3
  have b := (hasDerivAt_const t (27 : ℝ)).div ((a.add_const 2).pow 2)
    (by dsimp; positivity)
  convert (g.add b) using 1
  · rfl
  simp
  field_simp
  ring

theorem slope_mono : MonotoneOn slope (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (slope_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (slope_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  positivity

theorem phi_nonneg (t : ℝ) (h : 0 < t) : 0 ≤ phi t := by
  have a : slope 1 = 0 := by norm_num [slope]
  have b : phi 1 = 0 := by norm_num [phi]
  rw [← b]
  rcases le_total 1 t with e|e
  · have m : MonotoneOn phi (Ici 1) := by
      have v (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) : 0 < x := lt_of_lt_of_le zero_lt_one hx
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun x hx => (phi_deriv x (v x hx)).continuousAt.continuousWithinAt)
        (fun x hx => (phi_deriv x (v x (interior_subset hx))).hasDerivWithinAt) ?_
      intro x hx
      rw [← a]
      exact slope_mono zero_lt_one (v x (interior_subset hx)) (interior_subset hx)
    exact m (le_refl _) e e
  have m : AntitoneOn phi (Icc t 1) := by
    have v (x : ℝ) (hx : x ∈ Icc t 1) : 0 < x := lt_of_lt_of_le h hx.1
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (phi_deriv x (v x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (phi_deriv x (v x (interior_subset hx))).hasDerivWithinAt) ?_
    intro x hx
    rw [← a]
    exact slope_mono (v x (interior_subset hx)) zero_lt_one (interior_subset hx).2
  exact m ⟨le_rfl,e⟩ ⟨e,le_rfl⟩ e

end StarMixture
