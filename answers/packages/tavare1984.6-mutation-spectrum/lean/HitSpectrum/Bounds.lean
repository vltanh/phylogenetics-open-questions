module
public import HitSpectrum.Events
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

theorem fromZero (f g : ℝ → ℝ) (atZero : f 0 = 0)
    (der : ∀ x, 0 ≤ x → HasDerivAt f (g x) x)
    (slope : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (der y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (der y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(der y (interior_subset hy)).deriv]
    exact slope y (interior_subset hy)
  exact atZero.ge.trans (m Set.self_mem_Ici hx hx)

theorem psiDeriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt psi (x/(1+x)) x := by
  have z : 0 < 1+x := by positivity
  have a := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log z.ne')
  convert a using 1
  · rfl
  field_simp
  ring

theorem upper (x : ℝ) (hx : 0 ≤ x) : psi x ≤ x^2/2 := by
  apply sub_nonneg.mp
  refine fromZero (fun t => t^2/2 - psi t) (fun t => t^2/(1+t)) (by simp [psi]) ?_
    (fun t ht => by positivity) x hx
  intro t ht
  have z : 0 < 1+t := by positivity
  convert (((hasDerivAt_id' t).pow 2).div_const 2).sub (psiDeriv t ht) using 1
  field_simp
  ring

theorem remainder (x : ℝ) (hx : 0 ≤ x) : x^2/2 - psi x ≤ x^3/3 := by
  apply sub_nonneg.mp
  refine fromZero (fun t => t^3/3 - (t^2/2 - psi t)) (fun t => t^3/(1+t))
    (by simp [psi]) ?_ (fun t ht => by positivity) x hx
  intro t ht
  have z : 0 < 1+t := by positivity
  convert (((hasDerivAt_id' t).pow 3).div_const 3).sub
    ((((hasDerivAt_id' t).pow 2).div_const 2).sub (psiDeriv t ht)) using 1
  field_simp
  ring

theorem lower (x : ℝ) (hx : 0 ≤ x) : x^2/(2*(1+x)) ≤ psi x := by
  apply sub_nonneg.mp
  refine fromZero (fun t => psi t - t^2/(2*(1+t))) (fun t => t^2/(2*(1+t)^2))
    (by simp [psi]) ?_ (fun t ht => by positivity) x hx
  intro t ht
  have z : 0 < 1+t := by positivity
  convert (psiDeriv t ht).sub (((hasDerivAt_id' t).pow 2).div
    (((hasDerivAt_id' t).const_add 1).const_mul 2) (by dsimp; positivity)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

end HitSpectrum
