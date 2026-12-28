module
public import RandomCFN.Phase
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

theorem third (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : z < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full z x y D a b c d e := by
  obtain ⟨v,w,hv,hw,vw,low⟩ := projected z x y D a b c d e ha hb hc hd he
  by_contra! t
  have k := low.trans t
  have z1 := swap x z v w h.le vw
  obtain ⟨rfl,rfl,eq⟩ := minimum x y z D r v w s hv hw
    (by unfold relax at *; linarith [z1.1])
  have g := z1.2 h s.gap (by linarith [s.gap,s.yz,s.order])
  unfold relax at k eq
  linarith

theorem threshold (m z u : ℝ) (hm : 0 < m) :
    m * (m*z) < u * (m^2 + (m*z)^2)/2 ↔ 2*z / (1+z^2) < u := by
  rw [div_lt_iff₀ (by positivity : 0 < 1+z^2)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^2 by positivity)
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h (by positivity : 0 < m^2)]

theorem frequency (a : ℝ) :
    (∫ z in a..1, radial z) = 1-a-Real.log (2/(1+a^2)) := by
  have f (z : ℝ) : 0 < 1+z^2 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t - Real.log (1+t^2))]
  · rw [Real.log_div (by norm_num) (f a).ne']
    norm_num
    ring
  · intro z _
    have h := ((hasDerivAt_id' z).pow 2).const_add 1
    simpa [radial,Pi.sub_def] using (hasDerivAt_id' z).sub (h.log (f z).ne')
  · have h : Continuous radial := continuous_const.sub
      ((continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) (fun t => (f t).ne'))
    exact h.intervalIntegrable _ _

theorem zero : (∫ z in (0:ℝ)..1, radial z) = 1-Real.log 2 := by
  simpa using frequency 0

theorem eliminate (p q : Fin 3 → ℝ) (w : ℝ)
    (hp : evalQ p w = 0) (hq : evalQ q w = 0) : eliminant p q = 0 := by
  unfold evalQ at *
  have ep : p 0 = -(p 1*w + p 2*w^2) := by linarith
  have eq : q 0 = -(q 1*w + q 2*w^2) := by linarith
  unfold eliminant
  rw [ep,eq]
  ring

theorem nonzero : eliminant ![1,2,1] ![-1,-3,0] = 4 := by
  norm_num [eliminant]

end RandomCFN
