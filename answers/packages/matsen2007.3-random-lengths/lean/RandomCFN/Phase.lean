module
public import RandomCFN.Minimum
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

theorem root (x y z A : ℝ) (hz : 0 < z) (yz : z ≤ y)
    (ya : y ≤ A) (za : z < A) (ax : A ≤ x) (up : x < 1) :
    ∃ r, Phase x y z (A^2) r ∧ r ≤ x := by
  let f (t : ℝ) := t * (1+t^2-A^2)
  have lo : f A ≤ x := by simpa [f] using ax
  have hi : x ≤ f x := by
    unfold f
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x^2-A^2 by nlinarith)]
  obtain ⟨r,⟨l,u⟩,e⟩ := intermediate_value_Icc ax
    (show ContinuousOn f (Set.Icc A x) by unfold f; fun_prop) (show x ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  exact ⟨r,⟨hz,yz,ya.trans ax,⟨by linarith,by linarith⟩,by linarith,
      ⟨sq_nonneg _, by nlinarith⟩, e.symm⟩,u⟩

theorem attain (x y z D r : ℝ) (s : Phase x y z D r) :
    ∃ a e, unit a ∧ unit e ∧ full x y z D a a a a e = minLoss x y z D r := by
  have hr := s.range.1
  have hs := Real.sq_sqrt hr.le
  have w : 0 < (y+z)/2 := by linarith [s.order,s.yz]
  refine ⟨Real.sqrt r, ((y+z)/2)/r,
    ⟨Real.sqrt_nonneg r,by nlinarith [s.range.2]⟩,
    ⟨by positivity, (div_le_iff₀ hr).2 (by linarith [s.gap])⟩,?_⟩
  have a : Real.sqrt r * Real.sqrt r = r := by nlinarith
  have e : r * ((y+z)/2/r) = (y+z)/2 := by field_simp
  unfold full minLoss symLoss pair
  rw [show Real.sqrt r * Real.sqrt r * Real.sqrt r * Real.sqrt r = r^2 by
    rw [mul_assoc _ _ (Real.sqrt r),a]; ring]
  rw [a,e]
  ring

theorem best (x y z D r a b c d e : ℝ) (s : Phase x y z D r)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r ≤ full x y z D a b c d e := by
  obtain ⟨v,w,hv,hw,_,low⟩ := projected x y z D a b c d e ha hb hc hd he
  by_contra! h
  exact (low.trans_lt h).ne (minimum x y z D r v w s hv hw (low.trans h.le)).2.2

theorem wrong (x y z D r a b c d e : ℝ) (s : Phase x y z D r) (h : y < x)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    minLoss x y z D r < full y x z D a b c d e := by
  obtain ⟨v,w,hv,hw,vw,low⟩ := projected y x z D a b c d e ha hb hc hd he
  by_contra! t
  have k := low.trans t
  have z1 := swap x y v w s.top vw
  obtain ⟨rfl,rfl,eq⟩ := minimum x y z D r v w s hv hw
    (by unfold relax at *; linarith [z1.1])
  have g := z1.2 h s.gap (by linarith [s.gap,s.yz])
  unfold relax at k eq
  linarith

end RandomCFN
