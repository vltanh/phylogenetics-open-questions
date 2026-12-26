module
public import ShortTBR.Limits
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

theorem first_premium (h : ℝ) (hp : 0 < h) (u a b c x y z : ℝ) :
    premium (advance h (a,a*x) (atEnd (b,b*y) (c,c*z))) u =
    a*b*c*bracket h u x z y/2 := by
  simp only [premium,Trace.final,advance,atEnd,tag,crossTag,scalar,send,attach,bracket]
  field_simp
  ring

theorem msg_bias (t : Fringe) (s : 0 < present t) :
    msg t = (present t,present t*bias t) := by rw [bias_eq t s];rfl

variable {y p : ℝ}

theorem one_step (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    {a b c : Fringe} (ha : within p p a) (hb : within p p b) (hc : within p p c)
    {d : ℝ} (ld : low y < d) (ud : d ≤ corr y) :
    0 < premium (advance (corr y) (msg a) (atEnd (msg b) (msg c))) d := by
  obtain ⟨hs,_,hl,ht,hh⟩ := limits hy
  obtain ⟨sa,la,ua⟩ := inner hy he ha
  obtain ⟨sb,lb,ub⟩ := inner hy he hb
  obtain ⟨sc,lc,uc⟩ := inner hy he hc
  let l := min (min (bias a) (bias b)) (min (bias c) d)
  have hlow : low y < l := lt_min (lt_min la lb) (lt_min lc ld)
  have ha' : l ≤ bias a := (min_le_left _ _).trans (min_le_left _ _)
  have hb' : l ≤ bias b := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : l ≤ bias c := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : l ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hh' := ha'.trans_lt (ua.trans_lt hh)
  have h₀ := hl.trans hlow
  have h₁ := hl.trans ht
  have h₂ : 0 < 2*l-l^2-(corr y)^2 := by
    unfold Safe at ok
    nlinarith [mul_pos (sub_pos.mpr hlow) (show 0 < 2-l-low y by linarith)]
  have m : 0 < minimum l (corr y) :=
    lt_min (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) (by positivity)) (mul_pos h₁ h₂)
  have z := m.trans_le (bracket_min h₀ hh le_rfl ⟨hd',ud⟩ ⟨ha',ua⟩ ⟨hc',uc⟩ ⟨hb',ub⟩)
  rw [msg_bias a (hs.trans sa),msg_bias b (hs.trans sb),msg_bias c (hs.trans sc),
    first_premium _ h₁]
  exact div_pos (mul_pos (mul_pos (mul_pos (hs.trans sa) (hs.trans sb)) (hs.trans sc)) z)
    (by norm_num)

theorem long_word (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    {r : Route} (v : r.valid p p) (m : r.moved) (k : 6 ≤ r.dist)
    {b : ℝ} (l : low y ≤ b) (u : b ≤ corr y) : 0 < premium (traceOf r) b := by
  obtain ⟨_,_,x,d,h⟩ := limits hy
  have g := x.trans d
  obtain ⟨a,_,s⟩ := moved_bounds hy he test v m
  obtain ⟨e,ee,eb⟩ := endpoint (premium (traceOf r)) l u (by unfold premium scalar;ring)
  have ep : 0 < e := by rcases ee with rfl|rfl <;> assumption
  have mm : r.branching := by cases r <;> simp_all [Route.branching,Route.moved]
  obtain ⟨t,ht,tt⟩ := old_covered hy he v mm (fun t => -scalar t e)
    (by intro w i j;simp [scalar,mix,mixR];ring)
  have ub := s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.le h.le k)
    (show 0 ≤ 3-2*corr y by linarith))
  have far := test.far t e ht ee
  apply lt_of_lt_of_le _ eb
  unfold premium scalar
  unfold scalar at tt far
  linarith only [a,mul_le_mul_of_nonneg_left ub ep.le,tt,far]

theorem single_move (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y) (test : Tests y)
    {r : Route} (v : r.valid p p) (m : r.moved) {b : ℝ}
    (l : low y < b) (u : b ≤ corr y) : 0 < premium (traceOf r) b := by
  by_cases h : 6 ≤ r.dist
  · exact long_word hy he test v m h l.le u
  by_cases d : 2 ≤ r.dist
  · exact short_word y p hy he test.small r v (by cases r <;> simp_all [Route.moved,Route.branching])
      d (by omega) b l.le u
  cases r with
  | tip | pair => exact False.elim m
  | step t q r =>
    obtain ⟨a,x,z,g,f⟩ := v
    cases r with
    | tip => exact False.elim g
    | pair =>
      rw [traceOf,traceOf,le_antisymm z x,he]
      exact one_step hy he ok a f.1 f.2 l u
    | step => simp [Route.dist] at d

end ShortTBR
