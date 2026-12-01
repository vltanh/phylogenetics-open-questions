module
public import IsingPair.Defs
import Mathlib.Tactic
public section
namespace IsingPair

private theorem chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {a x b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hab : a<b) (hx : a≤x) (hy : x≤b) :
    f x ≤ ((b-x)/(b-a))*f a + ((x-a)/(b-a))*f b := by
  have hn : b-a ≠ 0 := by linarith
  have add : (b-x)/(b-a)+(x-a)/(b-a)=1 := by field_simp; ring
  have val : (b-x)/(b-a)*a+(x-a)/(b-a)*b=x := by field_simp; ring
  have e := hf.2 ha hb (div_nonneg (by linarith) (by linarith : 0≤b-a))
    (div_nonneg (by linarith) (by linarith : 0≤b-a)) add
  simpa only [smul_eq_mul,val] using e

private theorem mean (b c t : ℝ) (ht : -1<t) (ht' : t<1) :
    ((1+t)/2)*high b c t + ((1-t)/2)*low b c t = b := by
  unfold high low
  field_simp [show 1+t ≠ 0 by linarith, show 1-t ≠ 0 by linarith]
  ring

private theorem endpoints (r : Correlations) :
    low r.b r.c (r.b*r.c) ≤ low r.b r.c r.t ∧ low r.b r.c r.t ≤ high r.b r.c r.t ∧
    high r.b r.c r.t ≤ high r.b r.c (r.b*r.c) ∧
    low r.b r.c (r.b*r.c) ∈ Set.Icc 0 1 ∧ high r.b r.c (r.b*r.c) ∈ Set.Icc 0 1 := by
  obtain ⟨b,c,t,hc,hbc,hb,hl,hu,ht⟩ := r
  change low b c (b*c) ≤ low b c t ∧ low b c t ≤ high b c t ∧ high b c t ≤ high b c (b*c) ∧
    low b c (b*c) ∈ Set.Icc 0 1 ∧ high b c (b*c) ∈ Set.Icc 0 1
  have h0 : 0≤b*c := mul_nonneg (by linarith) hc
  have v : 0<1-b*c := by linarith
  have u : 0<1+b*c := by linarith
  have p : 0<1-t := by linarith
  have q : 0<1+t := by linarith
  unfold low high
  refine ⟨div_le_div_of_nonneg_left (by linarith) p (by linarith), ?_,
    div_le_div_of_nonneg_left (by linarith) u (by linarith), ?_, ?_⟩
  · rw [div_le_div_iff₀ p q]; nlinarith
  · constructor
    · exact div_nonneg (by linarith) v.le
    · rw [div_le_iff₀ v]
      nlinarith [mul_nonneg (show 0≤1-b by linarith) (show 0≤1+c by linarith)]
  · constructor
    · exact div_nonneg (by linarith) u.le
    · rw [div_le_iff₀ u]
      nlinarith [mul_nonneg (show 0≤1-b by linarith) (show 0≤1-c by linarith)]

theorem posterior_contraction (r : Correlations) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    score f r.b r.c r.t ≤ score f r.b r.c (r.b*r.c) := by
  obtain ⟨ll,lh,hh,hm,hM⟩ := endpoints r
  let a := low r.b r.c (r.b*r.c)
  let b := high r.b r.c (r.b*r.c)
  have ab : a ≤ b := ll.trans (lh.trans hh)
  have h0 : 0≤r.b*r.c := mul_nonneg (r.c_nonneg.trans r.ordered) r.c_nonneg
  have m := mean r.b r.c r.t (by linarith [r.lower]) r.t_lt
  have m' := mean r.b r.c (r.b*r.c) (by linarith) (by linarith [r.lower,r.t_lt])
  rcases lt_or_eq_of_le ab with lt | eq
  · have ch := chord hf hm hM lt (ll.trans lh) hh
    have cl := chord hf hm hM lt ll (lh.trans hh)
    let slope := (f b-f a)/(b-a)
    have ne : b-a ≠ 0 := by linarith
    have affine (x : ℝ) : (b-x)/(b-a)*f a+(x-a)/(b-a)*f b = f a+slope*(x-a) := by
      dsimp [slope]; field_simp [ne]; ring
    change f _ ≤ (b-_)/(b-a)*f a+(_-a)/(b-a)*f b at ch cl
    rw [affine] at ch cl
    have ch' := mul_le_mul_of_nonneg_left ch (show 0≤(1+r.t)/2 by linarith [r.lower])
    have cl' := mul_le_mul_of_nonneg_left cl (show 0≤(1-r.t)/2 by linarith [r.t_lt])
    have atB : f b = f a+slope*(b-a) := by dsimp [slope]; field_simp [ne]; ring
    change (1+r.b*r.c)/2*b+(1-r.b*r.c)/2*a=r.b at m'
    unfold score
    change _ ≤ (1+r.b*r.c)/2*f b + (1-r.b*r.c)/2*f a
    rw [atB]
    linear_combination (norm := ring_nf) ch' + cl' + slope*m - slope*m'
    norm_num
  · have el : low r.b r.c r.t = a := by change a ≤ _ at ll; change _ ≤ b at hh; linarith
    have eh : high r.b r.c r.t = a := by change a ≤ _ at ll; change _ ≤ b at hh; linarith
    unfold score
    rw [el,eh]
    change _ ≤ (1+r.b*r.c)/2*f b + (1-r.b*r.c)/2*f a
    rw [← eq]
    linarith

end IsingPair
