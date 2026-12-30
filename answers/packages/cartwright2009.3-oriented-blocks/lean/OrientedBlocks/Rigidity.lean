module

public import OrientedBlocks.Relation

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

private theorem shape_square (h v X Y T x y : ℝ) (hh : h ≠ 0) (hv : h ≠ v)
    (hx : h*(x-X) = v*x*(1-X)) (hy : h*(y-Y) = v*y*(1-Y))
    (ht : h*(x*y-T) = v*(x*y)*(1-T)) :
    h*(T-X*Y) = v*T*(1-X)*(1-Y) := by
  have ex : (h-v+v*X)*x = h*X := by linarith
  have ey : (h-v+v*Y)*y = h*Y := by linarith
  have et : (h-v+v*T)*(x*y) = h*T := by linarith
  have eq : (h-v+v*X)*(h-v+v*Y)*T = h*X*Y*(h-v+v*T) := by
    apply mul_left_cancel₀ hh
    calc
      _ = (h-v+v*X)*(h-v+v*Y)*(h*T) := by ring
      _ = _ := by
        rw [← et, show (h-v+v*X)*(h-v+v*Y)*((h-v+v*T)*(x*y)) =
          ((h-v+v*X)*x)*((h-v+v*Y)*y)*(h-v+v*T) by ring,ex,ey]
        ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hv)
  linear_combination eq

private theorem no_shift (l s X Y T : ℝ) (hl : 0 < l) (hp : 0 < T) (hs : s ≠ 1)
    (hc : 0 < T-X*Y)
    (h₁ : (l-1)*(T-X*Y) = (s-1)*T*(1-X)*(1-Y))
    (h₂ : l*(T-X*Y)*U s T = T*U s X*U s Y-X*Y*U s T) : False := by
  have h : l*(s-1)*T*(T-X*Y) = 0 := by
    unfold U at h₂
    linear_combination s*h₁ - h₂
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl.ne' (sub_ne_zero.mpr hs)) hp.ne') hc.ne' h

/-- `lem:rigid` No nontrivial shift satisfies the full cross-ratio relation. -/
theorem shift_rigidity (f : Mass) (hf : positiveLength f) (hv : varies f)
    (s l : ℝ) (hs : 0 < s) (hl : 0 < l) (hr : relation f s l) : s = 1 := by
  by_contra hn
  obtain ⟨m,hm,hmore⟩ := hv
  let z : ℝ := 1/2
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 := by unfold z; norm_num
  have he := limit_shape hf hm hr hs hz
  obtain ⟨hp,hlt⟩ := leading_strict hf hm hmore hz
  have hu := pow_lt_one₀ hz.1.le hz.2 hm.1.ne'
  have hv₀ := sub_ne_zero.mpr hn
  have hh : l-1 ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero hv₀ (pow_pos hz.1 m).ne') (sub_pos.mpr (hlt.trans hu)).ne'
      he.symm
  have hv' : l-1 ≠ s-1 := by
    intro h
    rw [h,mul_assoc] at he
    have eq := mul_left_cancel₀ hv₀ he
    nlinarith [mul_pos hp (sub_pos.mpr hu)]
  have hvf : varies f := ⟨m,hm,hmore⟩
  have ew := covar_eventually hf hvf hz
  obtain ⟨w,hw,hc⟩ := ((show ∀ᶠ w in 𝓝[>] 0, w ∈ Set.Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and ew).exists
  have hzw := open_product hz hw
  have ht := limit_shape hf hm hr hs hzw
  rw [mul_pow] at ht
  exact no_shift l s _ _ _ hl (leading_strict hf hm hmore hzw).1 hn hc
    (shape_square _ _ _ _ _ _ _ hh hv' he (limit_shape hf hm hr hs hw) ht)
    (hr z hz w hw)

theorem unequal_shape (f g : Mass) (hf : positiveLength f) (hg : positiveLength g)
    (hv : varies f) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hn : a ≠ b) (he : crossEqual f g a b c d) : a = c ∧ b = d ∧ f = g := by
  have h := recover_proportion hf hg hv ha hb he
  obtain ⟨s,hs,hc',hd',hu⟩ := recover_shift hf hg ha hc hn h
  have hr := cross_relation hf ha hb hc hd he hc' hd' hu
  have eq := shift_rigidity f hf hv s _ hs (by positivity) hr
  subst s
  refine ⟨by linarith,by linarith,pgf_unique f g hf.1 hg.1 ?_⟩
  intro z hz
  simpa [U] using (hu z hz).symm

end OrientedBlocks
