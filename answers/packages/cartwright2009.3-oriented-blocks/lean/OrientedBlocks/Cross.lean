module

public import OrientedBlocks.Kernel
public import OrientedBlocks.Variation
public import OrientedBlocks.CrossDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {f g : Mass} {a b c d : ℝ}

theorem cross_equal (p q : Parameters) (hp : valid p) (hq : valid q)
    (h : sameKernel p q) :
    crossEqual p.deletion q.deletion (odds (p.p 0)) (odds (p.p 1))
      (odds (q.p 0)) (odds (q.p 1)) := by
  intro z hz w hw
  have hz' := Set.Ioo_subset_Icc_self hz
  have hw' := Set.Ioo_subset_Icc_self hw
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  have eq : crossRatio p z w - 1 = crossRatio q z w - 1 := by
    rw [crossRatio,crossRatio,h _ hz' _ hw',h _ h0 _ h0,h _ hz' _ h0,h _ h0 _ hw']
  have pos (p : Parameters) (h : valid p) (i : Fin 2) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      0 < 1 + odds (p.p i) * pgf p.deletion x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (odds_pos ⟨(h.1 i).1,(h.1 i).2.1⟩).le
      (pgf_range h.2.1.1 hx).1)
  rw [cancel_insertion p hp _ _ hz' hw',cancel_insertion q hq _ _ hz' hw',
      div_eq_div_iff (mul_pos (pos p hp 0 _ hz') (pos p hp 1 _ hw')).ne'
        (mul_pos (pos q hq 0 _ hz') (pos q hq 1 _ hw')).ne'] at eq
  exact eq

theorem recover_proportion (hf : positiveLength f) (hg : positiveLength g)
    (hv : varies f) (ha : 0 < a) (hb : 0 < b) (he : crossEqual f g a b c d) :
    proportion f g a b c d := by
  intro z hz
  have hs : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ((1+b*pgf f z)*(1+c*pgf g z))*((1+a*pgf f w)*(1+d*pgf g w)) =
      ((1+a*pgf f z)*(1+d*pgf g z))*((1+b*pgf f w)*(1+c*pgf g w)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,covar_eventually hf hv hz] with w hw pos
    have eq := he z hz w hw
    have eq' := he w hw z hz
    have sym (u : Mass) : covar u w z = covar u z w := by
      rw [covar,covar,mul_comm w z,mul_comm (pgf u w)]
    rw [sym f,sym g] at eq'
    apply mul_left_cancel₀ (mul_pos (mul_pos ha hb) pos).ne'
    linear_combination ((1+a*pgf f w)*(1+b*pgf f z)) * eq -
      ((1+a*pgf f z)*(1+b*pgf f w)) * eq'
  have e (A x y : ℝ) :
      Tendsto (fun w => A*((1+x*pgf f w)*(1+y*pgf g w))) (𝓝[>] 0) (𝓝 A) := by
    have h := ((pgf_right_zero hf).const_mul x).const_add 1
    have k := ((pgf_right_zero hg).const_mul y).const_add 1
    simpa using (h.mul k).const_mul A
  exact tendsto_nhds_unique_of_eventuallyEq (e _ _ _) (e _ _ _) hs

theorem proportion_endpoint (hf : positiveLength f) (hg : positiveLength g)
    (h : proportion f g a b c d) : (1+b)*(1+c) = (1+a)*(1+d) := by
  have e (x y : ℝ) :
      Tendsto (fun z => (1+x*pgf f z)*(1+y*pgf g z)) (𝓝[<] 1) (𝓝 ((1+x)*(1+y))) := by
    have h₁ := ((pgf_left_one hf.1).const_mul x).const_add 1
    have h₂ := ((pgf_left_one hg.1).const_mul y).const_add 1
    simpa using h₁.mul h₂
  apply tendsto_nhds_unique_of_eventuallyEq (e b c) (e a d)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  exact h z hz

theorem recover_shift (hf : positiveLength f) (hg : positiveLength g)
    (ha : 0 < a) (hc : 0 < c) (hn : a ≠ b) (h : proportion f g a b c d) :
    ∃ s : ℝ, 0 < s ∧ c = s*(1+a)-1 ∧ d = s*(1+b)-1 ∧ shifted f g s := by
  let s := (1+c)/(1+a)
  have hd : 0 < 1+a := by positivity
  have h0 : s*(1+a) = 1+c := div_mul_cancel₀ _ hd.ne'
  have h1 : s*(1+b) = 1+d := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination (1+b)*h0 + proportion_endpoint hf hg h
  refine ⟨s,div_pos (by positivity) hd,by linarith,by linarith,fun z hz => ?_⟩
  have he := h z hz
  rw [show c = s*(1+a)-1 by linarith,show d = s*(1+b)-1 by linarith] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold U
  linear_combination he

end OrientedBlocks
