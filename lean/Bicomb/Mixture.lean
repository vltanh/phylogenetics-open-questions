module

public import Bicomb.Witness

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {a b d e f : ℝ} {x c : Labels}

theorem mass_mixture (a b d e f : ℝ) (x : Labels) (E : Hierarchy → Prop) :
    mass (mixture a b d e f) x E =
      a * mass combLaw x E + b * mass markedLaw x E + d * mass pdaLaw x E +
      e * mass productLaw x E + f * mass yuleLaw x E := by
  simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : E t <;> simp [h,mixture]

private theorem six_values (hn : x.card = 6) (hc : c.card = 2) (hcx : c ⊂ x) :
    mass combLaw x (fun h => c ∈ h) = 1/15 ∧
    mass markedLaw x (fun h => c ∈ h) = 2/21 ∧
    mass pdaLaw x (fun h => c ∈ h) = 1/9 ∧
    mass productLaw x (fun h => c ∈ h) = 7/60 ∧
    mass yuleLaw x (fun h => c ∈ h) = 2/15 := by
  have hne := Finset.card_pos.mp (by omega : 0 < c.card)
  have hs : (x \ c).card = 4 := by rw [Finset.card_sdiff_of_subset hcx.1,hn,hc]
  rw [comb_clade_mass _ _ hc.ge hcx,marked_clade_mass _ _ hc.ge hcx,
    pda_clade_mass x c hne hcx,(product_clade hne hcx).1,kernel_clade yule_probability yule_kernel
    hne hcx.1,hn,hc,hs,GroupElimination.yule_clade (by decide) (by decide)]
  norm_num [Nat.choose,oddProd,Finset.prod_range_succ,Nat.factorial,productRate,
    GroupElimination.yuleClade,GroupElimination.fac]

private theorem covariance (h : PairsThrough (mixture a b d e f) 7)
    (hs : a+b+d+e+f = 1) :
    432*a*b + 672*a*d + 945*a*e + 1680*a*f + 81*b*e + 384*b*f +
    21*d*e + 224*d*f + 105*e*f = 0 := by
  let x := Finset.range 6
  let c : Labels := {4,5}
  have hn : x.card = 6 := by decide
  have hc : c.card = 2 := by decide
  have hcx : c ⊂ x := by decide
  have hne : c.Nonempty := by decide
  have ht := (h x c (by decide) hc hcx).2 balanced
  obtain ⟨hc₁,hc₂,hc₃,hc₄,hc₅⟩ := six_values hn hc hcx
  rw [mass_mixture,mass_mixture,(comb_elimination x c hne hcx).2,
    (marked_elimination x c hne hcx).2,(pda_elimination x c hne hcx).2,
    (product_elimination x c hne hcx).2,(yule_elimination x c hne hcx).2,
    hc₁,hc₂,hc₃,hc₄,hc₅,mixture,show x \ c = quartetLabels by decide,comb_not_balanced,
    marked_witnesses.1,classical_balanced.1,product_balanced,classical_balanced.2] at ht
  linear_combination 226800 * ht +
    226800*(b*(2/21 * (1/15)) + d*(1/9 * (1/15)) + e*(7/60 * (1/12)) + f*(2/15 * (1/9)))*hs

private theorem seven_values (h : PairsThrough (mixture 0 b d 0 0) 7) (hs : b+d = 1) :
    b*d = 0 := by
  let x := Finset.range 7
  let c : Labels := {5,6}
  have hn : x.card = 7 := by decide
  have hc : c.card = 2 := by decide
  have hcx : c ⊂ x := by decide
  have hne : c.Nonempty := by decide
  have ht := (h x c (by decide) hc hcx).2 giraffe
  rw [mass_mixture,mass_mixture,(marked_elimination x c hne hcx).2,
    (pda_elimination x c hne hcx).2,marked_clade_mass _ _ hc.ge hcx,
    pda_clade_mass _ _ hne hcx,mixture,show x \ c = fiveLabels by decide,
    marked_witnesses.2,classical_giraffe_witnesses.1,hn,hc,show fiveLabels.card = 5 by decide] at ht
  norm_num [Nat.choose,oddProd,Finset.prod_range_succ] at ht
  linear_combination 5390 * ht + (14/3)*d*hs

theorem mixture_rigid (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) (h : PairsThrough (mixture a b d e f) 7) :
    a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  have h₀ := covariance h hs
  have H : a*(1-a) + e*(1-e) + f*(1-f) ≤ 0 := by
    have H' : a*(b+d+e+f) + e*(a+b+d+f) + f*(a+b+d+e) ≤ 0 := by
      linarith only [h₀, mul_nonneg ha hb, mul_nonneg ha hd, mul_nonneg ha he,
        mul_nonneg ha hf, mul_nonneg hb he, mul_nonneg hb hf, mul_nonneg hd he,
        mul_nonneg hd hf, mul_nonneg he hf]
    rwa [show 1-a = b+d+e+f by linarith,show 1-e = a+b+d+f by linarith,
      show 1-f = a+b+d+e by linarith]
  have A := mul_nonneg ha (by linarith : 0 ≤ 1-a)
  have E := mul_nonneg he (by linarith : 0 ≤ 1-e)
  have F := mul_nonneg hf (by linarith : 0 ≤ 1-f)
  rcases mul_eq_zero.mp (by linarith : a*(1-a) = 0) with h₁|h₁
  · rcases mul_eq_zero.mp (by linarith : e*(1-e) = 0) with h₂|h₂
    · rcases mul_eq_zero.mp (by linarith : f*(1-f) = 0) with h₃|h₃
      · subst a e f
        rcases mul_eq_zero.mp (seven_values h (by linarith)) with hv|hv
        · exact .inr (.inr (.inl (by linarith)))
        · exact .inr (.inl (by linarith))
      · exact .inr (.inr (.inr (.inr (by linarith))))
    · exact .inr (.inr (.inr (.inl (by linarith))))
  · exact .inl (by linarith)

theorem mixture_iff (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a+b+d+e+f = 1) :
    AllElimination (mixture a b d e f) ↔ a=1 ∨ b=1 ∨ d=1 ∨ e=1 ∨ f=1 := by
  constructor
  · exact fun h => mixture_rigid ha hb hd he hf hs fun x c _ => all_implies_pair h x c
  rintro (h|h|h|h|h)
  · have b0 : b = 0 := by linarith
    have d0 : d = 0 := by linarith
    have e0 : e = 0 := by linarith
    have f0 : f = 0 := by linarith
    exact same_all (fun x _ t => by simp [mixture,h,b0,d0,e0,f0]) comb_elimination
  · have a0 : a = 0 := by linarith
    have d0 : d = 0 := by linarith
    have e0 : e = 0 := by linarith
    have f0 : f = 0 := by linarith
    exact same_all (fun x _ t => by simp [mixture,h,a0,d0,e0,f0]) marked_elimination
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    have e0 : e = 0 := by linarith
    have f0 : f = 0 := by linarith
    exact same_all (fun x _ t => by simp [mixture,h,a0,b0,e0,f0]) pda_elimination
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    have d0 : d = 0 := by linarith
    have f0 : f = 0 := by linarith
    exact same_all (fun x _ t => by simp [mixture,h,a0,b0,d0,f0]) product_elimination
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    have d0 : d = 0 := by linarith
    have e0 : e = 0 := by linarith
    exact same_all (fun x _ t => by simp [mixture,h,a0,b0,d0,e0]) yule_elimination

end Bicomb
