module
public import WeightedFit.Symmetry
@[expose] public section
namespace WeightedFit

/-- A positive odd cycle has no nonzero alternating solution. -/
lemma positive_three_cycle (p q r s t u A B C : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (h₁ : p*A+q*B=0) (h₂ : r*B+s*C=0) (h₃ : t*C+u*A=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have hprod : (p*r*t+q*s*u)*A=0 := by
    linear_combination r*t*h₁-q*t*h₂+q*s*h₃
  have hA : A=0 := scalar_mul_zero hprod (ne_of_gt (by positivity))
  have hB : B=0 := by
    have he : q*B=0 := by simpa only [hA, mul_zero, zero_add] using h₁
    exact scalar_mul_zero he (ne_of_gt hq)
  have hC : C=0 := by
    have he : s*C=0 := by simpa only [hB, mul_zero, zero_add] using h₂
    exact scalar_mul_zero he (ne_of_gt hs)
  exact ⟨hA,hB,hC⟩

lemma pair_coefficient_positive (x y s t u : ℝ)
    (hx : 0<x) (hy : 0<y) (hs : 0<s) (ht : 0<t) (hu : 0<u) :
    0 < x+y-(s+t)*(x/(2*s+t+u)) := by
  apply sub_pos.mpr
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity : 0<2*s+t+u)).2
  have hpos : 0 < x*(s+u)+y*(2*s+t+u) := by positivity
  nlinarith only [hpos]

/-- The six mixed and two-cherry equations determine three positive star arms. -/
lemma balanced_reduced_kernel
    (s₀ s₁ s₂ x₀ x₁ x₂ D₀ D₁ D₂ X₀ X₁ X₂ : ℝ)
    (hs₀ : 0<s₀) (hs₁ : 0<s₁) (hs₂ : 0<s₂)
    (hx₀ : 0<x₀) (hx₁ : 0<x₁) (hx₂ : 0<x₂)
    (h₀ : (2*s₀+s₁+s₂)*X₀=x₀*D₀)
    (h₁ : (s₀+2*s₁+s₂)*X₁=x₁*D₁)
    (h₂ : (s₀+s₁+2*s₂)*X₂=x₂*D₂)
    (h₀₁ : (s₀+s₁)*(X₀+X₁)=(x₀+x₁)*(D₀+D₁))
    (h₁₂ : (s₁+s₂)*(X₁+X₂)=(x₁+x₂)*(D₁+D₂))
    (h₂₀ : (s₂+s₀)*(X₂+X₀)=(x₂+x₀)*(D₂+D₀)) :
    D₀=0 ∧ D₁=0 ∧ D₂=0 ∧ X₀=0 ∧ X₁=0 ∧ X₂=0 := by
  let a₀ := x₀/(2*s₀+s₁+s₂)
  let a₁ := x₁/(s₀+2*s₁+s₂)
  let a₂ := x₂/(s₀+s₁+2*s₂)
  have he₀ : X₀=a₀*D₀ := by
    dsimp [a₀]
    have he : X₀=(x₀*D₀)/(2*s₀+s₁+s₂) :=
      (eq_div_iff (ne_of_gt (by positivity))).2 (by nlinarith only [h₀])
    rw [he]; ring
  have he₁ : X₁=a₁*D₁ := by
    dsimp [a₁]
    have he : X₁=(x₁*D₁)/(s₀+2*s₁+s₂) :=
      (eq_div_iff (ne_of_gt (by positivity))).2 (by nlinarith only [h₁])
    rw [he]; ring
  have he₂ : X₂=a₂*D₂ := by
    dsimp [a₂]
    have he : X₂=(x₂*D₂)/(s₀+s₁+2*s₂) :=
      (eq_div_iff (ne_of_gt (by positivity))).2 (by nlinarith only [h₂])
    rw [he]; ring
  have hp : 0<x₀+x₁-(s₀+s₁)*a₀ :=
    pair_coefficient_positive x₀ x₁ s₀ s₁ s₂ hx₀ hx₁ hs₀ hs₁ hs₂
  have hq : 0<x₀+x₁-(s₀+s₁)*a₁ := by
    convert pair_coefficient_positive x₁ x₀ s₁ s₀ s₂ hx₁ hx₀ hs₁ hs₀ hs₂ using 1 <;>
      dsimp [a₁] <;> ring
  have hr : 0<x₁+x₂-(s₁+s₂)*a₁ := by
    convert pair_coefficient_positive x₁ x₂ s₁ s₂ s₀ hx₁ hx₂ hs₁ hs₂ hs₀ using 1 <;>
      dsimp [a₁] <;> ring
  have hs : 0<x₁+x₂-(s₁+s₂)*a₂ := by
    convert pair_coefficient_positive x₂ x₁ s₂ s₁ s₀ hx₂ hx₁ hs₂ hs₁ hs₀ using 1 <;>
      dsimp [a₂] <;> ring
  have ht : 0<x₂+x₀-(s₂+s₀)*a₂ := by
    convert pair_coefficient_positive x₂ x₀ s₂ s₀ s₁ hx₂ hx₀ hs₂ hs₀ hs₁ using 1 <;>
      dsimp [a₂] <;> ring
  have hu : 0<x₂+x₀-(s₂+s₀)*a₀ := by
    convert pair_coefficient_positive x₀ x₂ s₀ s₂ s₁ hx₀ hx₂ hs₀ hs₂ hs₁ using 1 <;>
      dsimp [a₀] <;> ring
  have hAB : (x₀+x₁-(s₀+s₁)*a₀)*D₀+(x₀+x₁-(s₀+s₁)*a₁)*D₁=0 := by
    rw [he₀,he₁] at h₀₁
    nlinarith only [h₀₁]
  have hBC : (x₁+x₂-(s₁+s₂)*a₁)*D₁+(x₁+x₂-(s₁+s₂)*a₂)*D₂=0 := by
    rw [he₁,he₂] at h₁₂
    nlinarith only [h₁₂]
  have hCA : (x₂+x₀-(s₂+s₀)*a₂)*D₂+(x₂+x₀-(s₂+s₀)*a₀)*D₀=0 := by
    rw [he₂,he₀] at h₂₀
    nlinarith only [h₂₀]
  obtain ⟨hD₀,hD₁,hD₂⟩ := positive_three_cycle _ _ _ _ _ _ _ _ _ hp hq hr hs ht hu hAB hBC hCA
  refine ⟨hD₀,hD₁,hD₂,?_,?_,?_⟩ <;> simp_all

def balEqualCherries (l : Six) : Prop := l 0=l 1 ∧ l 2=l 3 ∧ l 4=l 5

lemma balanced_equal_transfer {l m : Six} (hl : Positive l)
    (he : balEqualCherries l) (h : balSame l m) : balEqualCherries m := by
  obtain ⟨ha,hc,he⟩ := he
  have h1:=h 1; have h2:=h 2; have h3:=h 3; have h6:=h 6; have h10:=h 10
  norm_num [balI,balP] at h1 h2 h3 h6 h10
  have hma : m 0=m 1 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 7) _ (ne_of_gt (hl 7))
    rw [ha] at h6
    nlinarith only [h6,h10]
  have hmc : m 2=m 3 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hl 6))
    have h1c := h1
    rw [hc] at h1c
    nlinarith only [h1c,h3]
  have hme : m 4=m 5 := by
    apply sub_eq_zero.mp
    apply scalar_mul_zero (a:=l 6) _ (ne_of_gt (hl 6))
    rw [he] at h1
    nlinarith only [h1,h2]
  exact ⟨hma,hmc,hme⟩

lemma bal_kernel_equal {l d : Six} (hp : Positive l)
    (hl : balEqualCherries l) (hd : balEqualCherries d)
    (hS : d 0+d 2+d 4+d 6+d 7+d 8=0) (h : balSame l d) : ∀ i, d i=0 := by
  obtain ⟨hla,hlc,hle⟩ := hl
  obtain ⟨hda,hdc,hde⟩ := hd
  have hlb : l 1=l 0 := hla.symm
  have hld : l 3=l 2 := hlc.symm
  have hlf : l 5=l 4 := hle.symm
  have hdb : d 1=d 0 := hda.symm
  have hdd : d 3=d 2 := hdc.symm
  have hdf : d 5=d 4 := hde.symm
  have h0:=h 0; have h1:=h 1; have h5:=h 5
  have h6:=h 6; have h8:=h 8; have h14:=h 14
  norm_num [balI,balP] at h0 h1 h5 h6 h8 h14
  rw [hlb,hdb] at h1
  rw [hld,hdd] at h6
  rw [hlf,hdf] at h8
  rw [hlb,hld,hdb,hdd] at h0
  rw [hlb,hlf,hdb,hdf] at h5
  rw [hld,hlf,hdd,hdf] at h14
  have hmix₀ : (2*(l 0+l 6)+(l 2+l 7)+(l 4+l 8))*d 6=l 6*(d 0+d 6) := by
    linear_combination -h1+l 6*hS
  have hmix₁ : ((l 0+l 6)+2*(l 2+l 7)+(l 4+l 8))*d 7=l 7*(d 2+d 7) := by
    linear_combination -h6+l 7*hS
  have hmix₂ : ((l 0+l 6)+(l 2+l 7)+2*(l 4+l 8))*d 8=l 8*(d 4+d 8) := by
    linear_combination -h8+l 8*hS
  have hpair₀₁ : ((l 0+l 6)+(l 2+l 7))*(d 6+d 7)=
      (l 6+l 7)*((d 0+d 6)+(d 2+d 7)) := by nlinarith only [h0]
  have hpair₁₂ : ((l 2+l 7)+(l 4+l 8))*(d 7+d 8)=
      (l 7+l 8)*((d 2+d 7)+(d 4+d 8)) := by nlinarith only [h14]
  have hpair₂₀ : ((l 4+l 8)+(l 0+l 6))*(d 8+d 6)=
      (l 8+l 6)*((d 4+d 8)+(d 0+d 6)) := by nlinarith only [h5]
  obtain ⟨hD₀,hD₁,hD₂,hX₀,hX₁,hX₂⟩ := balanced_reduced_kernel
    (l 0+l 6) (l 2+l 7) (l 4+l 8) (l 6) (l 7) (l 8)
    (d 0+d 6) (d 2+d 7) (d 4+d 8) (d 6) (d 7) (d 8)
    (add_pos (hp 0) (hp 6)) (add_pos (hp 2) (hp 7)) (add_pos (hp 4) (hp 8))
    (hp 6) (hp 7) (hp 8) hmix₀ hmix₁ hmix₂ hpair₀₁ hpair₁₂ hpair₂₀
  have hA : d 0=0 := by linarith only [hD₀,hX₀]
  have hC : d 2=0 := by linarith only [hD₁,hX₁]
  have hE : d 4=0 := by linarith only [hD₂,hX₂]
  intro i
  fin_cases i
  · exact hA
  · exact hdb.trans hA
  · exact hC
  · exact hdd.trans hC
  · exact hE
  · exact hdf.trans hE
  · exact hX₀
  · exact hX₁
  · exact hX₂

lemma bal_rigid_equal {l m : Six} (hl : Positive l) (hm : Positive m)
    (he : balEqualCherries l) (h : balSame l m) : Homothetic l m := by
  have hem := balanced_equal_transfer hl he h
  let S := l 0+l 2+l 4+l 6+l 7+l 8
  have hS : 0<S := by dsimp [S]; linarith [hl 0,hl 2,hl 4,hl 6,hl 7,hl 8]
  let r := (m 0+m 2+m 4+m 6+m 7+m 8)/S
  let d : Six := fun i => m i-r*l i
  have hd : balEqualCherries d := by
    obtain ⟨hla,hlc,hle⟩ := he
    obtain ⟨hma,hmc,hme⟩ := hem
    dsimp [balEqualCherries,d]
    constructor
    · rw [hla,hma]
    constructor
    · rw [hlc,hmc]
    · rw [hle,hme]
  have hdS : d 0+d 2+d 4+d 6+d 7+d 8=0 := by
    dsimp [d,r]
    field_simp [ne_of_gt hS]
    dsimp [S]
    ring
  have hz := bal_kernel_equal hl he hd hdS (balSame_submul h r)
  have hs : ∀ i, m i=r*l i := by
    intro i
    have hh:=hz i
    change m i-r*l i=0 at hh
    linarith
  exact ⟨r,scale_positive hl hm hs,hs⟩

/-- Every positive balanced six-leaf tree is identified up to common scale. -/
theorem bal_rigid {l m : Six} (hl : Positive l) (hm : Positive m)
    (h : balSame l m) : Homothetic l m := by
  by_cases ha : l 0=l 1
  · by_cases hc : l 2=l 3
    · by_cases he : l 4=l 5
      · exact bal_rigid_equal hl hm ⟨ha,hc,he⟩ h
      · exact bal_rigid_unequal hl hm he h
    · apply balSwapB_homothetic
      apply bal_rigid_unequal (balSwapB_positive hl) (balSwapB_positive hm)
      · simpa [balSwapB] using hc
      · exact balSwapB_same h
  · apply balSwapA_homothetic
    apply bal_rigid_unequal (balSwapA_positive hl) (balSwapA_positive hm)
    · simpa [balSwapA] using ha
    · exact balSwapA_same h

end WeightedFit
