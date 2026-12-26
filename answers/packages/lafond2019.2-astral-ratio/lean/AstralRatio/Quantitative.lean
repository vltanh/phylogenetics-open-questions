module

public import AstralRatio.Arithmetic
public import AstralRatio.SupportCharts

@[expose] public section

namespace AstralRatio

/-- Subtracting the scaled gap cancels the cubic leading term. The remaining
    coefficients are positive for k≥3, giving a sharper uniform bound. -/
theorem scaled_gap_residual (k t : ℕ) :
    ((k : ℚ)-1)^2*instanceOpt k t t-(t : ℚ)*gapNumerator k t =
      ((k : ℚ)*((k : ℚ)-1)*(7*(k : ℚ)^2-4*k-8)/6)*(t : ℚ)^2 +
      ((k : ℚ)*((k : ℚ)-1)*((k : ℚ)-2)*(9*(k : ℚ)^2-15*k+4)/12)*t +
      2*((k : ℚ)-1)^2*(k.choose 4 : ℚ) := by
  rw [baseline_cubic]
  unfold gapNumerator
  rw [choose_three_cast,choose_four_cast]
  ring

theorem scaled_gap_residual_positive (k t : ℕ) (hk : 3≤k) (ht : 1≤t) :
    (t : ℚ)*gapNumerator k t < ((k : ℚ)-1)^2*instanceOpt k t t := by
  have hkq : (3 : ℚ)≤k := by exact_mod_cast hk
  have htq : (1 : ℚ)≤t := by exact_mod_cast ht
  have hkpos : (0 : ℚ)<k := by linarith
  have htpos : (0 : ℚ)<t := by linarith
  have hk₁ : (0 : ℚ)<(k : ℚ)-1 := by linarith
  have hk₂ : (0 : ℚ)<(k : ℚ)-2 := by linarith
  have hp : (0 : ℚ)<7*(k : ℚ)^2-4*k-8 := by
    nlinarith [sq_nonneg ((k : ℚ)-3)]
  have hq : (0 : ℚ)<9*(k : ℚ)^2-15*k+4 := by
    nlinarith [sq_nonneg ((k : ℚ)-3)]
  have h₁ : (0 : ℚ)<
      ((k : ℚ)*((k : ℚ)-1)*(7*(k : ℚ)^2-4*k-8)/6)*(t : ℚ)^2 := by
    positivity
  have h₂ : (0 : ℚ)≤
      ((k : ℚ)*((k : ℚ)-1)*((k : ℚ)-2)*(9*(k : ℚ)^2-15*k+4)/12)*t := by
    positivity
  have h₃ : (0 : ℚ)≤2*((k : ℚ)-1)^2*(k.choose 4 : ℚ) := by positivity
  have he := scaled_gap_residual k t
  linarith

/-- Complete finite quantitative estimate, valid already for every t≥1.
    Its first upper coefficient is (k−1)^2/k rather than the coarser 2k. -/
theorem sharp_finite_gap (k t : ℕ) (hk : 3≤k) (ht : 1≤t) :
    0<sharpFactor k-ratio k t ∧
    sharpFactor k-ratio k t<((k : ℚ)-1)^2/((k : ℚ)*t) ∧
    ((k : ℚ)-1)^2/((k : ℚ)*t)<(k : ℚ)/t := by
  have hkq : (3 : ℚ)≤k := by exact_mod_cast hk
  have htq : (1 : ℚ)≤t := by exact_mod_cast ht
  have hkpos : (0 : ℚ)<k := by linarith
  have htpos : (0 : ℚ)<t := by linarith
  have hI := baseline_positive k t hk ht
  refine ⟨(finite_gap_bound k t hk ht).1,?_,?_⟩
  · rw [exact_ratio_gap k t hk ht]
    apply (div_lt_div_iff₀
      (by positivity : (0 : ℚ)<(k : ℚ)*instanceOpt k t t)
      (by positivity : (0 : ℚ)<(k : ℚ)*t)).mpr
    have hs := mul_lt_mul_of_pos_left (scaled_gap_residual_positive k t hk ht) hkpos
    convert hs using 1 <;> ring
  · apply (div_lt_div_iff₀
      (by positivity : (0 : ℚ)<(k : ℚ)*t) htpos).mpr
    have hsq : ((k : ℚ)-1)^2<(k : ℚ)^2 := by nlinarith
    have hs := mul_lt_mul_of_pos_right hsq htpos
    convert hs using 1 <;> ring

/-- The requested coarser estimate follows without the extra restriction t≥k. -/
theorem finite_gap_two_k (k t : ℕ) (hk : 3≤k) (ht : 1≤t) :
    0<sharpFactor k-ratio k t ∧ sharpFactor k-ratio k t<2*k/(t : ℚ) := by
  have h := sharp_finite_gap k t hk ht
  have hkpos : (0 : ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have htpos : (0 : ℚ)<t := by exact_mod_cast (show 0<t by omega)
  have hu : (k : ℚ)/t<2*k/(t : ℚ) := by
    apply (div_lt_div_iff_of_pos_right htpos).mpr
    linarith
  exact ⟨h.1,lt_trans (lt_trans h.2.1 h.2.2) hu⟩

/-- Quadratic block size already approaches the unrestricted factor two at a
    concrete rate: the exact family ratio is strictly larger than 2−3/k. -/
theorem quadratic_ratio_lower (k : ℕ) (hk : 3≤k) :
    (2 : ℚ)-3/(k : ℚ)<ratio k (k^2) := by
  have hkpos : (0 : ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have ht : 1≤k^2 := by nlinarith
  have h := sharp_finite_gap k (k^2) hk ht
  have hu : sharpFactor k-ratio k (k^2)<(k : ℚ)/((k^2 : ℕ) : ℚ) :=
    lt_trans h.2.1 h.2.2
  have hdiv : (k : ℚ)/((k^2 : ℕ) : ℚ)=1/(k : ℚ) := by
    push_cast
    field_simp [ne_of_gt hkpos] <;> ring
  rw [hdiv] at hu
  have he : (2 : ℚ)-3/(k : ℚ)=sharpFactor k-1/(k : ℚ) := by
    unfold sharpFactor
    ring
  rw [he]
  linarith

/-- The stronger quadratic bound implies the earlier 2−4/k target. -/
theorem quadratic_ratio_lower_four (k : ℕ) (hk : 3≤k) :
    (2 : ℚ)-4/(k : ℚ)<ratio k (k^2) := by
  have hkpos : (0 : ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have h := quadratic_ratio_lower k hk
  have hd : (0 : ℚ)<1/(k : ℚ) := by positivity
  have he : (2 : ℚ)-3/(k : ℚ)=((2 : ℚ)-4/(k : ℚ))+1/(k : ℚ) := by ring
  rw [he] at h
  linarith

/-- Cardinality of the actual disjoint taxon type, including the external root. -/
theorem taxon_card (k H m : ℕ) :
    Fintype.card (Taxon k H m)=k+H+2*(m+1) := by
  simp [Taxon] <;> omega

/-- With H=M=k², the literal construction uses k+3k² taxa. -/
theorem quadratic_taxon_card (k : ℕ) (hk : 3≤k) :
    Fintype.card (Taxon k (k^2) (k^2-1))=k+3*k^2 := by
  rw [taxon_card]
  have ht : 1≤k^2 := by nlinarith
  have he : k^2-1+1=k^2 := Nat.sub_add_cancel ht
  rw [he]
  omega

end AstralRatio
